import AlgebraAiLean.KovacicOrbit
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The four cases of Kovacic's theorem

The final implication of §1.4, with fixed-field descent, the classification of
algebraic subgroups of SL₂, and the Picard–Vessiot solvability obstruction supplied
as hypotheses. All four alternatives refer to actual differential-field solutions.
-/

namespace AlgebraAiLean.Kovacic

open Differential
open scoped Differential IntermediateField

universe u v

section Liouvillian

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [Differential L]

/-- The derivative preserves the intermediate field. -/
def DerivClosed (F : IntermediateField K L) : Prop :=
  ∀ ⦃x : L⦄, x ∈ F → x′ ∈ F

/-- The intermediate field obtained by adjoining one element. -/
def adjoinOne (F : IntermediateField K L) (a : L) : IntermediateField K L :=
  IntermediateField.adjoin K ((F : Set L) ∪ {a})

private theorem le_adjoinOne (F : IntermediateField K L) (a : L) : F ≤ adjoinOne F a :=
  fun _ h ↦ IntermediateField.subset_adjoin K _ (Or.inl h)

private theorem mem_adjoinOne (F : IntermediateField K L) (a : L) : a ∈ adjoinOne F a :=
  IntermediateField.subset_adjoin K _ (Or.inr rfl)

/-- The three allowed generators of an elementary step in a Liouvillian tower. -/
def ElementaryGenerator (F : IntermediateField K L) (a : L) : Prop :=
  IsAlgebraic F a ∨ a′ ∈ F ∨ (a ≠ 0 ∧ logDeriv a ∈ F)

/-- A finite tower of differential intermediate fields with elementary generators.
A finite algebraic step can be expressed by successive algebraic adjunctions. -/
inductive LiouvillianTower : IntermediateField K L → Prop
  | base : LiouvillianTower ⊥
  | step {F : IntermediateField K L} {a : L} :
      LiouvillianTower F → ElementaryGenerator F a → DerivClosed (adjoinOne F a) →
        LiouvillianTower (adjoinOne F a)

/-- Membership in a Liouvillian intermediate field inside the chosen ambient field. -/
def LiouvillianIn (K : Type u) [Field K] [Algebra K L] (a : L) : Prop :=
  ∃ F : IntermediateField K L, LiouvillianTower F ∧ a ∈ F

variable [Differential K] [DifferentialAlgebra K L]

private theorem derivClosed_adjoinOne {F : IntermediateField K L} (hF : DerivClosed F)
    {a : L} (ha : a′ ∈ adjoinOne F a) : DerivClosed (adjoinOne F a) := by
  intro x hx
  change x ∈ IntermediateField.adjoin K ((F : Set L) ∪ {a}) at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · exact le_adjoinOne F a (hF hz)
    · obtain rfl : z = a := hz
      exact ha
  | algebraMap z =>
    rw [deriv_algebraMap]
    exact IntermediateField.algebraMap_mem _ _
  | add z w _ _ hz hw =>
    rw [map_add]
    exact add_mem hz hw
  | inv z hz hdz =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hz) _)) hdz
  | mul z w hz hw hdz hdw =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hz hdw) (mul_mem hw hdz)

private theorem derivClosed_exp {F : IntermediateField K L} (hF : DerivClosed F)
    {a : L} (ha : a ≠ 0) (hlog : logDeriv a ∈ F) : DerivClosed (adjoinOne F a) := by
  apply derivClosed_adjoinOne hF
  have heq : a′ = logDeriv a * a := by
    rw [logDeriv, div_mul_cancel₀ _ ha]
  rw [heq]
  exact mul_mem (le_adjoinOne F a hlog) (mem_adjoinOne F a)

variable [CharZero K]

private theorem adjoinOne_bot (a : L) :
    adjoinOne (⊥ : IntermediateField K L) a = K⟮a⟯ := by
  rw [adjoinOne, IntermediateField.adjoin_union, IntermediateField.adjoin_self, bot_sup_eq]

private theorem algebraic_base_step {a : L} (ha : IsAlgebraic K a) :
    LiouvillianTower (K⟮a⟯ : IntermediateField K L) ∧ DerivClosed (K⟮a⟯) := by
  let F := K⟮a⟯
  letI : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  have hF : DerivClosed F := by
    intro x hx
    let b : F := ⟨x, hx⟩
    change (algebraMap F L b)′ ∈ F
    rw [deriv_algebraMap]
    exact (b′).property
  refine ⟨?_, hF⟩
  rw [← adjoinOne_bot]
  apply LiouvillianTower.step LiouvillianTower.base
  · exact Or.inl (ha.tower_top (⊥ : IntermediateField K L))
  · rwa [adjoinOne_bot]

private theorem liouvillianIn_of_algebraic {a : L} (ha : IsAlgebraic K a) :
    LiouvillianIn K a :=
  ⟨K⟮a⟯, (algebraic_base_step ha).1, IntermediateField.subset_adjoin K _ rfl⟩

private theorem liouvillianIn_of_logDeriv_algebraic {a : L} (ha : a ≠ 0)
    (hlog : IsAlgebraic K (logDeriv a)) : LiouvillianIn K a := by
  obtain ⟨htower, hclosed⟩ := algebraic_base_step hlog
  have hmem : logDeriv a ∈ K⟮logDeriv a⟯ := IntermediateField.subset_adjoin K _ rfl
  exact ⟨adjoinOne K⟮logDeriv a⟯ a,
    LiouvillianTower.step htower (Or.inr (Or.inr ⟨ha, hmem⟩))
      (derivClosed_exp hclosed ha hmem),
    mem_adjoinOne _ _⟩

end Liouvillian

section Cases

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]

/-- By convention in §1.2, solutions of the equation are nonzero. -/
def IsSolution (r : K) (y : L) : Prop :=
  y ≠ 0 ∧ (y′)′ = algebraMap K L r * y

/-- The logarithmic derivative is rational over the base field. -/
def RationalLogDerivative (r : K) (L : Type v) [Field L] [Algebra K L] [Differential L] : Prop :=
  ∃ y : L, IsSolution r y ∧ logDeriv y ∈ Set.range (algebraMap K L)

/-- The logarithmic derivative has algebraic degree exactly two. -/
def QuadraticLogDerivative (r : K) (L : Type v) [Field L] [Algebra K L] [Differential L] :
    Prop :=
  ∃ y : L, IsSolution r y ∧ (minpoly K (logDeriv y)).natDegree = 2

/-- All solutions in the Picard–Vessiot field are algebraic. -/
def AllSolutionsAlgebraic (r : K) (L : Type v) [Field L] [Algebra K L] [Differential L] :
    Prop :=
  ∀ y : L, IsSolution r y → IsAlgebraic K y

/-- A solution in the Picard–Vessiot field is Liouvillian in a differential overfield.
The overfield is presented by an embedding commuting with the derivations. -/
def HasLiouvillianSolution (r : K) (L : Type v) [Field L] [Algebra K L] [Differential L] : Prop :=
  ∃ y : L, IsSolution r y ∧
    ∃ (E : Type v) (_ : Field E) (_ : Algebra K E) (_ : Differential E)
      (i : L →ₐ[K] E), (∀ x : L, i (x′) = (i x)′) ∧ LiouvillianIn K (i y)

private theorem hasLiouvillianSolution_of_mem {y : L} {r : K}
    (hy : IsSolution r y) (hliou : LiouvillianIn K y) : HasLiouvillianSolution r L :=
  ⟨y, hy, L, inferInstance, inferInstance, inferInstance, AlgHom.id K L, fun _ ↦ rfl, hliou⟩

private theorem algebraic_of_degree_two (a : L) (ha : (minpoly K a).natDegree = 2) :
    IsAlgebraic K a := by
  have hne : minpoly K a ≠ 0 := by
    intro h
    simp [h] at ha
  exact (minpoly.ne_zero_iff.mp hne).isAlgebraic

/-- The four alternatives of §1.2, in the order of the article. -/
def FourCase (r : K) (L : Type v) [Field L] [Algebra K L] [Differential L] :
    Fin 4 → Prop
  | 0 => RationalLogDerivative r L
  | 1 => QuadraticLogDerivative r L ∧ ¬ RationalLogDerivative r L
  | 2 => AllSolutionsAlgebraic r L ∧
      ¬ RationalLogDerivative r L ∧ ¬ QuadraticLogDerivative r L
  | 3 => ¬ HasLiouvillianSolution r L

/-- The differential automorphisms of the extension fixing the base field. -/
def differentialGaloisGroup (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [Differential L] : Subgroup (L ≃ₐ[K] L) where
  carrier := { σ | ∀ x : L, σ x′ = (σ x)′ }
  one_mem' := fun _ ↦ rfl
  mul_mem' {σ τ} hσ hτ := fun x ↦ by
    change σ (τ x′) = (σ (τ x))′
    rw [hτ, hσ]
  inv_mem' {σ} hσ := fun x ↦ by
    apply σ.injective
    change σ (σ.symm x′) = σ (σ.symm x)′
    rw [hσ, σ.apply_symm_apply, σ.apply_symm_apply]

local notation "Gal" => differentialGaloisGroup K L

private theorem galois_logDeriv (σ : Gal) (x : L) :
    (σ : L ≃ₐ[K] L) (logDeriv x) = logDeriv ((σ : L ≃ₐ[K] L) x) := by
  unfold logDeriv
  rw [map_div₀, σ.property]

variable {C : Type*} [Field C] [Algebra C K] [Algebra C L] [IsScalarTower C K L]

/-- Fundamental solutions and the determinant-one action on their coefficients. -/
structure PicardVessiotSystem (C : Type*) [Field C] [Algebra C K] [Algebra C L]
    [IsScalarTower C K L] (r : K) where
  y₀ : L
  y₁ : L
  solution₀ : IsSolution r y₀
  solution₁ : IsSolution r y₁
  wronskian_ne_zero : y₀ * y₁′ - y₀′ * y₁ ≠ 0
  spans : ∀ y : L, IsSolution r y →
    ∃ c d : C, y = algebraMap C L c * y₀ + algebraMap C L d * y₁
  generates : IntermediateField.adjoin K ({y₀, y₁, y₀′, y₁′} : Set L) = ⊤
  constants : ∀ y : L, y′ = 0 ↔ y ∈ Set.range (algebraMap C L)
  representation : Gal →* Matrix.SpecialLinearGroup (Fin 2) C
  faithful : Function.Injective representation
  action₀ : ∀ σ : Gal, (σ : L ≃ₐ[K] L) y₀ =
    algebraMap C L (representation σ 0 0) * y₀ +
      algebraMap C L (representation σ 1 0) * y₁
  action₁ : ∀ σ : Gal, (σ : L ≃ₐ[K] L) y₁ =
    algebraMap C L (representation σ 0 1) * y₀ +
      algebraMap C L (representation σ 1 1) * y₁

variable {r : K}

/-- The first alternative for the matrix group expressed in its action on solutions. -/
def InvariantSolutionLine (C : Type*) [Field C] [Algebra C L] (r : K) : Prop :=
  ∃ y : L, IsSolution r y ∧
    ∀ σ : Gal, ∃ c : C, c ≠ 0 ∧ (σ : L ≃ₐ[K] L) y = algebraMap C L c * y

/-- The second alternative expressed as a preserved unordered pair of solution lines. -/
def InvariantSolutionPair (C : Type*) [Field C] [Algebra C L] (r : K) : Prop :=
  ∃ y z : L, IsSolution r y ∧ IsSolution r z ∧ y * z′ - y′ * z ≠ 0 ∧
    ∀ σ : Gal, ∃ c d : C, c ≠ 0 ∧ d ≠ 0 ∧
      (((σ : L ≃ₐ[K] L) y = algebraMap C L c * y ∧
        (σ : L ≃ₐ[K] L) z = algebraMap C L d * z) ∨
       ((σ : L ≃ₐ[K] L) y = algebraMap C L c * z ∧
        (σ : L ≃ₐ[K] L) z = algebraMap C L d * y))

private theorem logDeriv_const_mul (P : PicardVessiotSystem (L := L) C r)
    {x : L} (hx : x ≠ 0) {c : C} (hc : c ≠ 0) :
    logDeriv (algebraMap C L c * x) = logDeriv x := by
  have hconst := (P.constants (algebraMap C L c)).mpr ⟨c, rfl⟩
  rw [logDeriv_mul _ _ ((map_ne_zero (algebraMap C L)).2 hc) hx, (logDeriv_eq_zero _).mpr hconst,
    zero_add]

private theorem logDeriv_of_preserved_line (P : PicardVessiotSystem (L := L) C r) (σ : Gal)
    {x y : L} (hy : y ≠ 0) {c : C} (hc : c ≠ 0)
    (h : (σ : L ≃ₐ[K] L) x = algebraMap C L c * y) :
    (σ : L ≃ₐ[K] L) (logDeriv x) = logDeriv y := by
  rw [galois_logDeriv, h, logDeriv_const_mul P hy hc]

private theorem sl₂_not_solvable (C : Type*) [Field C] [CharZero C] :
    ¬ Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) C) := by
  haveI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) C) :=
    ⟨Matrix.SL2.commutator_eq_top (a := 2) (by norm_num) (by norm_num)⟩
  let hij : (0 : Fin 2) ≠ 1 := by decide
  have : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) C) := by
    refine ⟨Matrix.SpecialLinearGroup.transvection hij 1, 1, ?_⟩
    intro h
    have he := congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) C ↦ m.val 0 1) h
    simpa [Matrix.SpecialLinearGroup.transvection_coe, hij] using he
  exact Group.IsPerfect.not_isSolvable _

/-- The upstream results used to pass from the group action to the four cases. -/
structure GaloisHypotheses (P : PicardVessiotSystem (L := L) C r) : Prop where
  fixed : ∀ a : L, (∀ σ : Gal, σ.val a = a) → a ∈ Set.range (algebraMap K L)
  classification : InvariantSolutionLine (L := L) C r ∨
    InvariantSolutionPair (L := L) C r ∨ Finite Gal ∨ Function.Surjective P.representation
  kolchin : Function.Surjective P.representation → HasLiouvillianSolution r L →
    Group.IsSolvable Gal

/-- Kovacic's four cases, relative to the stated Picard–Vessiot and algebraic-group facts. -/
theorem four_cases [CharZero K] (P : PicardVessiotSystem (L := L) C r)
    (hG : GaloisHypotheses P) :
    ∃! i : Fin 4, FourCase r L i := by
  have hR : RationalLogDerivative r L → HasLiouvillianSolution r L := by
    rintro ⟨y, hy, a, ha⟩
    exact hasLiouvillianSolution_of_mem hy (liouvillianIn_of_logDeriv_algebraic hy.1
      (ha ▸ isAlgebraic_algebraMap a))
  have hQ : QuadraticLogDerivative r L → HasLiouvillianSolution r L := by
    rintro ⟨y, hy, hlog⟩
    exact hasLiouvillianSolution_of_mem hy
      (liouvillianIn_of_logDeriv_algebraic hy.1 (algebraic_of_degree_two _ hlog))
  have hA : AllSolutionsAlgebraic r L → HasLiouvillianSolution r L := fun ha ↦
    hasLiouvillianSolution_of_mem P.solution₀
      (liouvillianIn_of_algebraic (ha _ P.solution₀))
  by_cases hr : RationalLogDerivative r L
  · refine ⟨0, hr, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [FourCase]
  by_cases hq : QuadraticLogDerivative r L
  · refine ⟨1, ⟨hq, hr⟩, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [FourCase]
  by_cases ha : AllSolutionsAlgebraic r L
  · refine ⟨2, ⟨ha, hr, hq⟩, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [FourCase]
  have hn : ¬ HasLiouvillianSolution r L := by
    rcases hG.classification with ⟨y, hy, hline⟩ | ⟨y, z, hy, hz, _, hpair⟩ | hf | hsl
    · exact (hr ⟨y, hy, hG.fixed _ fun σ ↦ by
        obtain ⟨c, hc, h⟩ := hline σ
        exact logDeriv_of_preserved_line P σ hy.1 hc h⟩).elim
    · have hnot : logDeriv y ∉ Set.range (algebraMap K L) :=
        fun h ↦ hr ⟨y, hy, h⟩
      have hperm (σ : Gal) :
          (σ.val (logDeriv y) = logDeriv y ∧ σ.val (logDeriv z) = logDeriv z) ∨
          (σ.val (logDeriv y) = logDeriv z ∧ σ.val (logDeriv z) = logDeriv y) := by
        obtain ⟨c, d, hc, hd, h | h⟩ := hpair σ
        · exact Or.inl ⟨logDeriv_of_preserved_line P σ hy.1 hc h.1,
            logDeriv_of_preserved_line P σ hz.1 hd h.2⟩
        · exact Or.inr ⟨logDeriv_of_preserved_line P σ hz.1 hc h.1,
            logDeriv_of_preserved_line P σ hy.1 hd h.2⟩
      exact (hq ⟨y, hy, quadratic_of_pair Gal hG.fixed hperm hnot⟩).elim
    · letI : Finite Gal := hf
      exact (ha fun y _ ↦ algebraic_of_finite Gal hG.fixed y).elim
    · intro hl
      letI : CharZero C := ⟨fun m n h ↦ CharZero.cast_injective (R := K) (by
        simpa only [map_natCast] using congrArg (algebraMap C K) h)⟩
      have hsol := hG.kolchin hsl hl
      exact sl₂_not_solvable C (@Group.isSolvable_of_surjective _ _ _ _ P.representation hsl hsol)
  refine ⟨3, hn, ?_⟩
  intro j hj
  fin_cases j <;> simp_all [FourCase]

end Cases

section Complex

local notation "K" => RatFunc ℂ

variable {L : Type v} [Field L] [Algebra K L] [Algebra ℂ L] [IsScalarTower ℂ K L]
  [Differential K] [Differential L] [DifferentialAlgebra K L]

/-- §1.2 over the complex rational function field, with the normalization x′ = 1.
The constant field requirement in `PicardVessiotSystem` forces every complex constant
to have derivative zero. The nonconstant hypothesis on r is the convention in §1.2. -/
theorem four_cases_ratFunc {r : K}
    (_deriv_X : (RatFunc.X : K)′ = 1)
    (_nonconstant : r ∉ Set.range (algebraMap ℂ K))
    (P : PicardVessiotSystem (L := L) ℂ r)
    (hG : GaloisHypotheses P) :
    ∃! i : Fin 4, FourCase r L i :=
  four_cases P hG

end Complex

section Wronskian

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Differential L]

/-- The Wronskian of an ordered pair of elements of a differential field. -/
def wronskian (y z : L) : L :=
  y * z′ - y′ * z

theorem wronskian_deriv (y z : L) :
    (wronskian y z)′ = y * (z′)′ - (y′)′ * z := by
  simp only [wronskian, map_sub, Derivation.leibniz, smul_eq_mul]
  ring

/-- The Wronskian of two solutions of the reduced equation is constant (Kovacic, §1.3). -/
theorem wronskian_deriv_eq_zero {r : K} {y z : L}
    (hy : IsSolution r y) (hz : IsSolution r z) :
    (wronskian y z)′ = 0 := by
  rw [wronskian_deriv, hy.2, hz.2]
  ring

/-- Reduction of order for the reduced equation \(y''=ry\) (Kovacic, §1.1). -/
theorem solution_of_reduction_of_order {r : K} {y v : L}
    (hy : IsSolution r y) (hv : v′ = (y ^ 2)⁻¹) :
    IsSolution r (y * v) ∧ wronskian y (y * v) = 1 := by
  have hW : wronskian y (y * v) = 1 := by
    calc
      wronskian y (y * v) = y ^ 2 * v′ := by
        simp only [wronskian, Derivation.leibniz, smul_eq_mul]
        ring
      _ = 1 := by rw [hv, mul_inv_cancel₀ (pow_ne_zero _ hy.1)]
  refine ⟨⟨?_, ?_⟩, hW⟩
  · intro hz
    simp [hz, wronskian] at hW
  · have hd : (wronskian y (y * v))′ = 0 := by simp [hW]
    rw [wronskian_deriv, hy.2] at hd
    apply mul_left_cancel₀ hy.1
    calc
      y * (((y * v)′)′) = (algebraMap K L r * y) * (y * v) := sub_eq_zero.mp hd
      _ = y * (algebraMap K L r * (y * v)) := by ring

/-- With nonzero Wronskian, the two solution lines have different logarithmic derivatives. -/
theorem logDeriv_ne_of_wronskian_ne_zero {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (hW : wronskian y z ≠ 0) : logDeriv y ≠ logDeriv z := by
  intro h
  have hcross := (div_eq_div_iff hy hz).mp h
  exact hW (sub_eq_zero.mpr (by simpa only [mul_comm] using hcross.symm))

/-- A solution is a linear combination over the constants of a pair with nonzero Wronskian. -/
theorem solution_eq_const_linear_combination {C : Type*} [Field C] [Algebra C L]
    (constants : ∀ a : L, a′ = 0 → a ∈ Set.range (algebraMap C L))
    {r : K} {y z u : L} (hy : IsSolution r y) (hz : IsSolution r z)
    (hu : IsSolution r u) (hW : wronskian y z ≠ 0) :
    ∃ c d : C, u = algebraMap C L c * y + algebraMap C L d * z := by
  obtain ⟨a, ha⟩ := constants _ (wronskian_deriv_eq_zero hu hz)
  obtain ⟨b, hb⟩ := constants _ (wronskian_deriv_eq_zero hy hu)
  obtain ⟨w, hw⟩ := constants _ (wronskian_deriv_eq_zero hy hz)
  refine ⟨a / w, b / w, ?_⟩
  rw [map_div₀, map_div₀, ha, hb, hw]
  field_simp [hW]
  unfold wronskian
  ring

end Wronskian

section GaloisRepresentation

variable {C K L : Type*} [Field C] [Field K] [Field L]
    [Algebra C K] [Algebra K L] [Algebra C L] [IsScalarTower C K L]
    [Differential L]

local notation "Gal" => differentialGaloisGroup K L

private theorem galois_fixes_constant (σ : Gal) (c : C) :
    σ.val (algebraMap C L c) = algebraMap C L c := by
  rw [IsScalarTower.algebraMap_apply C K L]
  exact σ.val.commutes _

private theorem galois_isSolution (σ : Gal) {r : K} {y : L}
    (hy : IsSolution r y) : IsSolution r (σ.val y) := by
  refine ⟨fun h ↦ hy.1 (σ.val.injective (h.trans (map_zero _).symm)), ?_⟩
  rw [← σ.property y, ← σ.property y′, hy.2, map_mul, σ.val.commutes]

private theorem wronskian_galois (σ : Gal) (y z : L) :
    wronskian (σ.val y) (σ.val z) = σ.val (wronskian y z) := by
  simp only [wronskian, ← σ.property y, ← σ.property z, map_sub, map_mul]

private theorem wronskian_linear_combinations {y z a b c d : L}
    (ha : a′ = 0) (hb : b′ = 0) (hc : c′ = 0) (hd : d′ = 0) :
    wronskian (a * y + b * z) (c * y + d * z) =
      (a * d - b * c) * wronskian y z := by
  simp only [wronskian, map_add, Derivation.leibniz, smul_eq_mul, ha, hb, hc, hd, mul_zero,
    add_zero]
  ring

/-- In the fundamental pair, the matrix of any differential automorphism
has determinant one (Kovacic, §1.3). -/
theorem galois_action_det_eq_one
    (constants : ∀ x : L, x′ = 0 ↔ x ∈ Set.range (algebraMap C L))
    (σ : Gal) {r : K} {y z : L} (hy : IsSolution r y) (hz : IsSolution r z)
    (hW : wronskian y z ≠ 0) (A : Matrix (Fin 2) (Fin 2) C)
    (h₀ : σ.val y = algebraMap C L (A 0 0) * y + algebraMap C L (A 1 0) * z)
    (h₁ : σ.val z = algebraMap C L (A 0 1) * y + algebraMap C L (A 1 1) * z) :
    A.det = 1 := by
  obtain ⟨w, hw⟩ := (constants _).mp (wronskian_deriv_eq_zero hy hz)
  have hfixed : σ.val (wronskian y z) = wronskian y z := by
    rw [← hw, galois_fixes_constant]
  have hc (c : C) : (algebraMap C L c)′ = 0 := (constants _).mpr ⟨c, rfl⟩
  have hmul := (wronskian_galois σ y z).trans hfixed
  rw [h₀, h₁, wronskian_linear_combinations (hc _) (hc _) (hc _) (hc _)] at hmul
  apply (algebraMap C L).injective
  rw [Matrix.det_fin_two, mul_comm (A 0 1) (A 1 0), map_sub, map_mul, map_mul, map_one]
  exact mul_right_cancel₀ hW (hmul.trans (one_mul _).symm)

private theorem galois_action_coefficients_unique
    (constants : ∀ x : L, x′ = 0 ↔ x ∈ Set.range (algebraMap C L))
    {y z : L} (hW : wronskian y z ≠ 0) {a b c d : C}
    (h : algebraMap C L a * y + algebraMap C L b * z =
      algebraMap C L c * y + algebraMap C L d * z) : a = c ∧ b = d := by
  have hc (t : C) : (algebraMap C L t)′ = 0 := (constants _).mpr ⟨t, rfl⟩
  have hd := congrArg (fun t : L ↦ t′) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hc, mul_zero, add_zero] at hd
  constructor <;> apply (algebraMap C L).injective <;> apply mul_right_cancel₀ hW
  · calc
      algebraMap C L a * wronskian y z =
          (algebraMap C L a * y + algebraMap C L b * z) * z′ -
          (algebraMap C L a * y′ + algebraMap C L b * z′) * z := by
        unfold wronskian
        ring
      _ = _ := by
        rw [h, hd]
        unfold wronskian
        ring
  · calc
      algebraMap C L b * wronskian y z =
          y * (algebraMap C L a * y′ + algebraMap C L b * z′) -
          y′ * (algebraMap C L a * y + algebraMap C L b * z) := by
        unfold wronskian
        ring
      _ = _ := by
        rw [h, hd]
        unfold wronskian
        ring

variable {r : K} {y z : L}

private theorem exists_galois_action_matrix
    (constants : ∀ x : L, x′ = 0 ↔ x ∈ Set.range (algebraMap C L))
    (hy : IsSolution r y) (hz : IsSolution r z) (hW : wronskian y z ≠ 0)
    (σ : Gal) : ∃ A : Matrix.SpecialLinearGroup (Fin 2) C,
      σ.val y = algebraMap C L (A 0 0) * y + algebraMap C L (A 1 0) * z ∧
      σ.val z = algebraMap C L (A 0 1) * y + algebraMap C L (A 1 1) * z := by
  obtain ⟨a, b, hab⟩ :=
    solution_eq_const_linear_combination (fun _ ↦ (constants _).mp) hy hz
      (galois_isSolution σ hy) hW
  obtain ⟨c, d, hcd⟩ :=
    solution_eq_const_linear_combination (fun _ ↦ (constants _).mp) hy hz
      (galois_isSolution σ hz) hW
  let A : Matrix (Fin 2) (Fin 2) C := !![a, c; b, d]
  exact ⟨⟨A, galois_action_det_eq_one constants σ hy hz hW A hab hcd⟩, hab, hcd⟩

private theorem sl₂_eq_of_columns {A B : Matrix.SpecialLinearGroup (Fin 2) C}
    (h₀ : A 0 0 = B 0 0 ∧ A 1 0 = B 1 0)
    (h₁ : A 0 1 = B 0 1 ∧ A 1 1 = B 1 1) : A = B := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h₀.1, h₁.1, h₀.2, h₁.2]

set_option backward.isDefEq.respectTransparency false in
/-- The monoid homomorphism obtained by taking the coefficients of the images of a
fundamental pair of solutions (Kovacic, §1.3). -/
noncomputable def galoisRepresentation
    (constants : ∀ x : L, x′ = 0 ↔ x ∈ Set.range (algebraMap C L))
    (hy : IsSolution r y) (hz : IsSolution r z) (hW : wronskian y z ≠ 0) :
    Gal →* Matrix.SpecialLinearGroup (Fin 2) C where
  toFun σ := (exists_galois_action_matrix constants hy hz hW σ).choose
  map_one' := by
    have h := (exists_galois_action_matrix constants hy hz hW (1 : Gal)).choose_spec
    apply sl₂_eq_of_columns
    · apply galois_action_coefficients_unique constants hW
      simpa using h.1.symm
    · apply galois_action_coefficients_unique constants hW
      simpa using h.2.symm
  map_mul' σ τ := by
    let A := (exists_galois_action_matrix constants hy hz hW σ).choose
    let B := (exists_galois_action_matrix constants hy hz hW τ).choose
    have hAy : σ.val y = algebraMap C L (A 0 0) * y + algebraMap C L (A 1 0) * z :=
      (exists_galois_action_matrix constants hy hz hW σ).choose_spec.1
    have hAz : σ.val z = algebraMap C L (A 0 1) * y + algebraMap C L (A 1 1) * z :=
      (exists_galois_action_matrix constants hy hz hW σ).choose_spec.2
    have hB := (exists_galois_action_matrix constants hy hz hW τ).choose_spec
    have hAB := (exists_galois_action_matrix constants hy hz hW (σ * τ)).choose_spec
    have action (v : L) (j : Fin 2)
        (hv : τ.val v = algebraMap C L (B 0 j) * y + algebraMap C L (B 1 j) * z) :
        (σ * τ).val v =
          algebraMap C L ((A * B) 0 j) * y + algebraMap C L ((A * B) 1 j) * z := by
      change σ.val (τ.val v) = _
      rw [hv, map_add, map_mul, map_mul, galois_fixes_constant, galois_fixes_constant, hAy, hAz]
      change _ = algebraMap C L ((A.val * B.val) 0 j) * y +
        algebraMap C L ((A.val * B.val) 1 j) * z
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
      ring
    exact sl₂_eq_of_columns
      (galois_action_coefficients_unique constants hW (hAB.1.symm.trans (action y 0 hB.1)))
      (galois_action_coefficients_unique constants hW (hAB.2.symm.trans (action z 1 hB.2)))

/-- On a field generated by the fundamental pair and its derivatives, the
solution representation determines the differential automorphism. -/
theorem galoisRepresentation_injective
    (constants : ∀ x : L, x′ = 0 ↔ x ∈ Set.range (algebraMap C L))
    (hy : IsSolution r y) (hz : IsSolution r z) (hW : wronskian y z ≠ 0)
    (hgen : IntermediateField.adjoin K ({y, z, y′, z′} : Set L) = ⊤) :
    Function.Injective (galoisRepresentation constants hy hz hW) := by
  intro σ τ h
  have hσ := (exists_galois_action_matrix constants hy hz hW σ).choose_spec
  have hτ := (exists_galois_action_matrix constants hy hz hW τ).choose_spec
  change (exists_galois_action_matrix constants hy hz hW σ).choose =
    (exists_galois_action_matrix constants hy hz hW τ).choose at h
  rw [h] at hσ
  have hy₀ := hσ.1.trans hτ.1.symm
  have hz₀ := hσ.2.trans hτ.2.symm
  apply Subtype.ext
  ext x
  have hx : x ∈ IntermediateField.adjoin K ({y, z, y′, z′} : Set L) := by simp [hgen]
  induction hx using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hy₀
    · exact hz₀
    · rw [σ.property, τ.property, hy₀]
    · rw [σ.property, τ.property, hz₀]
  | algebraMap a => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | inv a _ ha => simp only [map_inv₀, ha]
  | mul a b _ _ ha hb => simp only [map_mul, ha, hb]

/-- Build the system used in the four-case theorem from a fundamental pair.
Spanning and the faithful determinant-one action follow from the pair. -/
noncomputable def PicardVessiotSystem.ofFundamentalPair
    (y z : L) (hy : IsSolution r y) (hz : IsSolution r z)
    (hW : wronskian y z ≠ 0)
    (hgen : IntermediateField.adjoin K ({y, z, y′, z′} : Set L) = ⊤)
    (constants : ∀ x : L, x′ = 0 ↔ x ∈ Set.range (algebraMap C L)) :
    PicardVessiotSystem (L := L) C r where
  y₀ := y
  y₁ := z
  solution₀ := hy
  solution₁ := hz
  wronskian_ne_zero := hW
  spans _ hu := solution_eq_const_linear_combination (fun _ ↦ (constants _).mp) hy hz hu hW
  generates := hgen
  constants := constants
  representation := galoisRepresentation constants hy hz hW
  faithful := galoisRepresentation_injective constants hy hz hW hgen
  action₀ σ := (exists_galois_action_matrix constants hy hz hW σ).choose_spec.1
  action₁ σ := (exists_galois_action_matrix constants hy hz hW σ).choose_spec.2

end GaloisRepresentation

section SubgroupClassification

open Matrix

variable {F : Type*} [Field F]

/-- A matrix conjugating a nontrivial upper unipotent into an upper
triangular matrix is upper triangular (Kovacic, §1.4). -/
theorem upper_triangular_of_conj_unipotent
    (A B : Matrix (Fin 2) (Fin 2) F) {t : F} (ht : t ≠ 0)
    (hB : B 1 0 = 0) (h : A * !![1, t; 0, 1] = B * A) :
    A 1 0 = 0 := by
  by_contra hA
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 0) h
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, hB] at h₀ h₁
  have hd : B 1 1 = 1 := mul_right_cancel₀ hA (by simpa using h₀.symm)
  rw [hd, one_mul] at h₁
  exact (mul_ne_zero hA ht) (add_right_cancel (h₁.trans (zero_add _).symm))

/-- A matrix which conjugates a diagonal matrix with distinct eigenvalues
to a diagonal matrix is diagonal or antidiagonal (Kovacic, §1.4). -/
theorem diagonal_or_antidiagonal_of_conj_diagonal
    (A : Matrix (Fin 2) (Fin 2) F) (hdet : A.det ≠ 0)
    {a b c d : F} (hab : a ≠ b) (h : A * !![a, 0; 0, b] = !![c, 0; 0, d] * A) :
    (A 0 1 = 0 ∧ A 1 0 = 0) ∨ (A 0 0 = 0 ∧ A 1 1 = 0) := by
  have h₀₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) h
  have h₀₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 1) h
  have h₁₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 0) h
  have h₁₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀₀ h₀₁ h₁₀ h₁₁
  have row {u v e : F} (hu : u * a = e * u) (hv : v * b = e * v) :
      u = 0 ∨ v = 0 := by
    by_cases h₀ : u = 0
    · exact Or.inl h₀
    by_cases h₁ : v = 0
    · exact Or.inr h₁
    have ha : a = e := mul_left_cancel₀ h₀ (hu.trans (mul_comm _ _))
    have hb : b = e := mul_left_cancel₀ h₁ (hv.trans (mul_comm _ _))
    exact (hab (ha.trans hb.symm)).elim
  rcases row h₀₀ h₀₁ with ha | hb <;> rcases row h₁₀ h₁₁ with hc | hd
  · exact (hdet (by simp [Matrix.det_fin_two, ha, hc])).elim
  · exact Or.inr ⟨ha, hd⟩
  · exact Or.inl ⟨hb, hc⟩
  · exact (hdet (by simp [Matrix.det_fin_two, hb, hd])).elim

end SubgroupClassification

end AlgebraAiLean.Kovacic

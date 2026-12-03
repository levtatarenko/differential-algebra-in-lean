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

end AlgebraAiLean.Kovacic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Set.Function
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Cartier's lemma

This file develops the differential-module part of Lemma 13.2.  The scalar
field hypothesis in the source is `[K : K^p] = p`. We first prove the module argument, then derive its scalar integration and
linearity inputs in the normalized coordinate of the book.
We use Mathlib's notation `f^[n] x` for applying `f` to `x` exactly `n` times.
-/

namespace AlgebraAiLean.Cartier

open Module
open FiniteDimensional

universe u v

/-- A differential module written as an additive operator satisfying Leibniz. -/
structure DifferentialModule (K : Type u) (M : Type v)
    [Field K] [AddCommGroup M] [Module K M] where
  deriv : K →+ K
  deriv_mul : ∀ a b, deriv (a * b) = deriv a * b + a * deriv b
  op : M →+ M
  leibniz : ∀ a x, op (a • x) = deriv a • x + a • op x

/-- If `x` is horizontal, differentiating the scalar multiple `a • x` repeatedly
only differentiates the scalar. In other words, the `n`th iterate on `a • x`
is the `n`th iterate of the field derivation on `a`, multiplied by `x`. -/
theorem iterateOp_smul_of_horizontal
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (D : DifferentialModule K M) (n : ℕ) (a : K) (x : M)
    (hx : D.op x = 0) :
    D.op^[n] (a • x) = D.deriv^[n] a • x := by
  have h : Function.Semiconj (fun c : K => c • x) D.deriv D.op := by
    intro c
    simp [D.leibniz, hx]
  exact (h.iterate_right n a).symm

/-- If some iterate of `f` sends a nonzero element to zero, then `f` sends
some nonzero element to zero in one step. Otherwise every iterate would
preserve the set of nonzero elements. -/
theorem nilpotent_has_nonzero_kernel
    {α : Type u} [Zero α] (f : α → α) :
    ∀ n x, x ≠ 0 → f^[n] x = 0 → ∃ y, y ≠ 0 ∧ f y = 0 := by
  intro n x hx hzero
  by_contra h
  have nonzero : Set.MapsTo f {y | y ≠ 0} {y | y ≠ 0} := by
    intro y hy hfy
    exact h ⟨y, hy, hfy⟩
  exact (nonzero.iterate n hx) hzero

/-- The operator induced by `D.op` on the quotient `M ⧸ S`. Stability of `S`
ensures that the result does not depend on which representative is chosen. -/
noncomputable def quotientOp
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (D : DifferentialModule K M) (S : Submodule K M)
    (hS : ∀ x, x ∈ S → D.op x ∈ S) : M ⧸ S →+ M ⧸ S := by
  let f : M →+ M ⧸ S := (S.mkQ).toAddMonoidHom.comp D.op
  have hf : S.toAddSubgroup ≤ f.ker := by
    intro x hx
    change (Submodule.Quotient.mk (D.op x) : M ⧸ S) = 0
    exact (Submodule.Quotient.mk_eq_zero S).2 (hS x hx)
  exact QuotientAddGroup.lift S.toAddSubgroup f hf

/- For a vector `x`, applying the induced operator to its quotient class gives
the quotient class of `D.op x`. Thus the quotient operator acts on a class by
applying the original operator to any representative. -/
@[simp] theorem quotientOp_mk
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (D : DifferentialModule K M) (S : Submodule K M)
    (hS : ∀ x, x ∈ S → D.op x ∈ S) (x : M) :
    quotientOp D S hS (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.op x) := rfl

/-- Give `M ⧸ S` the quotient differential-module structure, using the
operator induced by `quotientOp`. The Leibniz rule descends from `D`. -/
noncomputable def quotientModule
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (D : DifferentialModule K M) (S : Submodule K M)
    (hS : ∀ x, x ∈ S → D.op x ∈ S) :
    DifferentialModule K (M ⧸ S) where
  deriv := D.deriv
  deriv_mul := D.deriv_mul
  op := quotientOp D S hS
  leibniz := by
    intro a q
    refine Submodule.Quotient.induction_on S q ?_
    intro x
    change Submodule.Quotient.mk (D.op (a • x)) =
      D.deriv a • Submodule.Quotient.mk x + a • Submodule.Quotient.mk (D.op x)
    rw [D.leibniz]
    simp

/-- Iterating the quotient operator `n` times on the class of `x` gives the
class of the result of iterating the original operator `n` times on `x`. -/
theorem quotientIterateOp_mk
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (D : DifferentialModule K M) (S : Submodule K M)
    (hS : ∀ x, x ∈ S → D.op x ∈ S) (n : ℕ) (x : M) :
    (quotientOp D S hS)^[n] (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.op^[n] x) := by
  have h : Function.Semiconj (Submodule.Quotient.mk (p := S)) D.op (quotientOp D S hS) :=
    fun y => (quotientOp_mk D S hS y).symm
  exact (h.iterate_right n x).symm

/-- If the `p`th iterate of the connection is zero and the scalar integration
hypothesis holds, there is a basis consisting of horizontal vectors.

In plain English, on a finite-dimensional differential module, vanishing of
the `p`th iterate gives a basis of vectors killed by the connection, provided
the scalar integration fact `hprimitive` is available. In the proof, one finds
a horizontal vector, passes to the quotient by its span, applies induction,
and adjusts lifts of the quotient basis to make them horizontal. The book
derives `hprimitive` from `[K : K^p] = p` and its chosen derivation; here that
scalar fact is an explicit hypothesis. -/
theorem exists_horizontal_basis_of_pth_iterate_zero
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M]
    (D : DifferentialModule K M) (p : ℕ) (hp : 0 < p)
    (hprimitive : ∀ a, D.deriv^[p - 1] a = 0 → ∃ g, D.deriv g = a)
    (hzero : ∀ x, D.op^[p] x = 0) :
    ∃ (ι : Type v) (b : Basis ι K M), ∀ i, D.op (b i) = 0 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ (M : Type v) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      (D : DifferentialModule K M)
      (hprimitive : ∀ a, D.deriv^[p - 1] a = 0 → ∃ g, D.deriv g = a)
      (hzero : ∀ x, D.op^[p] x = 0),
      finrank K M = n →
      ∃ (ι : Type v) (b : Basis ι K M), ∀ i, D.op (b i) = 0
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro M _ _ _ D hprimitive hzero hdim
        cases n with
        | zero =>
            have hdim0 : finrank K M = 0 := by simpa using hdim
            let ι : Type v := ULift (Fin 0)
            refine ⟨ι, basisOfFinrankZero hdim0, ?_⟩
            intro i
            exact Fin.elim0 i.down
        | succ n =>
            have hdim' : finrank K M = n + 1 := hdim
            have hpos : 0 < finrank K M := by
              rw [hdim']
              exact Nat.zero_lt_succ n
            obtain ⟨m, hm⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
            obtain ⟨e, he0, he⟩ := nilpotent_has_nonzero_kernel D.op p m hm (hzero m)
            let S : Submodule K M := K ∙ e
            have hSstable : ∀ x, x ∈ S → D.op x ∈ S := by
              intro x hx
              obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
              rw [D.leibniz, he, smul_zero, add_zero]
              exact S.smul_mem (D.deriv a) (Submodule.mem_span_singleton_self e)
            let Dq : DifferentialModule K (M ⧸ S) := quotientModule D S hSstable
            have hzeroq : ∀ q, Dq.op^[p] q = 0 := by
              intro q
              obtain ⟨x, rfl⟩ := S.mkQ_surjective q
              change (quotientOp D S hSstable)^[p] (Submodule.Quotient.mk x) = 0
              rw [quotientIterateOp_mk]
              simp [hzero x]
            have hSdim : finrank K S = 1 := by
              simpa [S] using (finrank_span_singleton (K := K) he0)
            have hqdim : finrank K (M ⧸ S) = n := by
              have hsum := S.finrank_quotient_add_finrank
              rw [hSdim, hdim'] at hsum
              exact Nat.add_right_cancel hsum
            obtain ⟨ι, bq, hbq⟩ :=
              ih n (Nat.lt_succ_self n) (M ⧸ S) Dq hprimitive hzeroq hqdim
            let lift : ι → M := fun i => Classical.choose (S.mkQ_surjective (bq i))
            have hlift : ∀ i, S.mkQ (lift i) = bq i := by
              intro i
              exact Classical.choose_spec (S.mkQ_surjective (bq i))
            have hderivLift : ∀ i, D.op (lift i) ∈ S := by
              intro i
              have hq : quotientOp D S hSstable (S.mkQ (lift i)) = 0 := by
                rw [hlift i]
                exact hbq i
              have hmk : (Submodule.Quotient.mk (D.op (lift i)) : M ⧸ S) = 0 := by
                simpa using hq
              exact (Submodule.Quotient.mk_eq_zero S).1 hmk
            let coeff : ι → K := fun i =>
              Classical.choose (Submodule.mem_span_singleton.mp (hderivLift i))
            have hcoeff : ∀ i, coeff i • e = D.op (lift i) := by
              intro i
              exact Classical.choose_spec
                (Submodule.mem_span_singleton.mp (hderivLift i))
            have hcoeffDeriv : ∀ i, D.deriv^[p - 1] (coeff i) = 0 := by
              intro i
              have hiter := hzero (lift i)
              rw [← Nat.sub_add_cancel hp, Function.iterate_succ_apply, ← hcoeff i] at hiter
              rw [iterateOp_smul_of_horizontal D (p - 1) (coeff i) e he] at hiter
              exact (smul_eq_zero.mp hiter).resolve_right he0
            let primitive : ι → K := fun i =>
              Classical.choose (hprimitive (coeff i) (hcoeffDeriv i))
            have hprimitiveCoeff : ∀ i, D.deriv (primitive i) = coeff i := by
              intro i
              exact Classical.choose_spec (hprimitive (coeff i) (hcoeffDeriv i))
            let horizontalLift : ι → M := fun i => lift i - primitive i • e
            have hhorizontalLift : ∀ i, D.op (horizontalLift i) = 0 := by
              intro i
              simp only [horizontalLift, D.op.map_sub]
              rw [← hcoeff i, D.leibniz, hprimitiveCoeff i, he]
              simp
            let W : Submodule K M := Submodule.span K {x | D.op x = 0}
            have heW : e ∈ W := by
              apply Submodule.subset_span
              exact he
            have hSle : S ≤ W := by
              apply Submodule.span_le.mpr
              intro x hx
              obtain rfl := Set.mem_singleton_iff.mp hx
              exact heW
            have hhorizontalW : ∀ i, horizontalLift i ∈ W := by
              intro i
              apply Submodule.subset_span
              exact hhorizontalLift i
            have heS : S.mkQ e = 0 := by
              apply (Submodule.Quotient.mk_eq_zero S).2
              exact Submodule.mem_span_singleton_self e
            have hhorizontalQuot : ∀ i, S.mkQ (horizontalLift i) = bq i := by
              intro i
              change S.mkQ (lift i - primitive i • e) = bq i
              rw [map_sub, hlift i, map_smul, heS]
              simp
            have hmap : W.map S.mkQ = ⊤ := by
              apply top_unique
              rw [← bq.span_eq]
              apply Submodule.span_le.mpr
              rintro _ ⟨i, rfl⟩
              exact ⟨horizontalLift i, hhorizontalW i, hhorizontalQuot i⟩
            have hspan : ⊤ ≤ W := by
              have hsup := (S.map_mkQ_eq_top W).mp hmap
              rw [sup_eq_right.mpr hSle] at hsup
              exact hsup.ge
            let b := Basis.ofSpan hspan
            refine ⟨_, b, ?_⟩
            intro i
            exact Basis.ofSpan_subset hspan ⟨i, rfl⟩
  exact hP (finrank K M) M D hprimitive hzero rfl

/-- Cartier's lemma: zero p-curvature is equivalent to a horizontal basis.

In plain English, the p-curvature vanishes exactly when the module has a basis
whose vectors are all killed by the connection. Here `pcurvature` is supplied
as a K-linear map and `hpcurvature` states that it acts by the `p`th iterate.
The scalar integration fact `hprimitive` is also an explicit hypothesis; the
book obtains it from `[K : K^p] = p` and its chosen derivation. -/
theorem cartier_lemma
    {K : Type u} {M : Type v} (p : ℕ) [Field K] [CharP K p] [Fact p.Prime]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (D : DifferentialModule K M) (hp : 0 < p)
    (pcurvature : M →ₗ[K] M)
    (hpcurvature : ∀ x, pcurvature x = D.op^[p] x)
    (hprimitive : ∀ a, D.deriv^[p - 1] a = 0 → ∃ g, D.deriv g = a) :
    pcurvature = 0 ↔ ∃ (ι : Type v) (b : Basis ι K M), ∀ i, D.op (b i) = 0 := by
  constructor
  · intro hzero
    apply exists_horizontal_basis_of_pth_iterate_zero D p hp hprimitive
    intro x
    rw [← hpcurvature x, hzero]
    rfl
  · rintro ⟨ι, b, hb⟩
    apply b.ext
    intro i
    rw [hpcurvature, ← Nat.sub_add_cancel hp, Function.iterate_succ_apply, hb i]
    exact Function.iterate_fixed D.op.map_zero _

section
variable {K : Type u} [Field K] {p : ℕ} [CharP K p]
variable (d : K →+ K) (hd : ∀ a b, d (a * b) = d a * b + a * d b)
variable (t : K) (ht : d t = 1)

include hd in
private theorem deriv_one : d 1 = 0 := by
  have h := hd 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (show d 1 + d 1 = d 1 + 0 by simpa only [add_zero] using h.symm)

include hd in
private theorem deriv_natCast (n : ℕ) : d (n : K) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih, deriv_one d hd]

include hd ht in
private theorem deriv_pow_succ (n : ℕ) : d (t ^ (n + 1)) = (↑(n + 1) : K) * t ^ n := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
      rw [pow_succ t (n + 1), hd, ih, ht, pow_succ t n]
      simp only [Nat.cast_succ]
      ring

/-- A power of the parameter divided by the appropriate factorial. -/
private noncomputable def coordinatePower (n : ℕ) : K :=
  t ^ n * (↑(n.factorial) : K)⁻¹

include hd ht in
private theorem deriv_coordinatePower (n : ℕ) (hn : n + 1 < p) :
    d (coordinatePower t (n + 1)) = coordinatePower t n := by
  have hcast (j : ℕ) (hj : 0 < j) (hj' : j < p) : (j : K) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt hj hj') ((CharP.cast_eq_zero_iff K p j).mp h)
  have hfact : ∀ j < p, (↑(j.factorial) : K) ≠ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact mul_ne_zero (hcast _ (Nat.succ_pos _) hj) (ih (Nat.lt_of_succ_lt hj))
  have hi : d (↑((n + 1).factorial) : K)⁻¹ = 0 := by
    have h := hd (↑((n + 1).factorial) : K)⁻¹ (↑((n + 1).factorial) : K)
    rw [inv_mul_cancel₀ (hfact _ hn), deriv_one d hd, deriv_natCast d hd, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hfact _ hn)
  unfold coordinatePower
  rw [hd, deriv_pow_succ d hd t ht, hi, mul_zero, add_zero, Nat.factorial_succ, Nat.cast_mul]
  rw [mul_inv_rev]
  calc
    _ = (↑(n.factorial) : K)⁻¹ * t ^ n *
        ((↑(n + 1) : K) * (↑(n + 1) : K)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hcast _ (Nat.succ_pos _) hn), mul_one, mul_comm]

include hd ht in
private theorem iterate_coordinatePower (n : ℕ) (hn : n < p) :
    d^[n] (coordinatePower t n) = 1 := by
  induction n with
  | zero => simp [coordinatePower]
  | succ n ih =>
      rw [Function.iterate_succ_apply, deriv_coordinatePower d hd t ht n hn]
      exact ih (Nat.lt_of_succ_lt hn)

private theorem iterate_map_sub (n : ℕ) (a b : K) :
    d^[n] (a - b) = d^[n] a - d^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

include hd in
private theorem iterate_mul_constant (n : ℕ) (c a : K) (hc : d c = 0) :
    d^[n] (c * a) = c * d^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, hd, hc, zero_mul, zero_add, ih]

include hd ht in
/-- A scalar killed by fewer than `p` derivatives has a primitive.
The proof removes the highest divided power of the coordinate at each step. -/
theorem primitive_of_iterate_zero (n : ℕ) (hn : n < p) (a : K)
    (ha : d^[n] a = 0) : ∃ g, d g = a := by
  induction n generalizing a with
  | zero =>
      change a = 0 at ha
      exact ⟨0, by simp [ha]⟩
  | succ n ih =>
      let c := d^[n] a
      have hc : d c = 0 := by rwa [Function.iterate_succ_apply'] at ha
      let b := c * coordinatePower t n
      have hab : d^[n] (a - b) = 0 := by
        rw [iterate_map_sub, show b = c * coordinatePower t n from rfl,
          iterate_mul_constant d hd n _ _ hc,
          iterate_coordinatePower d hd t ht n (Nat.lt_of_succ_lt hn), mul_one]
        exact sub_self c
      obtain ⟨g, hg⟩ := ih (Nat.lt_of_succ_lt hn) _ hab
      refine ⟨g + c * coordinatePower t (n + 1), ?_⟩
      rw [map_add, hg, hd, hc, zero_mul, zero_add, deriv_coordinatePower d hd t ht n hn]
      exact sub_add_cancel a b

include hd ht in
private theorem iterate_coordinatePower_eq_zero (j n : ℕ) (hj : j < p) (hjn : j < n) :
    d^[n] (coordinatePower t j) = 0 := by
  induction j generalizing n with
  | zero =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjn)
      rw [Function.iterate_succ_apply]
      simp [coordinatePower, deriv_one d hd, Function.iterate_fixed d.map_zero]
  | succ j ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hjn))
      rw [Function.iterate_succ_apply, deriv_coordinatePower d hd t ht j hj]
      exact ih n (Nat.lt_of_succ_lt hj) (Nat.lt_of_succ_lt_succ hjn)

include hd in
private theorem deriv_pth_power_zero (x : K) : d (x ^ p) = 0 := by
  have hpow : ∀ n : ℕ, d (x ^ (n + 1)) = (↑(n + 1) : K) * x ^ n * d x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ x (n + 1), hd, ih, pow_succ x n]
        simp only [Nat.cast_succ]
        ring
  cases p with
  | zero => simpa using deriv_one d hd
  | succ n => rw [hpow, CharP.cast_eq_zero K (n + 1), zero_mul, zero_mul]

include hd ht in
/-- In degree `p` over the Frobenius image, the divided powers form a basis.
The next derivative of each basis vector is zero after at most `p` steps. -/
theorem scalar_pth_iterate_zero [Fact p.Prime]
    (hdegree : finrank (frobenius K p).fieldRange K = p) (x : K) : d^[p] x = 0 := by
  let F := (frobenius K p).fieldRange
  have hconstant (a : F) : d (a : K) = 0 := by
    obtain ⟨y, hy⟩ := a.property
    change y ^ p = (a : K) at hy
    rw [← hy]
    exact deriv_pth_power_zero d hd y
  let L : K →ₗ[F] K :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun a y => by
        change d ((a : K) * y) = (a : K) * d y
        rw [hd, hconstant a, zero_mul, zero_add] }
  have hkill (j n : ℕ) (hj : j < p) (hjn : j < n) :
      (L ^ n) (coordinatePower t j) = 0 := by
    rw [Module.End.pow_apply]
    exact iterate_coordinatePower_eq_zero d hd t ht j n hj hjn
  have hli : ∀ n ≤ p, LinearIndependent F (fun i : Fin n => coordinatePower t i) := by
    intro n
    induction n with
    | zero => intro _; exact linearIndependent_empty_type
    | succ n ih =>
        intro hn
        have hsnoc : (fun i : Fin (n + 1) => coordinatePower t i) =
            Fin.snoc (fun i : Fin n => coordinatePower t i) (coordinatePower t n) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        rw [hsnoc, linearIndependent_finSnoc]
        refine ⟨ih (Nat.le_of_succ_le hn), ?_⟩
        have hspan : Submodule.span F (Set.range (fun i : Fin n => coordinatePower t i)) ≤
            LinearMap.ker (L ^ n) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact hkill i n (i.isLt.trans_le (Nat.le_of_succ_le hn)) i.isLt
        intro hm
        have hz : (L ^ n) (coordinatePower t n) = 0 := hspan hm
        rw [Module.End.pow_apply] at hz
        change d^[n] (coordinatePower t n) = 0 at hz
        rw [iterate_coordinatePower d hd t ht n (by omega)] at hz
        exact one_ne_zero hz
  have : Nonempty (Fin p) := ⟨⟨0, (Fact.out : p.Prime).pos⟩⟩
  have htop := (hli p le_rfl).span_eq_top_of_card_eq_finrank (by simpa [F] using hdegree.symm)
  have hspan : Submodule.span F (Set.range (fun i : Fin p => coordinatePower t i)) ≤
      LinearMap.ker (L ^ p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hkill i p i.isLt i.isLt
  rw [htop] at hspan
  have hz : (L ^ p) x = 0 := hspan Submodule.mem_top
  rw [Module.End.pow_apply] at hz
  exact hz

end

section
variable {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
variable {p : ℕ} [CharP K p] [Fact p.Prime]

/-- If the scalar derivation has zero `p`th iterate, the connection's
`p`th iterate is linear. The characteristic-`p` binomial identity is
applied to commuting postcomposition and precomposition operators. -/
def pcurvatureOfScalarIterateZero (D : DifferentialModule K M)
    (hδ : ∀ a, D.deriv^[p] a = 0) : M →ₗ[K] M where
  toFun := D.op^[p]
  map_add' := by
    intro x y
    have hadd (n : ℕ) : D.op^[n] (x + y) = D.op^[n] x + D.op^[n] y := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
    exact hadd p
  map_smul' := by
    intro a x
    let W := K →+ M
    let L : AddMonoid.End W :=
      { toFun := fun f => D.op.comp f
        map_zero' := by ext b; exact D.op.map_zero
        map_add' := by intro f g; ext b; exact D.op.map_add (f b) (g b) }
    let R : AddMonoid.End W :=
      { toFun := fun f => f.comp D.deriv
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let S := L - R
    have hcomm : Commute L R := by
      apply AddMonoidHom.ext
      intro f
      rfl
    have hSR : Commute S R := hcomm.sub_left (Commute.refl R)
    have hpzero : (p : AddMonoid.End W) = 0 := by
      apply AddMonoidHom.ext
      intro f
      apply AddMonoidHom.ext
      intro b
      change p • f b = 0
      rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
    have hpow : L ^ p = S ^ p + R ^ p := by
      have h := hSR.add_pow_prime_eq' (Fact.out : p.Prime)
      simpa only [S, sub_add_cancel, hpzero, zero_mul, add_zero] using h
    let m : M → W := fun y =>
      { toFun := fun b => b • y
        map_zero' := zero_smul K y
        map_add' := fun b c => add_smul b c y }
    have hstep (y : M) : S (m y) = m (D.op y) := by
      apply AddMonoidHom.ext
      intro b
      change D.op (b • y) - D.deriv b • y = b • D.op y
      rw [D.leibniz, add_sub_cancel_left]
    have hS : Function.Semiconj m D.op S := fun y => (hstep y).symm
    have hL (n : ℕ) (f : W) (b : K) : (L ^ n) f b = D.op^[n] (f b) := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [pow_succ', Function.iterate_succ_apply']
          change D.op ((L ^ n) f b) = _
          rw [ih]
    have hR (n : ℕ) (f : W) (b : K) : (R ^ n) f b = f (D.deriv^[n] b) := by
      induction n generalizing b with
      | zero => rfl
      | succ n ih =>
          rw [pow_succ', Function.iterate_succ_apply]
          change (R ^ n) f (D.deriv b) = _
          exact ih _
    have h := congrArg (fun f : AddMonoid.End W => f (m x) a) hpow
    change (L ^ p) (m x) a = (S ^ p) (m x) a + (R ^ p) (m x) a at h
    have hs : (S ^ p) (m x) a = a • D.op^[p] x := by
      rw [AddMonoid.End.coe_pow]
      exact congrArg (fun f : W => f a) (hS.iterate_right p x).symm
    rw [hL, hs, hR, hδ, map_zero, add_zero] at h
    change D.op^[p] (a • x) = a • D.op^[p] x
    exact h

@[simp] theorem pcurvatureOfScalarIterateZero_apply (D : DifferentialModule K M)
    (hδ : ∀ a, D.deriv^[p] a = 0) (x : M) :
    pcurvatureOfScalarIterateZero D hδ x = D.op^[p] x := rfl

/-- Cartier's lemma over a field of degree `p` over its subfield of
`p`th powers. The derivation is normalized by the coordinate `t`. -/
theorem cartier_lemma_of_frobenius_degree [FiniteDimensional K M]
    (D : DifferentialModule K M)
    (hdegree : finrank (frobenius K p).fieldRange K = p) (t : K) (ht : D.deriv t = 1) :
    (∀ x, D.op^[p] x = 0) ↔ ∃ (ι : Type v) (b : Basis ι K M), ∀ i, D.op (b i) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let ψ := pcurvatureOfScalarIterateZero D
    (scalar_pth_iterate_zero D.deriv D.deriv_mul t ht hdegree)
  have hψ (x : M) : ψ x = D.op^[p] x := rfl
  have hzero : (∀ x, D.op^[p] x = 0) ↔ ψ = 0 := by
    constructor
    · intro h
      exact LinearMap.ext fun x => (hψ x).trans (h x)
    · intro h x
      rw [← hψ, h]
      rfl
  exact hzero.trans (cartier_lemma p D hp ψ hψ
    (primitive_of_iterate_zero D.deriv D.deriv_mul t ht (p - 1) (by omega)))

end

end AlgebraAiLean.Cartier

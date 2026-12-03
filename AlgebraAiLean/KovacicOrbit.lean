import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Tactic.Ring

namespace AlgebraAiLean.Kovacic

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The two elementary symmetric functions descend even if the group swaps the roots. -/
theorem quadratic_of_pair (G : Subgroup (L ≃ₐ[K] L))
    (fixed : ∀ a : L, (∀ σ : G, σ.val a = a) → a ∈ Set.range (algebraMap K L))
    {a b : L} (pair : ∀ σ : G,
      (σ.val a = a ∧ σ.val b = b) ∨ (σ.val a = b ∧ σ.val b = a))
    (ha : a ∉ Set.range (algebraMap K L)) : (minpoly K a).natDegree = 2 := by
  obtain ⟨s, hs⟩ := fixed (a + b) fun σ ↦ by
    rcases pair σ with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [h, k, add_comm]
  obtain ⟨t, ht⟩ := fixed (a * b) fun σ ↦ by
    rcases pair σ with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [h, k, mul_comm]
  let q : K[X] := C 1 * X ^ 2 + C (-s) * X + C t
  have hm : q.Monic := by
    change (C 1 * X ^ 2 + C (-s) * X + C t).leadingCoeff = 1
    exact leadingCoeff_quadratic one_ne_zero
  have he : aeval a q = 0 := by simp [q, hs, ht]; ring
  have hi : IsIntegral K a := ⟨q, hm, he⟩
  apply le_antisymm _ ((minpoly.two_le_natDegree_iff hi).2 ha)
  exact (natDegree_le_of_dvd (minpoly.dvd K a he) hm.ne_zero).trans natDegree_quadratic_le

/-- Over its fixed field, a finite group has only algebraic elements. -/
theorem algebraic_of_finite (G : Subgroup (L ≃ₐ[K] L)) [Finite G]
    (fixed : ∀ a : L, (∀ σ : G, σ.val a = a) → a ∈ Set.range (algebraMap K L))
    (a : L) : IsAlgebraic K a := by
  letI : Algebra.IsInvariant K L G := ⟨fixed⟩
  exact ((Algebra.IsInvariant.isIntegral K L G).isIntegral a).isAlgebraic

end AlgebraAiLean.Kovacic

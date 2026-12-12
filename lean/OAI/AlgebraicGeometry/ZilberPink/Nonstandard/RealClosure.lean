module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Real closed nonstandard field
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open ComplexAPI

variable [M : World] [Arith M]

/-- Coordinates over the real subfield. -/
def complexCoords : (★ ℂ) ≃ₗ[★ ℝ] ((★ ℝ) × (★ ℝ)) where
  toFun z := (cre z, cim z)
  invFun x := (x.1 : ★ ℂ) + (x.2 : ★ ℂ) * cI
  left_inv := re_add_im
  right_inv := by
    intro x
    apply Prod.ext
    · dsimp; rw [re_add, re_mul, re_real, re_real, im_real, re_cI]; ring
    · dsimp; rw [im_add, im_mul, im_real, re_real, im_real, im_cI]; ring
  map_add' := by
    intro x y
    rw [re_add, im_add]
    rfl
  map_smul' := by
    intro x z
    rw [Algebra.smul_def, ← coeRC, re_mul, im_mul, re_real, im_real, zero_mul, sub_zero,
      zero_mul, add_zero]
    rfl

theorem finrank_RC : Module.finrank (★ ℝ) (★ ℂ) = 2 := by
  rw [complexCoords.finrank_eq, Module.finrank_prod]
  simp

scoped instance finiteDim_RC : FiniteDimensional (★ ℝ) (★ ℂ) :=
  FiniteDimensional.of_finrank_pos (by rw [finrank_RC]; decide)

open Polynomial

omit M [Arith M] in
/-- If an extension of degree at most two is algebraically closed,
every odd-degree polynomial has a root. -/
theorem odd_root_of_small_extension {K : Type*} [Field K]
    (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ 2) {p : Polynomial K}
    (hp : Odd p.natDegree) : ∃ x, p.IsRoot x := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hp' := natDegree_pos_iff_degree_pos.mp hp.pos
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero L p hp'.ne'
    have hi := Algebra.IsIntegral.isIntegral (R := K) z
    have hmin := minpoly.natDegree_pos hi
    have hmax := (minpoly.natDegree_le z).trans hd
    rcases show (minpoly K z).natDegree = 1 ∨ (minpoly K z).natDegree = 2 from by omega with h | h
    · obtain ⟨x,rfl⟩ := minpoly.natDegree_eq_one_iff.mp h
      refine ⟨x, ?_⟩
      rwa [aeval_algebraMap_apply, map_eq_zero] at hz
    · obtain ⟨q,rfl⟩ := minpoly.dvd K z hz
      have hne := ne_zero_of_degree_gt hp'
      rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), h] at hp hn
      have hq : Odd q.natDegree := by rw [Nat.odd_iff] at hp ⊢; omega
      obtain ⟨x,hx⟩ := ih q.natDegree (by omega) hq rfl
      exact ⟨x, by rw [IsRoot, eval_mul, hx, mul_zero]⟩

scoped instance realClosed : IsRealClosed (★ ℝ) :=
  IsRealClosed.of_linearOrderedField
    (fun {x} h => ⟨sSqrt x, by rw [← sq, RealAPI.sq_sqrt h]⟩)
    (fun h => odd_root_of_small_extension (★ ℂ) finrank_RC.le h)

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard

module

public import OAI.NumberTheory.Langlands.Balance.PD
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
## Strict monotonicity in quadratic forms for geometric mean
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n k : Type} [Fintype n] [Fintype k]

/-- Real quadratic form. -/
def q (x : n → ℂ) (M : Mat n) : ℝ := (star x ⬝ᵥ M *ᵥ x).re

variable {M N : Mat n} {x : n → ℂ}

theorem q_zero (M : Mat n) : q 0 M = 0 := by simp [q]

theorem q_sub : q x (M - N) = q x M - q x N := by
  simp only [q, sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem q_smul (t : ℝ) : q x (t • M) = t * q x M := by
  rw [q, smul_mulVec, dotProduct_smul, Complex.smul_re]; rfl

@[fun_prop] theorem continuous_q (x : n → ℂ) : Continuous (q x) := by
  unfold q; fun_prop

theorem q_nonneg (h : 0 ≤ M) : 0 ≤ q x M := h.posSemidef.re_dotProduct_nonneg x

theorem q_mono (h : M ≤ N) : q x M ≤ q x N := by
  rw [← sub_nonneg, ← q_sub]
  exact q_nonneg (sub_nonneg.mpr h)

theorem kern (h : 0 ≤ M) (e : q x M = 0) : M *ᵥ x = 0 := by
  apply h.posSemidef.dotProduct_mulVec_zero_iff.mp
  have hi := (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg x)).2
  exact Complex.ext e hi.symm

theorem posDef (h : 0 ≤ M) (k : ∀ y, q y M = 0 → y = 0) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos h.posSemidef.isHermitian (fun y hy =>
    lt_of_le_of_ne (h.posSemidef.dotProduct_mulVec_nonneg y) (fun e => hy (k y ?_)))
  rw [q, ← e, Complex.zero_re]

theorem q_mul (f : Matrix n k ℂ) (y : k → ℂ) :
    q y (fᴴ * M * f) = q (f *ᵥ y) M := by
  simp only [q, ← mulVec_mulVec, star_mulVec]
  rw [dotProduct_mulVec]

namespace PD

variable [DecidableEq n]

theorem q_pull (A : PD n) (g) : q x (A.pull g).m = q (g.val *ᵥ x) A.m := q_mul _ _

abbrev cstar : CStarAlgebra (Mat n) := { }

attribute [local instance] cstar

theorem sqrt_mono : Monotone (sqrt (n := n)) :=
  fun A B h => CFC.sqrt_le_sqrt A.m B.m h

theorem gm_mono_right (A : PD n) : Monotone (gm A) :=
  fun _ _ h => pull_mono _ (sqrt_mono (pull_mono _ h))

variable {A B C D : PD n}

theorem gm_mono (hac : A ≤ C) (hbd : B ≤ D) : A.gm B ≤ C.gm D := by
  apply le_trans (gm_mono_right _ hbd)
  rw [gm_comm A, gm_comm C]
  exact gm_mono_right _ hac

private theorem transform : q x B.m = q ((A.gm B).m *ᵥ x) A⁻¹.m := by
  rw [← q_mul, herm, gm_m]

theorem tight_right (hac : A ≤ C) (hbd : B ≤ D)
    (h : q x (A.gm B).m = q x (C.gm D).m) : q x B.m = q x D.m := by
  have hm : (A.gm B).m ≤ (A.gm D).m := gm_mono_right A hbd
  have hn : (A.gm D).m ≤ (C.gm D).m := gm_mono hac le_rfl
  have he : q x (A.gm D).m = q x (A.gm B).m :=
    le_antisymm (le_trans (q_mono hn) h.ge) (q_mono hm)
  have z := kern (x := x) (sub_nonneg.mpr hm) (by rw [q_sub, he, sub_self])
  rw [sub_mulVec, sub_eq_zero] at z
  rw [transform (A := A) (B := B), transform (A := A) (B := D), z]

theorem tight_left (hac : A ≤ C) (hbd : B ≤ D)
    (h : q x (A.gm B).m = q x (C.gm D).m) : q x A.m = q x C.m := by
  rw [gm_comm A, gm_comm C] at h
  exact tight_right hbd hac h

end PD
end OAI.NumberTheory.Langlands.Balance

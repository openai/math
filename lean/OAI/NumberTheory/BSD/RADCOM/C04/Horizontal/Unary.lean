module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.EC.USize

/-! # Horizontal unary register

We prescribe tagged shapes to pin down `W.unary` literally;
it won't depend on the elliptic curve.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

@[instance_reducible] def Mold.unary (w : ℝ) : Mold :=
  .plain 1 (usize w)

theorem Mold.fits_usize (w : ℝ) : Mold.Fits 1 (usize w) := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  use n
  filter_upwards with D
  rcases le_total w 0 with h|h
  · rw [usize_of_nonpos h]; exact Nat.zero_le _
  rw [pow_one]
  exact_mod_cast (usize_le h D).trans (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))

@[simp] theorem Mold.grade_unary (w : ℝ) : (Mold.unary w).grade = 1 := rfl

namespace Coh
variable (W : Coh) [W.Coords]

def unary (t w : ℝ) : W.C.Ob := (W.lit.obj (.unary w)).tag t

end Coh
end OAI.NumberTheory.BSD.RADCOM

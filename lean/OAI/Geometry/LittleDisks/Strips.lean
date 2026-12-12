import OAI.Geometry.LittleDisks
import OAI.Geometry.Skein.SeamGrammar.CollarProfiles

/-!
An affine embedding of a little interval defines an increasing strip parametrization.
-/

namespace OAI.Geometry.LittleDisks.LittleDisk

noncomputable section

open Skein.SeamGrammar

def strip (p : LittleDisk ℝ) : CollarProfile where
  fn := p.f
  smooth := by unfold Homothety.f; fun_prop
  speed := by
    intro x
    unfold Homothety.f
    simpa [smul_eq_mul, deriv_const_mul_field] using p.pos
  onto y := ⟨_, p.f_inv y⟩
  low := p.neg_one_le_lo
  high := p.hi_le_one

end

end OAI.Geometry.LittleDisks.LittleDisk

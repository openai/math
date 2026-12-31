module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice.Notice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Operations on notices

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open SmoothBranching

variable {x y : Notice} {B : Bridge} {a : ℝ}

lemma Good.add (hx : Good x) (hy : Good y) : Good (x + y) where
  smooth := hx.smooth.add hy.smooth
  shear := hx.shear.add hy.shear
  primitive := by
    refine ⟨fun n hn => ?_, fun p hp => ?_⟩
    · have h := (hx.primitive.1 n hn).add (hy.primitive.1 n hn)
      rw [add_zero] at h
      exact h
    · change x.f p + y.f p = (-2:ℝ) • pd 0 (x.σ + y.σ) p
      have dx := (hx.shear.angular p hp).cd.differentiableAt (by simp)
      have dy := (hy.shear.angular p hp).cd.differentiableAt (by simp)
      erw [hx.primitive.2 p hp, hy.primitive.2 p hp, pd_add dx dy, smul_add]
      rfl

lemma Late.add (hx : Late x B a) (hy : Late y B a) : Late (x+y) B a := by
  intro v hv n hn
  change x.σ _ + y.σ _ = _
  rw [hx v hv n hn,hy v hv n hn,add_zero]

lemma Good.smul (hx : Good x) (r : ℝ) : Good (r • x) where
  smooth := hx.smooth.smul _
  shear := hx.shear.smul _
  primitive := by
    refine ⟨fun n hn => ?_, fun p hp => ?_⟩
    · have h := (hx.primitive.1 n hn).const_smul r
      rw [smul_zero] at h
      exact h
    · change r • x.f p = (-2:ℝ) • pd 0 (r • x.σ) p
      erw [hx.primitive.2 p hp,pd_const_smul,smul_comm r]
      rfl

lemma Good.neg (hx : Good x) : Good (-x) := by
  simpa only [neg_smul,one_smul] using hx.smul (-1)

lemma Good.sub (hx : Good x) (hy : Good y) : Good (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice

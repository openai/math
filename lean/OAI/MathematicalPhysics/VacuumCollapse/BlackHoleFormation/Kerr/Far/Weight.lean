module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level

/-!
# Radial and temporal weights for the conormal energy hierarchy
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
noncomputable section

open SmoothBranching

open scoped ContDiff

/-- Density for squared curvature on slices. -/
def farWeight (l : Level) (z : V 4) : ℝ :=
  x z ^ (15/4 - l.expo) * (1 + (1/8) * (1 + z 0) * x z) ^ l.expo

/-- Density for squared connection on slices. -/
def transportWeight (l : Level) (z : V 4) : ℝ :=
  farWeight l z / x z ^ 2

/-- Additional density for the squared dangerous connection components. -/
def deepWeight (l : Level) (z : V 4) : ℝ :=
  (1 + z 0) ^ l.expo * x z ^ (1/8 : ℝ)

variable (l : Level) {z : V 4} {k : ℕ∞ω}

lemma farWeight_pos (hx : 0 < x z) (ht : 0 ≤ z 0) : 0 < farWeight l z := by
  unfold farWeight
  positivity

lemma transportWeight_pos (hx : 0 < x z) (ht : 0 ≤ z 0) : 0 < transportWeight l z :=
  div_pos (farWeight_pos l hx ht) (pow_pos hx _)

lemma deepWeight_pos (hx : 0 < x z) (ht : 0 ≤ z 0) : 0 < deepWeight l z := by
  unfold deepWeight
  positivity

lemma contDiffAt_farWeight (hx : 0 < x z) (hx' : x z < 2) (ht : 0 ≤ z 0) :
    ContDiffAt ℝ k (farWeight l) z :=
  let hxD := contDiffAt_x (k := k) hx'
  (hxD.rpow contDiffAt_const hx.ne').mul
    ((contDiffAt_const.add ((contDiffAt_const.mul
      (contDiffAt_const.add (contDiff_apply ℝ ℝ 0).contDiffAt)).mul hxD)).rpow
        contDiffAt_const (by dsimp; positivity))

lemma contDiffAt_transportWeight (hx : 0 < x z) (hx' : x z < 2) (ht : 0 ≤ z 0) :
    ContDiffAt ℝ k (transportWeight l) z :=
  (contDiffAt_farWeight l hx hx' ht).div ((contDiffAt_x hx').pow _) (pow_pos hx _).ne'

lemma contDiffAt_deepWeight (hx : 0 < x z) (hx' : x z < 2) (ht : 0 ≤ z 0) :
    ContDiffAt ℝ k (deepWeight l) z :=
  ((contDiffAt_const.add (contDiff_apply ℝ ℝ 0).contDiffAt).rpow contDiffAt_const
    (add_pos_of_pos_of_nonneg one_pos ht).ne').mul ((contDiffAt_x hx').rpow contDiffAt_const hx.ne')

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas

/-!
# Blending the EF convention at the two ends

In the insertion experiment (SB ADc2 and ADd), we want a *single*
coordinate chart in the exterior. On the outgoing cones we want the
retarded-time comparison of `Align.End`, but on the initial slice the
coordinates at fixed core radii should be asymptotic to isotropic ones
so that the cap can be inserted directly on a horizontal.
We want this in both time directions simultaneously, with spacelike slices.

Here is our choice of blend, in core units, using a switch in the ratio
of time to radius. Only the **mass** argument of the time shift will vary.
`efBlend` sends chart points to the EF coordinates of one end; the other end
is for negative times. `seedStatic` is the pullback Schwarzschild metric
(the limiting metric) and has exact reflection symmetry. See also `Align.Warp`
for the relation with the double-null static coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

structure Switch (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  deriv_mem : ∀ x, deriv f x ∈ Icc 0 10
  low : ∀ x, x ≤ 1/10 → f x = 0
  high : ∀ x, 4/10 ≤ x → f x = 1

def switchFn : ℝ → ℝ := Classical.epsilon Switch

def blendA (x : ℝ) : ℝ := 1 - switchFn x - switchFn (-x)

def blendB (x : ℝ) : ℝ := switchFn x - switchFn (-x)

/-- Areal radius in the limiting convention. -/
def blendRadius (p : V 4) : ℝ :=
  let r := rad (sp p)
  r + blendA (p 0 / r) * (1 + 1 / (4 * r))

/-- To EF coordinates: stationary clock is `p 0 + blendB (p 0 / R) * delay`
and the EF clock takes away the delay again. -/
def efBlend (μ : ℝ) (p : V 4) : V 4 :=
  let R := blendRadius p
  tx (p 0 + (blendB (p 0 / R) - 1) * massDelay μ R) (R • dir (sp p))

def seedStatic : V 4 → Mat 4 4 :=
  Coord.pullback (efBlend 1) schw

/-- Inverse for mass 1 and sufficiently large radius. -/
def blendInv (q : V 4) : V 4 :=
  Classical.epsilon fun p => 9000 < rad (sp p) ∧ efBlend 1 p = q

lemma blendA_neg (x : ℝ) : blendA (-x) = blendA x := by
  rw [blendA, neg_neg, blendA, sub_right_comm]

lemma blendB_neg (x : ℝ) : blendB (-x) = -blendB x := by
  rw [blendB, neg_neg, blendB, neg_sub]

lemma blendRadius_timeFlip (p : V 4) : blendRadius (Canvas.timeFlip p) = blendRadius p := by
  simp only [blendRadius, Canvas.sp_timeFlip, Canvas.timeFlip_coord, neg_div, blendA_neg]

lemma sp_efBlend (μ : ℝ) (p : V 4) :
    sp (efBlend μ p) = blendRadius p • dir (sp p) :=
  sp_tx ..

class BlendAPI : Prop where
  -- scalar ingredients
  switch : Switch switchFn
  smooth_blendA : ContDiff ℝ ∞ blendA
  smooth_blendB : ContDiff ℝ ∞ blendB
  blendA_mem (x : ℝ) : blendA x ∈ Icc 0 1
  blendB_mem (x : ℝ) : blendB x ∈ Icc (-1) 1
  blendA_low {x : ℝ} (hx : |x| ≤ 1/10) : blendA x = 1
  blendB_low {x : ℝ} (hx : |x| ≤ 1/10) : blendB x = 0
  blendA_high {x : ℝ} (hx : 4/10 ≤ |x|) : blendA x = 0
  blendB_high {x : ℝ} (hx : 4/10 ≤ x) : blendB x = 1

  -- coordinates
  blendRadius_mem {p : V 4} (hp : 1 ≤ rad (sp p)) :
    blendRadius p ∈ Icc (rad (sp p)) (rad (sp p) + 2)
  smooth_efBlend {w : ℝ × V 4} (hμ : w.1 ≤ 2) (hp : 9000 < rad (sp w.2)) :
    ContDiffAt ℝ ∞ (Function.uncurry efBlend) w
  efBlend_radius (μ : ℝ) {p : V 4} (hp : 1 ≤ rad (sp p)) :
    rad (sp (efBlend μ p)) = blendRadius p
  efBlend_past (μ : ℝ) {p : V 4} (hp : 1 ≤ rad (sp p))
    (ht : rad (sp p) * (4/10) ≤ p 0) : efBlend μ p = p
  efBlend_future (μ : ℝ) {p : V 4} (hp : 1 ≤ rad (sp p))
    (ht : p 0 ≤ -(rad (sp p) * (4/10))) :
    efBlend μ p = tx (p 0 - 2 * massDelay μ (rad (sp p))) (sp p)

  -- limiting case (mass 1)
  det_efBlend {p : V 4} (hp : 9000 < rad (sp p)) :
    (jacmat (efBlend 1) p).det ≠ 0
  blendInv_efBlend {p : V 4} (hp : 9000 < rad (sp p)) :
    blendInv (efBlend 1 p) = p
  smooth_blendInv {q : V 4} (hq : 10000 < rad (sp q)) :
    ContDiffAt ℝ ∞ blendInv q
  blendInv_large {q : V 4} (hq : 10000 < rad (sp q)) :
    9000 < rad (sp (blendInv q))
  efBlend_blendInv {q : V 4} (hq : 10000 < rad (sp q)) :
    efBlend 1 (blendInv q) = q

  smooth_seedStatic {p : V 4} (hp : 9000 < rad (sp p)) :
    ContDiffAt ℝ ∞ seedStatic p
  sliced_seedStatic {p : V 4} (hp : 9000 < rad (sp p)) :
    Sliced (seedStatic p)
  seedStatic_neg {p : V 4} (hp : 9000 < rad (sp p)) :
    seedStatic p 0 0 < 0
  rev_seedStatic {p : V 4} (hp : 9000 < rad (sp p)) :
    Canvas.rev seedStatic p = seedStatic p
  seedStatic_past {p : V 4} (hp : 9000 < rad (sp p)) (ht : rad (sp p) / 2 ≤ p 0) :
    seedStatic p = schw p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

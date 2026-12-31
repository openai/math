module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain

/-!
# Wedge geometry: predicates

`D.Sound` for the bare drum conditions near the angular patch;
`D.Sturdy c` adds cone geometry through all domains.
`D.GuardsAt δ m x` for metric outflow at faces (including moving ones),
expressed pointwise with a positive margin `δ`. In applications
Sturdy will hold for ordinary `c > 0` independent of the
small parameters, but for GuardsAt we allow `δ` to be correspondingly
small since the radial faces approach a characteristic face too.

See [V] H1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Cyl

variable (D : Drum)

/-- Dip localized to an annulus; =0 on [1/2,2]. -/
def notch (r : ℝ) : ℝ := 1 - step (4 * r) + step (r / 2)

/-- Safety slope bound for step-like profiles. -/
def steep : ℝ := 100 + 4 * ⨆ r : ℝ, |r * deriv step r|

/-- Allowed moving dips. -/
structure Dip (χ : ℝ → ℝ) : Prop where
  vals (r : ℝ) : χ r ∈ Icc 0 1
  far (r : ℝ) : 8 ≤ r → χ r = 1
  reg : ContDiff ℝ 1 χ
  slope (r : ℝ) : |r * deriv χ r| ≤ steep

/-- Conditions for a good angular patch. -/
structure Sound : Prop where
  center : D.o = focus
  κ_pos : 0 < D.b.κ
  weights (i : Fin 2) : αs D.b i ∈ Ioo 0 0.01
  upper : 1 < D.upper
  lower : D.lower < -1
  patch_pos : 0 < D.patch
  patch_small : D.patch < 0.01
  tail_pos : 0 < D.tail
  tail_small : D.tail < 0.01
  reg : COn 1 D.r (tube 1)
  bounded : D.full ⊆ tube 0.4
  vertical (x : X 4) : ‖D.rel x‖ ≤ D.patch → 0 < pd 1 D.r x
  edge (x : X 4) : x ∈ D.full → ‖D.rel x‖ ∈ Icc (D.patch/2) D.patch →
    D.v x < D.hi (D.θ x)
  squat (θ : X 2) : ‖θ‖ ≤ D.patch →
    -(D.patch/4) < D.lo θ ∧ D.hi θ < D.patch/4
  room (x : X 4) : x ∈ D.cove (20*D.tail) →
    ‖D.rel x‖ < D.patch/4 ∧ D.r x < 0

/-- Domain included in the cone assertions. -/
inductive DrumSet : Set (X 4) → Prop where
  | full : DrumSet D.full
  | wedge : DrumSet D.wedge
  | raise (d : ℝ) (hd : 0 ≤ d) : DrumSet (D.raise d)
  | cutAt (d : ℝ) (hd : d ∈ Ioc 0 (2*D.tail)) : DrumSet (D.cutAt d)
  | morph (χ : ℝ → ℝ) (hχ : Dip χ) (τc : ℝ) : DrumSet (D.morph χ τc)

/-- Uniform cone condition with time-independent axes, after applying `φ`.
In particular each image set satisfies HCones in the sense used for augmentation. -/
def InwardImage (φ : X 4 → X 4) (c : ℝ) : Prop :=
  ∀ x : X 3, ∃ v : X 3, ‖v‖ ≤ 1 ∧ ∀ t s, D.DrumSet s →
    InwardAt (φ '' s) (X.cons t x) (X.cons 0 v) c

/-- Good patch and uniform cones. -/
structure Sturdy (c : ℝ) : Prop extends D.Sound where
  pos : 0 < c
  inward : D.InwardImage id c

/-- Negative angular derivative of graph with instantaneous width
`w` and width variation `s` per unit log radius. -/
def tilt (w s : ℝ) (θ : X 2) : X 2 :=
  fun i => -pd i (fun y => barrier D.b w y + s * rho D.b y) θ

/-- Margin in the upper patch against all graphs; `m` is the aligned metric
at `x`. On the right is the minimum future normalized rate
of change of v minus graph height (graph width advected by anisotropic dilation). -/
def GraphGuard (δ : ℝ) (m : Mat 4) (x : X 4) : Prop :=
  ‖D.rel x‖ ≤ D.patch →
  ∀ w ∈ Icc D.lower D.upper, ∀ s, |s| ≤ steep * (D.upper-D.lower) →
  let g := D.v x - barrier D.b w (D.θ x)
  0 ≤ g →
    δ * (g + D.ρ x ^ (1 + barrierExp D.b)) ≤
      - Ray.ham m 0 (-X.cons 1 (D.tilt w s (D.θ x))) + D.b.κ * s * D.ρ x

/-- Pointwise metric margins. Checked on the relevant domain. -/
structure GuardsAt (δ : ℝ) (m : Mat 4) (x : X 4) : Prop where
  temporal : Temporal m
  radial : D.r x = 0 → ∀ v : X 4, v 0 = 1 → Future m dtCov v →
    δ ≤ fderiv ℝ D.r x v
  graphs : D.GraphGuard δ m x

/-- Metric margins on a domain. -/
def Guards (G : GField) (s : Set (X 4)) : Prop :=
  ∃ δ > 0, ∀ x ∈ s, D.GuardsAt δ (G x) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

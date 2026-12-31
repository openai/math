module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Rig

/-!
# Internal warranty for the ray geometry

This connects two uses of uniformity:

* Near a fixed cleared station, including the choice of narrow apertures
  and clearance and cost controls through any required finite order;
* In the laser experiment, reading estimates of every standard order
  in the right budgets, with no reference Station needed then.

We hide some details internal to Way. The warranty is a predicate on
ordinary Way data. Both the producer and consumer use external estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Stab.Port Stab.Laser Stab.Laser.Ray Stab.Laser.Polar.Reef EAlg Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Interface to a fixed layout -/

/-- At a fixed ordinary layout, these hypotheses will enable apertures to
be chosen by compactness. Parameters:
* `j` will be the order in the warranty;
* `n` is for active IDs;
* `m` derivatives of the metric;
* `k` sets the gentle rate.

Clear nodes should be within radius 0.10 and also within the tighter
target `d` for tiles. -/
structure Depot (j n m k p : ℕ) (g : Cyl.Fabric) (f : UnitID → Node) (d : ℝ) : Prop where
  order : j + 1000 ≤ m
  ticks : 2 ≤ p
  course : Course k p g
  cd : Cyl.IsCd m g
  clear : Flight.Clear n g f
  repeat_nodes : Flight.Repeat n p f
  center (i) : i.Active n → rad (sp (f i).event) < 0.10 ∧ rad (sp (f i).event) < d

/-- Any repeating subfamily, with metric and nodes perturbing. `b` is a
lower bound on all the widths in use, and should be in (0,1]. -/
structure DepotVisit (n m p : ℕ) (g : Cyl.Fabric) (f : UnitID → Node)
    (b : Hy ℝ) (W : Hy Way) : Prop where
  ticks : Ev (W.ticks = p)
  echo : Ev W.Clockwork
  drift : Flight.Drift m p W.g g
  active : Ev (∀ i : UnitID, W.has i → i.Active n)
  nodes (i : UnitID) : i.Home p → Ev (W.has i) → Near (𝓝 (f i)) (W.node i)
  widths (i : UnitID) : i.Home p → Ev (W.has i) → Near (𝓝 0) (W.w i)
  min_width : Ev (∀ i, W.has i → b ≤ W.w i)
  window : Ev (b ∈ Ioc 0 1)

/-! ## Warranty -/

namespace Contract

/-- Type of the internal rider. -/
abbrev Rider := ℝ → ℝ → ℕ → Way → Prop

/-- A warranty gives safety and (in smooth data) good geometry; in addition
it ensures external Rig estimates as specified below. -/
structure Form (r : Rider) (d C ξ : ℝ) (j : ℕ) (W : Way) : Prop where
  safe : W.Safe
  centered : W.Centered d
  good : Cyl.IsCd ∞ W.g → W.Good
  rider : r C ξ j W

local notation "tier" => Budget.level 1

/-- Specification. `issue` is near a fixed station. In `readRig`, warranty
orders are unlimited, costs are level-1-bounded, the warranty rate ξ is
infinitesimal, and the heights are simultaneously
sub-power and affordable (ξ times height little-oh of log K). -/
structure Spec (r : Rider) : Prop where
  mono {d C C' ξ j W} :
    Form r d C ξ j W → C ≤ C' → Form r d C' ξ j W
  issue {j n m k p g f d} {b : Hy ℝ} {W : Hy Way} :
    Depot j n m k p g f d → DepotVisit n m p g f b W →
    ∃ B : ℕ, 1 ≤ B ∧ Ev (Form r d (((1 + b⁻¹) * B) ^ B) (Flight.cap k) j W)
  readRig {d C ξ K : Hy ℝ} {j : Hy ℕ} {W : Hy Way} {H : Hy (UnitID → ℝ)}
    (hw : Ev (Form r d C ξ j W)) (hsmooth : Ev (Cyl.IsCd ∞ W.g))
    (hc : C ≲[tier] 1) (hξ : ξ ≺ 1) (hj : Huge 0 ↑j) (hk : Huge 1 K)
    (hp : ∀ i : Hy UnitID, Ev (W.has i) →
      H i ≲[Budget.subpow 0 K] 1 ∧ ξ * H i ≺ Real.log K) :
    Rig W K H

/-- Hide the details by specifying the rider by choice. -/
def rider : Rider := Classical.epsilon Spec

end Contract

/-- Internal warranty. See `WarrantyAPI` (including inherited methods). -/
abbrev Warranty := Contract.Form Contract.rider

class WarrantyAPI : Prop extends Contract.Spec Contract.rider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

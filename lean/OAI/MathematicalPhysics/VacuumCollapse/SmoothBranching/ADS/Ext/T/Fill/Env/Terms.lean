module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Flask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Writer

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry

/-!
# Preparing the environment: interfaces for the quiet metrics

See ADS `tglide` (especially finalization, sleeves, wages) and `par`.

There is freedom as to how to extend a vacuum metric away from its
quiet band. Here is how we'll feed the finalization step of the glider
construction.

* Main lane: use the central metric.
* Disk lane: take a quiet metric from a reservoir and change frame,
  blending with a prepared soft bed. This is the station sealed after
  the main run (central station for the central private glider).
* We need more than finalization itself: notably, width guarantees
  that still work in late years, even though our choice on disk may
  depend on how we scheduled the run. Hence we track an explicit
  **recipe** with the environment metric `ann.gCart`.

This file also specifies two contributions to the compact iteration
framework: raw and extra environment tests.

For the stock coming in (reservoirs, beds, forecasts) see `Flask`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Ultra ZoomCalc Stage Silo Glide
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## The recipe -/

/-- Fully using the quiet metric through 0.003,
using only the bed from 0.006 out. -/
def mask (t : ℝ) := Real.smoothTransition (2 - (250 * t)^2)

variable [Request] [Design] [Forecast] [Block] [Table] [Flask]

def blend [UIdx] (i : DiskID) (g : Cloth ℝ) : Cloth ℝ := fun x =>
  bed (.disk i) x + mask (gate i x) •
    ((Table.screw i).pullToro g x - bed (.disk i) x)

def tap [Rain.River] (i : DiskID) : Hy (Cloth ℝ) :=
  if i = 1 then Table.q else Rain.River.g

variable [Ell.Respond] [Ell.Threshold]

def Recipe [UIdx] (l : Lane) (f : Cloth ℝ) : Prop :=
  match l with
  | .main => f = Table.q
  | .disk i => ∃ g, Reservoir i g ∧ f = blend i g

/-! ## Serving finalization -/

variable [Vista] [Ridge] [Loop] [Fleet]

/-- Enhanced input for finalization.

* Through the box (not just the inner part) we get high price.
* A much better comparison with the forecast in the sleeve,
  to help with the very first junction.
* Genuine vacuum there (even before taking any limits on the
  private disk). -/
structure Meal (l : Lane) (f : Hy (Cloth ℝ)) : Prop where
  recipe : Ev (Recipe l f)
  fit {x} : x ∈ (Belt.base l).area → NearCost l (shadowMetric f) x
  match_mood (x) : |tick l x| ≤ 1/4 →
    Price (firstF l * (firstMenu.v 231.94 : ℝ)) (shadowMetric f x - mood l x)
  quiet {x} {xr : Hy (V 4)} : Reads x xr → |tick l x| ≤ 2 →
    Ev (Vac (-3 * m ^ 2) f xr)

variable [Cap]

class MainServed [FinalMain] : Prop where
  meal : Meal .main FinalMain.metric

class DiskServed [FinalDisk] [Rain.River] : Prop where
  meal (i) : Meal (.disk i) (FinalDisk.metric i)
  by_tap (i) : Ev (FinalDisk.metric i = blend i (tap i) ∧ Reservoir i (tap i))

/-- An annulus after finalization, in the block zoom. This is the setting
for getting the raw estimates which will still hold up in late steps. -/
structure Fed (l : Lane) (r : Hy (Ann ℝ)) : Prop where
  meal : Meal l r.gCart
  echo : Echoed (.base l) (Ann.shadow r) r (annWidth l)
  related : ∃ z, Related l (Ann.shadow r) z

/-! ## Environment tests -/

def atTable : ExtraTest := fun l e => Meal l e.ann.gCart

stage_extra atTable

def driftFee (l : Lane) : ℕ := if l = .main then s 660 else s 561

def Box (x : V 4) : Prop :=
  Ax.srad x ≤ 6 ∧ |x 0| ≤ 9

def Directions {n : ℕ} (hs : Fin n → V 4) : Prop :=
  ∀ j i, |hs j i| ≤ 2

structure Six (l : Lane) (r : Ann ℝ) (v : Cloth ℝ) (d : ℝ) : Prop where
  drift : ∀ n ≤ 6, ∀ x, Box x → ∀ hs, Directions hs →
    ∀ i k, |iteratedFDeriv ℝ n (repair r v - v) x hs i k| ≤ d ^ driftFee l
  level (n) : n ≤ 6 → ∀ x, Box x → r.Quiet (r.pitch x) →
    ∀ hs, Directions hs → |iteratedFDeriv ℝ n r.level x hs| ≤ (d ^ s 632)⁻¹

section

variable [Aperture]

/-- Weathering even late steps. A recipe, plus some low-order
requirements to be taken literally at all real steps. -/
structure Packed [u : UIdx] (l : Lane) (r : Ann ℝ) : Prop where
  recipe : Recipe l r.gCart
  calm (x) : |Ax.srad x - 3| ≤ 0.38 → r.Quiet (r.pitch x) →
    Vac (-3 * m ^ 2) r.gCart x
  six : Six l r (Vista.venue l) d
  nudge : l = .main → ∀ x, -0.11 ≤ Vista.off x →
    |Ax.srad x - 3| ≤ 0.01 ∧
    |(arena l u r).R x - 0.005| ≤ 0.00001 ∧
    2 * d ^ s 640 ≤ r.level x

variable [Belt.Geometry]

def fresh : EnvTest := fun p =>
  letI := p.world
  d ^ εVal ≤ Belt.Geometry.small.choose ∧ Packed p.lane p.env.ann

stage_ok fresh

end

/-- Data for both early and late settings. Use the identity worlds and
price weight 1 initially, or the scenario worlds with weight 0 at late
years. -/
structure Climate [Zoom] (u : Hy UIdx) (g : Magnitude) (w : ℝ) : Prop
    extends Clear u w where
  pow (t : ℝ) : Reads (g.pow t) ((@Block.scale _ _ _ u) ^ t)
  valid : g.Valid w

/-! ## Serving the writers -/

omit [Cap] in
private theorem Meal.change {l} {f f' : Hy (Cloth ℝ)} (h : Meal l f)
    (e : ∀ [UIdx], (f' : Cloth ℝ) = f) : Meal l f' :=
  (show @f' = @f by funext u; exact e) ▸ h

theorem early_fed [FinalMain] [MainServed] [Early] [Early.Echo] [Early.Inner] :
    Fed .main Early.ann :=
  ⟨MainServed.meal.change Early.Inner.metric, Early.Echo.dawn, _, Early.Inner.related⟩

private theorem Meal.fed {l} {f : Hy (Cloth ℝ)} (h : Meal l f)
    {r : Hy (Ann ℝ)} {z : Hy (ℤ → Spot ℝ)} (k : Writer.Given l f r z) : Fed l r :=
  ⟨h.change k.metric, k.echo, _, k.related⟩

private theorem Fed.copy {l} {r : Hy (Ann ℝ)} (h : Fed l r) {r' : Hy (Ann ℝ)}
    (e : ∀ [UIdx], (r' : Ann ℝ) = r) : Fed l r' :=
  (show @r' = @r by funext u; exact e) ▸ h

variable [Play]

section
variable [FinalMain] [MainServed] [Early] [Writer.Main] [MainEnv] [Writer.Main.ann.Packed]

/-- Applied to the actual main glider. -/
theorem main_fed : Fed .main MainEnv.env.ann :=
  (MainServed.meal.fed Writer.Main.good).copy Writer.main_ann

theorem main_extra [Script] : atTable.Main :=
  ⟨fun _ _ => main_fed.meal⟩

end

variable [Rain.River] [FinalDisk] [DiskServed] [Writer.Disk] [DiskEnv] [Writer.Disk.ann.Packed]

/-- Applied to the actual private gliders. -/
theorem disk_fed (i) : Fed (.disk i) (DiskEnv.env i).ann :=
  ((DiskServed.meal i).fed (Writer.Disk.good i)).copy (Writer.disk_ann i)

theorem disk_tap (i) :
    Ev ((DiskEnv.env i).ann.gCart = blend i (tap i) ∧ Reservoir i (tap i)) := by
  filter_upwards [DiskServed.by_tap i] with u hu
  rwa [Writer.disk_ann, (Writer.Disk.good i).metric]

theorem disk_extra [Script] : atTable.Disk :=
  ⟨fun i _ _ => (disk_fed i).meal⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Fill.Env.main_extra SmoothBranching.ADS.Ext.T.Fill.Env.disk_extra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env

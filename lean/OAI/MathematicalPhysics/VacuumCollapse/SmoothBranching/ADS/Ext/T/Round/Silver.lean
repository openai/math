module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Axle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVacWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAurora

/-!
# The naked metric

ADS `ttorus`, `tglide`. With the glider junctions still unset (the
additional stationary tensions and gauge source are zero), we have
a stationary metric with a sharp logarithmic asymptote from the
effective sources at the rings. This is the input to the gliders.

* `naked`: stationary metric with the full ring feedback;
  recall that there are also nonstationary/raw fields in the rings.
* `Silver`: improved global bound, logarithmic term on the continuation
  yard.
* `Concord`: identifies the `Glide.Gold` metric family with this one.
* `Lock`: identifies the disk inputs with the same metric, pulled
  back individually through the four computational frames.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ell Glide
open scoped Matrix

variable [Request] [Design] [Block]

/-- Cartesian to polar metric. -/
def polar (g : KFieldM) (x : KV 4) : KMat 4 4 :=
  let J := Cal.Jac AxK.polar x
  Jᵀ * g (AxK.polar x) * J

variable [Ridge] [Radii.Spec] [RawFamily] [KRespond]

def family (θ : KV 2) := RawFamily.solve θ 0 0
def naked (θ : KV 2) := (family θ).soft 0 0
def axle (θ : KV 2) (j : Center) := cog j ((family θ).detune j)

/-- Compact Cartesian distance from a ring center (meridian). -/
def miss (X : KV 4) (j : Center) : K :=
  |AxK.srad X - Atlas.mer (loc j) 0| + |X 3|

class Silver : Prop where
  valid {θ} : θ ∈ knobs → RawVac.Valid (s 472) θ 0 0
  close {θ} : θ ∈ knobs → ∀ X ∈ kBelt,
    Price (2 * hVal) (naked θ X - KerrK.bl Atlas.spin X)
  hol {θ} : θ ∈ knobs → ∀ X ∈ kBelt, Hol (naked θ) (disc (hVal + s 310) X)
  clear {θ} : θ ∈ knobs → ∀ X ∈ kBelt, Hol (naked θ) (disc (rVal + s 285) X)
  far {θ} : θ ∈ knobs → {p : ℝ} → 0 ≤ p → p < rVal →
    ∀ X ∈ kBelt, (∀ j, Low p (miss X j)) → Hol (naked θ) (disc p X)
  log {θ} : θ ∈ knobs → G.Aurora.Log (polar (naked θ))
  logNearby {θ} : θ ∈ knobs → ∀ g : KFieldM,
    (∀ X ∈ kBelt, Price (s 410) (g X - naked θ X)) →
    (∀ x ∈ G.Aurora.yard, Hol g (disc (s 405) (AxK.polar x))) →
    G.Aurora.Log (polar g)

variable [Loop] [Gold]

class Concord : Prop where
  gold : Gold.g = naked

variable [Forecast] [Tuned] [DiskBase]

class Lock : Prop where
  disk (i) : DiskBase.g i = (axle Tuned.θ i).pull (naked Tuned.θ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

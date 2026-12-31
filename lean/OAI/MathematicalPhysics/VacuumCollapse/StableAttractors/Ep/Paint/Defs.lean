module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations

/-!
# Recipe for template and premetric (EFill.2)

Internal implementation for `Third.Fill.Raw`.

First make a two-length taper of the station. Then add a localized
correction (extended from the wedge) so that close in, on the wedge,
it matches the *regular* clipping. Finally paste in the actual clip.

* `Paint.Site`: analysis of the taper `silk`.
* `Paint.Edge`: correction, coordinate changes, exact paste.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Wedge Cyl

def shaft : Set (X 4) := {x | X.tail x = focus}

abbrev ζ [Epoch] : Scale := rimDeltaJump.scale

variable [Epoch]

/-- Station in Eulerian coords; same components in aligned coords;
aligned remainder. -/
abbrev home : ℋ ER.TenF := station.g .inner
abbrev full : ℋ ER.TenF := station.orbit.G
abbrev core : ℋ ER.TenF := station.orbit.tail
abbrev φ : ℋ (X 4 → X 4) := station.orbit.phi
abbrev ψ : ℋ (X 4 → X 4) := station.orbit.psi

open BlurWindow

@[price_unfold] def haze : ℝ := 8 / root

/-- Coarse smoothing. -/
def coarse : ℋ ER.TenF :=
  ζ.blur omni (ζ.val ^ (-haze)) full

/-- Core smoothing at a K-power. Also uses ζ-smoke. -/
def fine : ℋ ER.TenF :=
  ζ.blur omni (K.val ^ (-a)) core

/-- Tapered field. -/
def silk : ℋ ER.TenF := fun x =>
  coarse x + fog shaft (ζ.val ^ (-haze)) x • (fine x - coarse x)

/-- Scale for exact patching: much larger than the cavity radius but
much smaller than the taper scale. -/
def nap : ℋ ℝ := ζ.val ^ (-0.2*α)

def mismatch : ℋ ER.TenF :=
  fun y => fog shaft nap y • (gClipReg ∘ chart - silk) y

def gate : ℋ (Harbor 4) := Harbor.bestPast (drum 95).wedge

def correction : ℋ ER.TenF := gate.extend mismatch

/-- Template in aligned variables (same components, *not* tensor pullback). -/
def pinned : ℋ ER.TenF := silk + correction

/-- Eulerian template (`pretop`). -/
def template : ℋ ER.TenF := pinned ∘ chartInv

open Classical in
/-- Premetric (`preg`). On `work 80` the paste here is really a match:
see `Cache.split`. -/
def pre : ℋ ER.TenF := fun x => if x ∈ wedge 84 then gClip x else template x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint

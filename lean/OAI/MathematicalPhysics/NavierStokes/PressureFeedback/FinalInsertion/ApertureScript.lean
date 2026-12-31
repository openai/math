module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard

/-!
# Islands for K aperture planning

Station lanes, inside the A lanes of the kinematic preparation.
Divide axially (the vertical label variable), then intersect each island
with the working yard as needed. Use thickened arcs as in `WindingPlacement`.
Stationary bookkeeping only; no aperture slots scheduled here.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set Cadence
open Material
open BufferedCylinder (Day)
open scoped FastCol

/-- Station: pressure, Q beacon, Q ordinary. -/
inductive Station
  | port (i : Fin 5)
  | beacon (i : Fin 3)
  | ordinary (i : Fin 3)
  deriving Fintype, DecidableEq

def Station.slot : Station → WindingPlacement.Slot
  | .port i => Fin.castLE (by decide) i
  | .beacon i | .ordinary i => Fin.castLE (by decide) i

variable [Scale]

/-- Fixed horizontal carrier row for a kinematic A lane.
Its positive quarter-turn has slope `j.val`. -/
def row (j : WindingPlacement.Slot) : AsymptoticVector2 :=
  let n : ℝ := j.val
  fixed ((Real.sqrt (1 + n ^ 2))⁻¹) • ![fixed n, -1]

namespace Station
variable (s : Station)

/-- Unit horizontal carrier. -/
abbrev e := row s.slot

def shift : 𝓡 :=
  match s with
  | .port _ => 0.1
  | .beacon _ => 0
  | .ordinary _ => -0.1

/-- Station arc center (in the phase coordinate period-one circle). -/
def center : 𝓡 :=
  WindingPlacement.center (some s.slot) + s.shift / 63

/-- Membership of `x` on the arc, by phase; `r` in units 1/63. -/
abbrev arc := WindingPlacement.roundArc s.center

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

def patch (r : 𝓡) : Set AsymptoticVector3 :=
  {x | WindingPlacement.phase (x 2) ∈ s.arc r}

abbrev island := s.patch 0.03

/-- Island workspace. -/
def U [Farm] : Set AsymptoticVector3 := yard 7.6 ∩ s.island

end Station

/-- API. -/
class StationLaw [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Farm] [p : Params] : Prop where
  unit (j) : row j ⬝ᵥ row j = 1
  norm (j) : ‖row j‖ = 1
  rotation (j v) : row j ⬝ᵥ v = O2.rotate2 (fixed (WindingPlacement.beta j)) v 0

  arc_mono (s : Station) : Monotone s.arc
  arc_unique {s t : Station} {x} : x ∈ s.arc 0.04 → x ∈ t.arc 0.04 → s = t
  arc_zone (s : Station) : s.arc 0.04 ⊆ WindingPlacement.fan (some s.slot) 0.15

  mono (s : Station) : Monotone s.patch
  stable (s : Station) (r) {x y : AsymptoticVector3} :
    ‖y 2 - x 2‖ < Real.exp (-p.B 800) → x ∈ s.patch r → y ∈ s.patch r
  unique {s t : Station} {x} : x ∈ s.island → x ∈ t.island → s = t
  sector (s : Station) : s.island ⊆ WindingPlacement.lane (some s.slot)
  inner (s : Station) : s.island ⊆ WindingPlacement.eraCore

  openU (s : Station) : OpenRep s.U
  stableU (s : Station) {x y : AsymptoticVector3} :
    ‖y - x‖ ≤ Real.exp (-p.B 281) → ‖y 2 - x 2‖ < Real.exp (-p.B 800) →
    x ∈ s.U → y ∈ s.U
  nonemptyU (s : Station) : s.U.Nonempty

  exists_pad (s : Station) :
    ∃ f : 𝓡 → 𝓡, Regular f ∧ (∀ z, JetBound {v | ‖v‖ ≤ Real.exp (-p.B 800)} f z 1) ∧
      (∀ z, f z ∈ Icc 0 1) ∧ (∀ x ∈ s.patch 0.02, f (x 2) = 1) ∧
        ∀ x : AsymptoticVector3, f (x 2) ≠ 0 → x ∈ s.island

/-- A fixed collar per island on label space. -/
class Collars where
  /-- A mean-square-one bump in the phase variable. -/
  chirp : Station → 𝓡 → 𝓡
  mark : Station → AsymptoticVector3 → 𝓡

abbrev Station.chirp [Collars] (s : Station) := Collars.chirp s
abbrev Station.collar [Collars] (s : Station) := Collars.mark s

class CollarLaw [LaunchLabels.Address] [BufferedCylinder.Day]
    [Act] [Farm] [p : Params] [Collars] : Prop where
  chirp_regular (s : Station) : Regular s.chirp
  chirp_period (s : Station) : Function.Periodic s.chirp 1
  chirp_integral (s : Station) : intervalIntegral 0 1 (fun z => s.chirp z ^ 2) = 1
  chirp_jet (s : Station) (z) : JetBound (Metric.closedBall 0 1) s.chirp z 1
  chirp_arc (s : Station) {z} : s.chirp z ≠ 0 → z ∈ s.arc 0.001
  reg (s : Station) : Regular s.collar
  values (s : Station) (x) : s.collar x ∈ Icc 0 1
  inside (s : Station) {x} : x ∈ yard 7.1 ∩ s.patch 0.01 → s.collar x = 1
  support (s : Station) {x} : s.collar x ≠ 0 → x ∈ yard 7.2 ∩ s.patch 0.02
  jet (s : Station) (x) :
    JetBound {d | ‖d‖ ≤ Real.exp (-p.B 300) ∧ ‖d 2‖ ≤ Real.exp (-p.B 800)} s.collar x 1

/-! ## From K islands to lanes -/

namespace Station
variable [p : Params]
wvariable StationLaw
variable {s : Station} {x v : AsymptoticVector3}

theorem red : s.U ⊆ yard 8 ∩ WindingPlacement.lanes false :=
  fun _ hx => ⟨yard_mono (by norm_num) hx.1, mem_iUnion.mpr ⟨_, StationLaw.sector s hx.2⟩⟩

theorem step (hx : x ∈ s.U)
    (h : ‖v‖ ≤ Real.exp (-p.B 281)) (hz : ‖v 2‖ < Real.exp (-p.B 800)) :
    x + v ∈ s.U :=
  StationLaw.stableU _ (by rwa [add_sub_cancel_left])
    (by rwa [Pi.add_apply, add_sub_cancel_left]) hx

theorem port_unique {i j} (hi : x ∈ (port i).U) (hj : x ∈ (port j).U) : i = j :=
  port.inj (StationLaw.unique hi.2 hj.2)

wvariable CollarLaw

theorem of_collar (h : s.collar x ≠ 0) : x ∈ s.U :=
  have m := CollarLaw.support _ h
  ⟨yard_mono (by norm_num) m.1, StationLaw.mono _ (by norm_num) m.2⟩

theorem on_patch (hx : x ∈ yard 7.1) (hz : x ∈ s.patch 0.001) : s.collar x = 1 :=
  CollarLaw.inside _ ⟨hx, StationLaw.mono _ (by norm_num) hz⟩

end Station

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes

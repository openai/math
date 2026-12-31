module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FiveLaunchesForRightInversion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Screen
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Cadence Analysis.AsymptoticField Set
open PressureFeedback Material
open BufferedCylinder (Day Hall Signal Appointment)
open scoped FastCol

variable [Scale]

section
open MovingDomain

/-!
## Expansion dates for lane domains

In K we want an early domain of active winding lanes,
and later the whole workspace.

* Use a product era for certifying velocity and forcing fields
  on winding prefixes.
* Then expand the domain, with a valuative threshold, and after a gap
  permit wider vorticity and forcing as well.

Specify the two color tests on the era used by K solver.
-/

variable [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [Farm] [LaunchLabels.Address]

namespace Era

abbrev ε := cpowN (-p.S 208)

abbrev first := (0.30 : 𝓡) + 512 * ε
abbrev last := (0.30 : 𝓡) + 768 * ε

/-- Workspace open to non-winding labels. -/
def full : Set 𝓡 := {t | Fringe ‖ε‖ first t}

/-- Support open to non-winding labels. -/
def extra : Set 𝓡 := {t | Fringe ‖ε‖ last t}

/-- Moon, temporal. -/
def rise : 𝓡 := 0.30 + 1 * ε
def low := Real.exp (-p.S 205)

/-- Sun, vertical. -/
def wide := LaunchDepth.Track.suffixBand t2 (nodeV + 1)
def small := R₂ nodeV ^ (3.3 : ℝ)
def wind := R₂ nodeV ^ 2

open Classical in
/-- Vertical rate; we charge more outside the wide region
(`small` refers to a small width, thus a high rate). -/
def cap (t : 𝓡) := if t ∈ wide then wind else small

def yardD := yard 8 ∩ WindingPlacement.active

def sun (c : Color) : Sky AsymptoticVector3 := ⟨c, asymptoticUnitVec 2, yardD⟩

def moon (c : Color) : Sky AsymptoticVector3 := ⟨c, 0, yardD⟩

structure Sun (c : Color) : Prop where
  start : c.launch = t2.start nodeV
  stop : c.gate = t2.gate (nodeV + 1)
  width : c.width = wind⁻¹

structure Moon (c : Color) : Prop where
  start : c.launch = t2.start nodeV
  stop : c.gate = rise
  width : c.width = 1
  dwell : c.Dwell low

def stars (solar : Color) (lunar : Option Color) : Set (Sky AsymptoticVector3) :=
  insert (sun solar) {s | ∃ c ∈ lunar, s = moon c}

end Era

namespace Launch

abbrev onset (L : Launch) := L.track.start L.node

/-- Full station workspace for velocity. -/
def domain (L : Launch) : Set (𝓡 × AsymptoticVector3) :=
  if L = .K then
    {p | p.1 ∈ L.clock.dom ∧ p.2 ∈ yard 8 ∧ (p.1 ∈ Era.full ∨ p.2 ∈ WindingPlacement.active)}
  else L.clock.dom ×ˢ yard 8

/-- Support marker in the workspace. -/
def work (L : Launch) : Set (𝓡 × AsymptoticVector3) :=
  if L = .K then
    {p | p.1 ∈ L.clock.dom ∧ p.2 ∈ yard L.edge ∧ (p.1 ∈ Era.extra ∨ p.2 ∈ WindingPlacement.eraCore)}
  else L.clock.dom ×ˢ yard L.edge

end Launch
end

namespace Era
open Real (exp)
variable [p : Params]

lemma before_rise : 0.30 ≤ rise :=
  le_add_of_nonneg_right (mul_nonneg zero_le_one (cpowN_pos _).le)

lemma vertical [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK] [Separated p] :
    exp (p.B 811) ≤ wind ∧ wind ≤ small ∧ small ≤ exp (p.B 812) := by
  unfold wind small
  have lo : 1 ≤ R₂ nodeV := le_trans (by tfast) GridOK.v.lo
  refine ⟨?_, ?_, ?_⟩
  · exact GridOK.v.lo.trans (le_self_pow₀ lo (by decide))
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le lo (by norm_num)
  · exact (Real.rpow_le_rpow (zero_le_one.trans lo) GridOK.v.hi
      (by norm_num : (0 : ℝ) ≤ 3.3)).trans (by tfast)

end Era

/-! ## Cargo and desks -/

section
open MovingDomain StressInverse

structure Cargo where
  Y : Vec
  psi : AsymptoticVector3 → AsymptoticVector3 := id
  stars : Set (Sky AsymptoticVector3) := ∅
  circleV : Vec := 0
  circleS : Stress := 0
  disk : Set AsymptoticVector3 := ∅

namespace Launch

variable [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

def tier : Launch → Tier
  | .K => .K
  | .Strip => .P
  | _ => .E

def z : Launch → 𝓡 → ℝ
  | .K => Era.cap
  | .Strip => fun _ => Real.exp (p.B 455)
  | _ => fun _ => Real.exp (p.B 423)

def depth : Launch → 𝓡 → ℝ
  | .K | .Strip => fun _ => 1
  | _ => d₁ nodeN

variable [BufferedCylinder.Signal]

def shades : Launch → SupplementaryPaths.Light
  | .K => SupplementaryPaths.light₂
  | _ => SupplementaryPaths.light₁

variable [BufferedCylinder.Appointment] [Farm] [LaunchLabels.Address]

def desk (L : Launch) (c : Cargo) : ProbeBudget where
  tier := L.tier
  dial := L.dial
  launch := L.onset
  act := L.activate
  U := L.clock.dom
  D := L.domain
  K := L.work
  body := yard L.body
  disk := c.disk
  Y := c.Y
  fade := L.shades L.node
  circleV := c.circleV
  circleS := c.circleS
  depth := L.depth
  z := L.z
  stars := c.stars
  psi := c.psi

end Launch

def cargoP (Y : Vec) : Cargo := { Y := Y }

def cargoK [Params] [BufferedCylinder.Day] [Act]
    [Farm] [LaunchLabels.Address]
    (Y : Vec) (psi : AsymptoticVector3 → AsymptoticVector3)
      (sun : Color) (moon : Option Color) : Cargo where
  Y := Y
  psi := psi
  stars := Era.stars sun moon

end

/-! ## E stations and potential support -/

open ReferenceMotion HarmonicTransfer JoinedLayer

variable [p : Params]

section
variable [BufferedCylinder.Day] [Page] [Farm] [Plate]

/-- Working disk allowance for launch potential increments. -/
def shelf : Set AsymptoticVector3 := thicken (Real.exp (-p.B 299)) Plate.k

/-- Reference fields used for all three E launches. -/
def cargoE : Cargo where
  Y := Plate.y nodeN
  circleV := (Plate.play nodeN).credit
  circleS := (Plate.play nodeN).circle
  disk := shelf

end

open Analysis.AsymptoticField.MovingDomain (Inset)
variable [Plate]

namespace Shelf

lemma k : Plate.k ⊆ shelf := subset_thicken (Real.exp_pos _)

lemma stable [FarApart] {x y} (h : x ∈ shelf)
    (g : ‖y - x‖ ≤ Real.exp (-p.B 300)) : y ∈ shelf :=
  mem_thicken_of_close h (g.trans_lt (by tfast))

lemma clopen : IsClopen shelf :=
  clopen_of_stable (Real.exp_pos _) (fun _ _ => mem_thicken_of_close)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Page] [Farm] [LaunchLabels.Address] [Plate.OnScreen]

lemma band : work ⊆ shelf := Plate.OnScreen.front.contains.trans k

lemma yard8 : yard 8 ⊆ shelf := yard8_band.trans band

open LaunchLabels Address

variable [FarApart] [AddressOK]

lemma inset : MovingDomain.Inset disk shelf := by
  obtain ⟨L, hL, hs, near⟩ := KSet.expand Plate.OnScreen.front.compact (S := disk)
    (show Real.exp (-p.B 299) < Real.exp (-p.B 270) by tfast)
    (fun x hx v hv => AddressOK.margin (Plate.OnScreen.front.sub hx)
      (by simpa using hv.le))
  refine ⟨L, hL, ?_, hs⟩
  rintro y ⟨x, hx, h⟩
  exact near x hx y h.le

lemma sub : shelf ⊆ disk := inset.sub

end Shelf
end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes

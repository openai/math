module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Quote
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.PermissibleAngularDependencies
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Turn
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Playbill

open Analysis.AsymptoticField Set MovingDomain PressureFeedback PolarPhase NonlinearStack
open SupplementaryPaths Cadence
open Material (Farm)
open BufferedCylinder (Day Hall Signal)
open PressureFeedback.ReferenceMotion (Plate)
open PressureFeedback.LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

abbrev Poster := Banner K 16
abbrev Ang := K → 𝓡
abbrev Pt := SymbolAlgebra.Pt K

/-- Data of a solved show. -/
structure Show where
  c : LayerMatching.Cast K 16
  x : Repinning.Pack
  Y : ℕ → Pt → AsymptoticVector3

/-- Data pointers for assembly: Ghost (after the first solve),
then Final-EP (after the second and third solves). -/
class GhostID where
  g : Show

class FinalID where
  f : Show

namespace Show

/-- Reading the motion with phase offset ξ. -/
def y (s : Show) (ξ : Ang) (i : ℕ) : SupplementaryPaths.Motion :=
  fun p => s.Y i (p.1, p.2, EP.plan.theta p.2 + ξ)

end Show

abbrev Chair := PortEnvironment.Launch
abbrev ghost : Chair := .Ghost
abbrev duo : Chair := .Duo
abbrev roundE : Node 16 := EP.pNode 0
abbrev full : Node 16 := Fin.last _

/-- Raw (un-normalized) frame pair in free angles. -/
abbrev Show.F (s : Show) (i : ℕ) := Geo.taken EP.plan.theta (s.Y i)

/-- Agreement before an angle cut. -/
def Agree (n : Node 16) (θ φ : Ang) : Prop :=
  ∀ k, (EP.slot k).castSucc < n → θ k = φ k

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

abbrev house := yard 8

abbrev stageRoll : Roll := ⟨t1, nodeN⟩

/-- Position and velocity close on scheduled temporal arcs. -/
structure Near (L : Chair) (Y Z : SupplementaryPaths.Motion) (t : 𝓡) (δ : ℝ) : Prop where
  pos : ∀ x ∈ house, ∀ h ∈ L.dial.width t,
    Fare (fun z => (Y - Z) (t + z * h, x)) δ
  vel : ∀ x ∈ house, ∀ h ∈ L.dial.width t,
    Fare (fun z => (MovingDomain.dot Y - MovingDomain.dot Z) (t + z * h, x)) δ

/-- Domain of a path in the show. -/
abbrev floor (i : ℕ) := LaunchDepth.Track.screen t1 i ×ˢ house

abbrev H := pr 407
abbrev Z := pr 423

/-- Path ledger at given launch (can be used even beyond EP). -/
def shutter (L : Chair) (i : ℕ) (h : ℝ) (z : 𝓡 → ℝ) : MovingDomain.Ledger AsymptoticVector3 where
  clock := L.dial.clock.restrict (LaunchDepth.Track.screen t1 i)
  cap t := StressInverse.cap h (z t)
  dom := floor i

/-- Free-angle ledger through any path. -/
def row (L : Chair) (i : ℕ) := Ledger.turn (shutter L i H (fun t => Z * d₁ i t ^ 3)) EP.plan.da

/-- On the final path we have a better cap. -/
def front (L : Chair) := Ledger.turn (shutter L nodeN H (fun _ => Z)) EP.plan.da

/-- Validity of path ledgers, including the ones used in the shows. -/
class Theatre : Prop where
  dial (L : Chair) : L.dial.OK
  span (L : Chair) {t} : t ∈ Ports.hours → L.dial.span t < (pr 320)⁻¹
  clock (L : Chair) (i) : (L.dial.clock.restrict (LaunchDepth.Track.screen t1 i)).OK
  fixed (L i) {h z} : pr 300 ≤ h → h ≤ z → (shutter L i h (fun _ => z)).OK
  cubic (L) {i h z} : i ≤ t1.m → pr 300 ≤ h → h ≤ z →
    (shutter L i h (fun t => z * d₁ i t ^ 3)).OK
  desk_front (L) : (shutter L nodeN H (fun _ => Z)).OK
  row (L) {i} : i ≤ nodeN → (row L i).OK
  front (L) : (front L).OK

variable [ReferenceMotion.Plate] [LaunchLabels.Address]
  [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]

/-- A launched stage through all free angles and paths. The derived
work (recognition, pressure geometry, etc.) is intentionally separate. -/
structure Staged (L : Chair) (b : Poster) (n : Node 16) (s : Show) : Prop where
  journey (ξ) :
    Journey stageRoll house (yard L.edge) WindingPlacement.gate₁
      (LayerMatching.potential b n s.c ξ) (s.y ξ) s.x 0
  resident (ξ) :
    Repinning.Resident L.dial s.x (deployed light₁ house (s.y ξ))
  ground : Ground PortEnvironment.shelf (Real.sqrt (pr 412)) H (pr 414) s.c.π
  holds : Holds (yard L.edge) s.c.π
  loud : b.Loud s.c.m n (pr 404)
  filed {i} : i ≤ nodeN → MovingDomain.HasLineExtensionBound (row L i) (s.Y i)
  station : MovingDomain.HasLineExtensionBound (front L) (s.Y nodeN)
  tag {i} : i ≤ nodeN → b.Tag (floor i) (s.Y i)
  blind {i} : i ≤ nodeN → ∀ t x, (t, x) ∈ floor i → ∀ θ φ,
    Agree n θ φ ∨ x ∉ yard L.edge → s.Y i (t, x, θ) = s.Y i (t, x, φ)
  near {i} : i ≤ nodeN → ∀ ξ, ∀ t ∈ (LaunchDepth.Track.screen t1) i,
    Near L (s.y ξ i) (Plate.y i) t ((pr 400)⁻¹ / d₁ i t)
  close (ξ) : ∀ t ∈ (LaunchDepth.Track.screen t1) nodeN,
    Near L (s.y ξ nodeN) (Plate.y nodeN) t (pr 429)⁻¹
  early {i} : i < nodeN → ∀ t x, (t, x) ∈ floor i → t ∈ (LaunchDepth.Track.toGate t1) nodeN →
    ∀ θ, ‖Geo.bar₂ (d₁ i t)
      (s.F i (t, x, θ) - Geo.reel (Function.uncurry (WindingPlacement.S₁ i))
        (t, x))‖ ≤ pr 419 / d₁ i t

abbrev Ghost (b : Poster) (g : Show) := Staged ghost b roundE g

/-- Accuracy against a leading pair, on the station path. -/
abbrev Reads (g : Show) := Geo.Ghost.Check (g.Y nodeN)

/-- The RP.c stage over a particular Ghost. -/
structure Final (b : Poster) (g f : Show) : Prop extends Staged duo b full f where
  shadow {i} : i ≤ nodeN → ∀ ξ, ∀ t ∈ (LaunchDepth.Track.screen t1) i,
    Near duo (f.y ξ i) (g.y ξ i) t (pr 460 / pr 480)
  peel {i} : i ≤ nodeN → ∀ j ξ β, Agree (EP.pNode j) ξ β → ∀ t ∈ (LaunchDepth.Track.screen t1) i,
    Near duo (f.y ξ i) (f.y β i) t (pr 460 / d₁ i t * ‖P.ell j‖)

variable [CoupledStages.StageGeometry] [GhostID]

/-- Ghost, after the first solve. -/
class Opened : Prop where
  ghost : Ghost CoupledStages.banner GhostID.g
  priced : ∃ L, Geo.Ghost.Quote L ∧ Reads GhostID.g L

/-- Final, after the third solve. -/
class Premiered [FinalID] : Prop where
  finale : Final CoupledStages.banner GhostID.g FinalID.f

end PressureFeedback.Playbill

/-! ## Kinematic prices

We often take temporal prices for both position and velocity of a
motion at once. This is done even in free angles (angle a passive
variable). For a regular trajectory the velocity upon reading on a
frozen-angle section agrees with reading off velocity first (`now_eq`,
for regular sections).
-/

namespace PressureFeedback

open Analysis.AsymptoticField MovingDomain Filter Topology Set
open scoped FastCol

variable [Scale]

namespace RP

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [NormedAddCommGroup X] [NormedAddCommGroup X']
variable [NormedSpace 𝓡 X] [NormedSpace 𝓡 X']

/-- Dual reading: position and velocity. -/
def now (Y : 𝓡 × X → E) (q : 𝓡 × X) := (Y q, MovingDomain.dot Y q)

variable {Y Y' : 𝓡 × X → E} {Z : 𝓡 × X' → E}

lemma now_congr {p} (e : Y =ᶠ[𝓝 p] Y') : now Y p = now Y' p :=
  Prod.ext e.eq_of_nhds (MovingDomain.dot_congr e)

variable {E₀ X₀ X₀' : ℕ → Type}
variable [Model E E₀] [Model X X₀] [Model X' X₀']

lemma now_eq {t x y} (a : RegularAt Y (t, x)) (b : RegularAt Z (t, y))
    (e : ∀ᶠ s in 𝓝 t, Y (s, x) = Z (s, y)) :
    now Y (t, x) = now Z (t, y) :=
  Prod.ext e.self_of_nhds ((a.dirDerivWithin_left _).symm.trans
    ((MovingDomain.dirDerivWithin_congr e _).trans (b.dirDerivWithin_left _)))

end RP

namespace Playbill.Near

open RP (now now_congr)
open Material (Farm)
open BufferedCylinder (Day Hall)
open Cadence

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]
variable {L : Chair} {X Y Z : SupplementaryPaths.Motion} {t : 𝓡} {A : ℝ}

lemma via (p : ∀ x ∈ house, ∀ w ∈ L.dial.width t,
    Fare (fun z => now X (t + z * w, x) - now Y (t + z * w, x)) A) : Near L X Y t A :=
  ⟨fun x hx w hw => (p x hx w hw).fst, fun x hx w hw => (p x hx w hw).snd⟩

variable (h : Near L X Y t A)
include h

lemma pair {x} (hx : x ∈ house) {w} (hw : w ∈ L.dial.width t) :
    Fare (fun z => now X (t + z * w, x) - now Y (t + z * w, x)) A :=
  ((h.pos x hx w hw).prod (h.vel x hx w hw)).mono (max_le le_rfl le_rfl)

lemma mono {B} (le : A ≤ B) : Near L X Y t B :=
  via (fun _ hx _ hw => (h.pair hx hw).mono le)

lemma symm : Near L Y X t A :=
  via (fun _ hx _ hw => (h.pair hx hw).neg.congr fun _ _ => (neg_sub ..).symm)

lemma through (g : Near L Y Z t A) : Near L X Z t A :=
  via (fun _ hx _ hw => ((h.pair hx hw).add_same (g.pair hx hw)).congr
    fun _ _ => (sub_add_sub_cancel ..).symm)

lemma congr [YardLaws] {U : Set 𝓡} (o : IsOpen U)
    (stays : ∀ w ∈ L.dial.width t, ∀ z ∈ MovingDomain.slit, t + z * w ∈ U)
    {X' Y'} (e : EqOn X' X (U ×ˢ house)) (f : EqOn Y' Y (U ×ˢ house)) :
    Near L X' Y' t A := by
  refine via fun x hx w hw => (h.pair hx hw).congr fun z hz => ?_
  have m := (o.prod (YardLaws.region 8).isOpen).mem_nhds
    (show (t + z * w, x) ∈ U ×ˢ house from ⟨stays w hw z hz, hx⟩)
  rw [now_congr (e.eventuallyEq_of_mem m), now_congr (f.eventuallyEq_of_mem m)]

end Playbill.Near
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes

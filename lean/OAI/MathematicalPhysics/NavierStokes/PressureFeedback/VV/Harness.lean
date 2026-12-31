module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Rotor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PathStudio
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure

/-!
# Harness for engaging the rotors

Paper III §§RX,RV. Construct the local pieces used by `Guide` from
solutions on the disk, including a family of solutions with common hull.

* `matched`: from the comparison via Reach; works for motions on any
  applicable bands, not necessarily issued through Deep.
* `rolls_two`: from Deep pose on its estate.
* `replay`: compare a local piece with a station pose. In particular
  this permits that station using a translation at launch in the gaps.
* `run`: Relabel a Run by a change of labels, e.g. one of the rotors
  in a tour; notably pay same glow, same curl launch condition if
  unchanged near active labels.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VV
open Analysis.AsymptoticField Set Cadence BufferedCylinder LaunchDepth WindingPlacement LaunchLabels
open LaunchLabels.Address MovingDomain LayerMatching
open SupplementaryPaths hiding LaunchedMotion
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Static relabel throughout spacetime. -/
def relabel (r : AsymptoticVector3 → AsymptoticVector3)
    (Y : SupplementaryPaths.Motion) : SupplementaryPaths.Motion :=
  fun z => Y (z.1, r z.2)

/-- Workspace-preserving, locally identity through core points. -/
structure Relabel (Ω K : Set AsymptoticVector3)
    (r : AsymptoticVector3 → AsymptoticVector3) : Prop where
  place : MovingDomain.Place Ω r
  onto : BijOn r Ω Ω
  fixed {x} : x ∈ Ω → x ∈ K → r =ᶠ[nhds x] id

variable [a : Params] [Day] [Act] [Address]

/-- Stable through rotor movements. -/
structure Range (Ω : Set AsymptoticVector3) : Prop where
  sub : Ω ⊆ disk
  stable {x y} : x ∈ Ω → ‖y - x‖ < Real.exp (-a.B 799.9) → y ∈ Ω

theorem Bearing.stays {s d H z Ω} (h : Bearing s d H z) (b : Range Ω) :
    BijOn z.send Ω Ω := by
  refine ⟨fun x hx => b.stable hx (h.movement (b.sub hx)), h.onto.injOn.mono b.sub, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.onto.surjOn (b.sub hy)
  exact ⟨x, b.stable hy ((norm_sub_rev ..).trans_lt (h.movement hx)), rfl⟩

theorem Bearing.local_id [ArcOK] {s d H z} (h : Bearing s d H z)
    {x} (hx : x ∈ Address.disk) (u : x ∈ active) :
    z.send =ᶠ[nhds x] id :=
  h.holds.eventuallyEq_of_mem
    ((h.place.op.isOpen.inter ArcOK.active_open.isOpen).mem_nhds ⟨hx, u⟩)

variable [Hall] [Encore] [LaunchDepth.Cabinet]

/-- Price at input to a tour. -/
def Run.fare : Run → ℝ
  | first => Real.exp (a.B 499)
  | second => Real.exp (a.B 798)

/-- Tools for applying `Guide` and using the resulting rotors. -/
class Harness : Prop where
  /-- Relabel with any Bearing, through suitable stable sets. -/
  relabels {s d H z Ω K} : Bearing s d H z → OpenRep Ω → Range Ω → K ⊆ active →
    Relabel Ω K z.send
  run {I Ω K s g P Y v f r} : SupplementaryPaths.LaunchedMotion I Ω K s g P Y v f → Relabel Ω K r →
    SupplementaryPaths.LaunchedMotion I Ω K s (g ∘ r) P (relabel r Y) v (relabel r f) ∧
      EqOn (aura Ω (relabel r Y)) (aura Ω Y) I
  /-- The Deep solver on the disk produces the required local placements. -/
  rolls_two {K H p i U π h} {B} {Y : Pose B} (r : Run) :
    (Studio.two.make K H p i U).Blue t2 i gate₂ H (Studio.two.j i) →
    K ⊆ active →
    (Studio.two.make K H p i U).Kept π h →
    (∀ x ∈ Address.disk, ‖π x‖ ≤ r.fare) →
    (∀ β, ∃ φ, (Studio.two.make K H p i U).Pose φ h (Y β)) →
    Rolls r.P H U i Y
  matched {i} : Tested t2 R₂ gate₂ (disk ∩ active) → i < t2.m →
    ∀ {B} {Y Y' : Pose B},
      (∀ β, ∃ π K K',
        Pattern (disk ∩ active) (R₂ (i + 1)) π ∧
        Hop t2 i (Track.pairBand t2 i) disk K gate₂ π (Y β) ∧
        Hop t2 (i + 1) (Track.shortBand t2 (i + 1)) disk K' gate₂ π (Y' β)) →
      Matched i Y Y'
  replay {i} : Tested t2 R₂ gate₂ (disk ∩ active) → i ≤ t2.m →
    ∀ {P Y Z Ω K K' r},
      Pattern (disk ∩ active) (R₂ i) P → Holds Ω P →
      Hop t2 i (Track.shortBand t2 i) disk K gate₂ P Y →
      Hop t2 i (Track.shortBand t2 i) Ω K' (fun j => gate₂ j ∘ r) P Z →
      MapsTo r Ω disk → EqOn r id (Ω ∩ active) →
      EqOn Z (relabel r Y) (Track.shortBand t2 i ×ˢ Ω)

export Harness (rolls_two)

end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes

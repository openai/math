module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Ratchet

/-!
# The E yaw

Paper III, RP. Before restoring P in isolation one must read
the EP-stage motion through free P angles only, substituting E
angles with zero offset. Apply the substitution on **launch** as
well. E oscillations become part of a new slow seed. The remaining
voices are *exactly* the old P-slot voices through the same E
substitution.

Here is the view for that restoration, plus projection costs for
the other RP interfaces (geometry and the ghost replay).
See `Semiplay`, `Playback`; proofs in Calendar.

* For the Final: the Y field with P angles free (`YP`, `aisle`
  ledger; see `DuoView`), the sections (`yP`) through those angles,
  new seed and static prices, full mint with the old and also the new
  cast, static prices on the mint (through **faster** rates).
* For both shows: section ledger (`seat`) at every offset on
  all old angles. For the Ghost we have the **slower** rates here:
  this stage is blind to remaining angles. See `GhostView` and
  `Quill` for the static prices on its seed and spin.
-/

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
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

abbrev pAng := KP → 𝓡
abbrev through := Fin.last 6

lemma Agree.atYaw {i : Node 5} {θ φ : Ang}
    (e : ∀ k, θ (.inl k) = φ (.inl k))
    (right : ∀ k, (P.slot k).castSucc < i → θ (.inr k) = φ (.inr k)) :
    Agree (EP.pNode i) θ φ := by
  rintro (k | k) hk
  · exact e k
  · exact right k (Nat.lt_of_add_lt_add_left (n := 11) hk)

lemma Agree.atE {θ φ : Ang} (e : ∀ k, θ (.inl k) = φ (.inl k)) : Agree roundE θ φ :=
  atYaw (i := 0) e (fun _ h => absurd h (Nat.not_lt_zero _))

variable [p : Params]

section

namespace Show

/-- Into free P angles. -/
abbrev YP (s : Show) (i : ℕ) := s.Y i ∘ project

/-- Sections with offset on P angles only. -/
abbrev yP (s : Show) (ξ : pAng) := s.y (pAngles ξ)

/-- Projected voices. -/
def mP (s : Show) : Banner.Choir KP 5 := fun i => s.c.m (embP i) ∘ projectZ

lemma sample_YP (s : Show) (ξ : pAng) (i : ℕ) :
    sample P.plan.theta ξ (s.YP i) = s.yP ξ i := by
  funext z
  change s.Y i (z.1, z.2, projectAngles _ _) = _
  rw [projectAngles_add, projectAngles_theta]
  rfl

variable [CoupledStages.StageGeometry]

/-- New seed after taking E with zero offset. -/
abbrev seed (s : Show) := LayerMatching.potential CoupledStages.banner roundE s.c 0

/-- Recast for just P. -/
def castP (s : Show) : LayerMatching.Cast KP 5 := ⟨s.seed, s.mP⟩

/-- Full mint with P-angle offset. -/
abbrev mint (s : Show) (ξ : pAng) := LayerMatching.potential CoupledStages.banner full s.c (pAngles ξ)

end Show

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

/-! ## Rates after substitution

For yawing the Final, we use [431] through spatial labels and
unchanged P angular rates. Through sections, [431] for Ghost,
[485] for Final. Vertically, these rates are multiplied by a
depth factor cubed.
-/

def seat (r : ℝ) (L : Chair) (i : ℕ) := shutter L i r (fun t => r * d₁ i t ^ 3)

abbrev aisle (L : Chair) (i : ℕ) := Ledger.turn (seat (pr 431) L i) P.plan.da

/-- Ledger for sections at arbitrary offsets in the old EP angles. -/
structure View (r : ℝ) (L : Chair) (s : Show) : Prop where
  seat_ok {i} : i ≤ nodeN → (seat r L i).OK
  sectionFiled {i} : i ≤ nodeN → ∀ ξ, MovingDomain.HasLineExtensionBound (seat r L i) (s.y ξ i)

variable [ReferenceMotion.Plate] [CoupledStages.StageGeometry] [RP.BannerID]

/-- Ghost: E only, so every slot played becomes seed. -/
structure GhostView (s : Show) : Prop extends View (pr 431) ghost s where
  ground (ξ) : Ground PortEnvironment.shelf (pr 437) (pr 435) (pr 435)
    (LayerMatching.potential CoupledStages.banner roundE s.c ξ)

/-- Final: a P play on the new seed. -/
structure DuoView (s : Show) : Prop extends View (pr 485) duo s where
  filed {i} : i ≤ nodeN → MovingDomain.HasLineExtensionBound (aisle duo i) (s.YP i)
  tag {i} : i ≤ nodeN → RP.banner.Tag (floor i) (s.YP i)
  base : Ground PortEnvironment.shelf (pr 437) (pr 435) (pr 435) s.seed
  nice : RP.banner.Nice (fun z => s.seed z.1)
  holds : Holds (yard duo.edge) s.seed
  ground (ξ) : Ground PortEnvironment.shelf (Real.sqrt (pr 484)) (pr 484) (pr 484) (s.mint ξ)
  holdsAt (ξ) : Holds (yard duo.edge) (s.mint ξ)
  launch (ξ) : s.mint ξ = LayerMatching.potential RP.banner through s.castP ξ
  loud : RP.banner.Loud s.mP through (pr 404)

variable [LaunchLabels.Address] [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]

/-- Projection step, not depending on the actual choice of shows. -/
class Semiplay : Prop where
  ghost {s} : Ghost CoupledStages.banner s → GhostView s
  duo {s} : Staged duo CoupledStages.banner full s → Playbill.DuoView s
  theta : RP.banner.theta = P.plan.theta

lemma Show.sect_YP [Playbill.Semiplay] (s : Show) (ξ : pAng) (i : ℕ) :
    RP.banner.sect ξ (s.YP i) = s.yP ξ i := by
  rw [Banner.sect, Semiplay.theta, s.sample_YP]

end

/-! ## Ghost spin after the E yaw

The (label) vorticity can be read purely from launch. Thus it
has static-banner regularity, through free angles with no
depth losses. Through all sections it remains exactly that
vorticity on the entire trip, by the Cauchy invariant.

Also the static yaw on legal dials. Like spin and like launch
voices, these transport with no loss.
-/

variable [CoupledStages.StageGeometry]

/-- Ghost launch spin through free angles. -/
def Show.spin (s : Show) (z : Banner.Z K) : AsymptoticVector3 :=
  WaveMatch.spin
    (LayerMatching.potential CoupledStages.banner roundE s.c (z.2 - EP.plan.theta z.1)) z.1

abbrev Show.spinP (s : Show) := s.spin ∘ projectZ

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm] [RP.BannerID]

/-- Before and after the E yaw, ghost spin is admissible through
no P angles. -/
structure Quill (s : Show) : Prop where
  cauchy {i} : i ≤ nodeN → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ house, ∀ θ,
    Geo.spin (s.F i (t, x, θ)) = s.spin (x, θ)
  ep (j) : CoupledStages.banner.Ratchet (embP 0) (fun z => s.spin z j)
  rp (j) : RP.banner.Ratchet 0 (fun z => s.spinP z j)

variable [ReferenceMotion.Plate] [LaunchLabels.Address]
  [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]

class Playback : Prop where
  quill {s} : Ghost CoupledStages.banner s → Quill s
  legal {i x} : CoupledStages.banner.Legal (embP i) x → RP.banner.Legal i (x ∘ projectZ)

end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes

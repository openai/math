module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.SpeedArc
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Detector

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Coordinate arcs of a compatible frame
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open FlagRealization FormalFlags

theorem CompatibleFrame.coordinateArcs : ∀ᵂ M,
    ∀ [AutWorld M] {n : Ix} [Finite n.E] {Y : EstimateFamily n} [Finite (Ax Y)] {S : Scale}
    {y} (r : CompatibleFrame Y S y)
    {d u}, Y.Cert S d y u → ∀ i,
    TestFamily S Y u r.frameFamily.A (ray Y i (↑(1 : S.K))) r.frameFamily.flag (fun c => (r.tread i c).F) := by
  eventually M =>
  intro _ n _ Y _ S y r d u cert i
  have w := ‡CompatibleFrame.wide r
  refine ⟨fun c => ⟨_,_,‡CompatibleFrame.cue r i c cert,rfl⟩,
    ⟨_,‡CompatibleFrame.cue r i 1 cert,rfl⟩,?_,?_,
    fun c => (r.frameFamily.arcFrame (Pi.single i c)).griff w⟩
  · unfold tread
    rw [Pi.single_zero]
    exact FrameFamily.ArcFrame.zero _
  · intro c k v
    exact (r.frameFamily.arcFrame (Pi.single i c)).resize w (Units.mk0 (2 : S.K) (by norm_num))
      (by ext; simp [Pi.single_apply]) (r.frameFamily.arcFrame (Pi.single i (2*c))) k v

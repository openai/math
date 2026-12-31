module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts

-- internal

/-!
# Realigning a linear residual

Specialize `Wave.LinearEq.acc_align` (invariance of residual under a time-preserving
coordinate change) to the dictionary between lab and aligned coordinates. Lab
components, i.e. composing with the chart, not tensor pullback. For a play solving
the periodic problem we apply to the linearized **frozen settings** equation,
so no terms varying the channel readings.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

open ER Wave

variable {c : Source.Config} {p : Play c} {x : X 4}

lemma Charts.align_acc {ι V : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hc : p.Charts 2) (A : LinearEq ι) {u : X 4 → ι → V} (hu : CAt 2 u (p.phi x)) :
    pds [0, 0] (u ∘ p.phi) x - (A.align p.phi x).acc (u ∘ p.phi) x =
      pds [0, 0] u (p.phi x) - (A (p.phi x)).acc u (p.phi x) := /-impl-/
  A.acc_align hu (hc.phi_reg x) (hc.phi_det (by decide) x).ne'
    (changeJet_time ((hc.phi_reg x).diff (by decide)) (.of_forall p.phi_time))

lemma Solves.realign [c.Ready] (h : p.Solves)
    {u : TenF} (hx : x ∈ p.D) (hu : CAt 2 u (p.phi x)) :
    pds [0, 0] (u ∘ p.phi) x - (p.alignedEqn x).acc (u ∘ p.phi) x =
      p.frozen.linF p.g u (p.phi x) := /-impl-/ by
  have hc := h.charts.lower (c.two_W.trans (Nat.cast_le.mpr c.W_mid))
  have ht := h.sol.ok.temporal _ ⟨x, ⟨hx, trivial⟩, rfl⟩
  exact (hc.align_acc p.eqn hu).trans (p.frozen.linF_eq_acc ht hu).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

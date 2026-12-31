module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Input
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.FarCost
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Initializing the far budget
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

open Kerr.Far Filter
open scoped SmoothBranching.Ultra.Grow
variable {e : Err d} {N : ℕ} {ε : Hy ℝ}

theorem Input.seed (h : e.Input N ε) : e.Seed N ε := by
  intro z ht hx
  have h := h z ht
  exact ⟨(h.1.pcap hx).trans (by ugrow [hx, weight_x z]),
    (h.2.1.pcap hx).trans (by ugrow [hx, weight_x z])⟩

private theorem start (h : e.Input N ε) (l : Level) (z : ∀ [UIdx], d.zone.Loc) (A : Hy ℝ)
    (ht : Ev (z.val 0 = 0)) (hx : x z ^ (-7/16 : ℝ) ≲ A) :
    Jet.ZCap z (l.order N) true e.w (ε*A / √(farWeight l z)) ∧
    Jet.ZCap z (l.order N) true e.a (ε*A / √(transportWeight l z)) ∧
    Jet.ZCap z (l.order N) true e.deep (ε*A / √(deepWeight l z)) := by
  have ht' : Ev (l.weight (z.val 0) = 1) :=
    ht.mono fun h => (congrArg l.weight h).trans (l.weight_zero)
  obtain ⟨ha,hw,-⟩ := h z ht
  refine ⟨(hw.mono (l.order_le _)).trans ?_, (ha.mono (l.order_le _)).trans ?_,
    cap_deep ((ha.mono (l.order_le _)).trans ?_)⟩ <;>
    ugrow [ht', hx, weight_facts l z]

theorem Input.far (h : e.Input N ε) : e.Far N ε true 0 := by
  have aux (l : Level) : ∀ᶠ p in (0 : d.Time).slice.probes,
      Jet.ZCap p.x (l.order N) true e.w (ε*p.A / √(farWeight l p.x)) ∧
      Jet.ZCap p.x (l.order N) true e.a (ε*p.A / √(transportWeight l p.x)) ∧
      Jet.ZCap p.x (l.order N) true e.deep (ε*p.A / √(deepWeight l p.x)) := by
    filter_upwards [(0 : d.Time).slice_mem,
      (0 : d.Time).slice_x_rpow (by norm_num : (-1/2 : ℝ) < -7/16)] with p hp hx
    exact start h l _ _ (hp.mono fun a => a.1) hx
  exact {
    w l := FarCost.initial ((aux l).mono fun _ hp _ => hp.1)
    rest l := FarCost.initial ((aux l).mono fun _ hp _ => cap_rest hp.1)
    a l := FarCost.initial ((aux l).mono fun _ hp _ => hp.2.1)
    deep l := FarCost.initial ((aux l).mono fun _ hp _ => hp.2.2)
    peak z ht _ := by
      have ht' : Ev (z.val 0 = 0) := ht.mono fun hz => hz.antisymm z.property.1.1
      exact (h z ht').2.2.mono (Nat.sub_le _ _)
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

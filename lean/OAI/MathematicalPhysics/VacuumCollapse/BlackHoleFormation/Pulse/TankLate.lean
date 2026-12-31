module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Transport
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr

/-!
# Restricting to the late box

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology

lemma Chest.OnBox.late {c : Chest} {k : ℕ∞ω} {B : Box} {L : Tilt}
    (h : c.OnBox k B L) {Z : ℝ}
    (hlo : B.lo ≤ 0.01) (hhi : Z ≤ B.hi)
    (hs : (Chest.late Z).set ⊆ B.set)
    (hl : EqOn L level (Ioi 0)) :
    c.Late k Z := by
  have he {v} (hv : 0.01 ≤ v) : L =ᶠ[𝓝 v] level :=
    (lt_mem_nhds (show 0 < v by linarith)).mono fun _ hp => hl hp
  refine
    { equiv := h.equiv
      ev_cd := fun p hp => h.ev_cd p (hs hp)
      live :=
        { cdL := fun _ => contDiffAt_const
          pos := fun _ _ _ => by rw [tilt_level]; exact zero_lt_one
          cdS := fun hp => h.live.cdS (hlo.trans hp)
          spin := h.live.spin }
      tail := h.tail
      full := ?_
      trace := ?_ }
  · intro p hp
    refine (h.full p (hs hp)).congr .rfl ?_
    have hc : ContinuousAt Pt.v p := continuousAt_fst.fst
    filter_upwards [hc.eventually (he hp.1.1)] with y hy
    exact congrArg (fun t => aim t (n y.u)) hy
  · intro v q hv hq
    obtain ⟨b,hb⟩ := h.trace ⟨hlo.trans hv.1,hv.2.trans hhi⟩ hq
    rw [AP.Scri.Trace.emit_congr 1 (p := (v,q)) (he hv.1) .rfl] at hb
    exact ⟨b,hb⟩

lemma Tank.Runs.late {T : Tank} {k : ℕ} {Z : ℝ} {i : Inlet} {c : Param → Chest}
    (h : T.Runs k Z i c) {z} (hz : z ∈ params) :
    (c z).Late k Z :=
  (h.at hz).slab.late (h.neg.le.trans (by norm_num)) le_rfl h.late_subset h.flat_end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

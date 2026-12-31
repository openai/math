module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Density
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.DenseAPI

/-!
# Density on the chamber floor: assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

set_option autoImplicit false

public section

section
open SmoothBranching

open Density SmoothBranching.Lor SmoothBranching.Geometry SmoothBranching.World

theorem denseProof [PathTheory] [PushAPI] [Graph.BarrierAPI] [ReachAPI] [Pin.IsolationAPI] :
    DenseAPI where
  dense {g P e} setup per pos tan {x} hx hi {_} hU := by
    have h : Frame g rim stop P e := ⟨setup, tan, pos, funext per⟩
    have anc (D : ℝ) : ∃ p, (ofSlice g).Causal (shell rim stop) p (tx 0 x) ∧ p 0 ≤ D := by
      obtain ⟨t,ht⟩ := exists_lt (min D 0)
      obtain ⟨p,hp,hc⟩ := hx t (lt_min_iff.mp ht).2
      exact ⟨p, hc.mono (fun _ hp => hp.2), hp.trans_le (lt_min_iff.mp ht).1.le⟩
    simpa only [neg_mul] using! h.density anc hi hU

open SmoothBranching.Bichar in
/-- Floor witness for points with an eternal past in the shell.
This requires no pin, just the shell setup. -/
lemma eternal_floor [PathCalc] [ReachAPI] {g : Met} (s : Setup g rim stop)
    {y : V 4} (hy : 0 ≤ y 0)
    (h : ∀ D : ℝ, ∃ p : V 4, p 0 < D ∧ (ofSlice g).Causal (shell rim stop) p y) :
    ∃ x ∈ floorSet g, (ofSlice g).Causal (shell rim stop) (tx 0 x) y := by
  obtain ⟨p,-,k⟩ := ReachAPI.past s (x := y) fun D =>
    (h (y 0 - D)).imp fun z ⟨hlt,hc⟩ => ⟨hc, by linarith⟩
  refine ⟨(ray g (y 0) (sp y,p) 0).1, fun t ht => ?_, ?_⟩
  · exact ⟨event g (y 0) (sp y,p) t, rfl, segment_causal ht.le
      (fun v hv => (k v (hv.2.trans hy)).lives)
      (fun v hv => ⟨hv.2,(k v (hv.2.trans hy)).finish⟩)⟩
  · have c := segment_causal hy (fun v hv => (k v hv.2).lives)
      (fun v hv => (k v hv.2).finish)
    rwa [event_self, tx_sp] at c

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Paint.denseProof

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

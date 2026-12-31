module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolTor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Torus and cylinder test domains
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra

variable {n : ℕ} {I J : Type} {b : Budget} {A : Hy ℝ} {m : ℝ}

/-- Torus analogue of the full lane test domain. -/
def TorFull (x : Hy (Arr (Λ n × I))) : Prop :=
  ∀ r : ℝ, Ev (Fits (vsob r) x)

theorem TorFull.testDom : TestDom (TorFull (n := n) (I := I)) :=
  TestDom.iInter fun r => TestDom.wtDom (vsob r)

theorem TorOrd.ready {T : Hy (MatOp (Λ n × I) (Λ n × J))} (h : TorOrd b A m T) :
    Ready TorFull TorFull T where
  left := TorFull.testDom
  right := TorFull.testDom
  ap hx r := by
    filter_upwards [(h r).maps, hx (r + m)] with _ h hx
    exact h.ap hx
  adj hy r := by
    filter_upwards [(h (-r - m)).maps, hy (r + m)] with _ h hy
    have g := h.dag
    rw [← vsob_neg, ← vsob_neg, sub_add_cancel, neg_neg, show -(-r - m) = r + m by ring] at g
    exact g.ap hy
  law hx hy := by
    filter_upwards [(h 0).maps, hx (0 + m), hy (-0)] with _ h hx hy
    exact h.law hx (by simpa using hy)

theorem TorPDO.ready [TorAPI] [Fintype I] [Fintype J] {T : Hy (MatOp (Λ n × I) (Λ n × J))}
    (h : TorPDO b A m T) : Ready TorFull TorFull T :=
  h.order.ready

theorem Bump.ready_pull [LocalSobAPI] [HPeriod] [Fintype I] {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (s : Hy Patch) :
    Ready Full TorFull (s.pull (I := I) d) where
  left := TestDom.iInter fun r => TestDom.wtDom (full r)
  right := TorFull.testDom
  ap hx r := by
    filter_upwards [(Patch.omb_pull (I := I) s hd r).maps, hx r] with _ h hx
    exact h.ap hx
  adj hy r := by
    filter_upwards [(Patch.omb_push (I := I) s hd r).maps, hy r] with _ h hy
    exact h.ap hy
  law hx hy := by
    filter_upwards [(Patch.omb_pull (I := I) s hd 0).maps, hx 0, hy 0] with _ h hx hy
    exact h.law hx (by simpa using hy)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

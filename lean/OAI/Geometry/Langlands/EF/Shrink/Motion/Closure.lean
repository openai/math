module

public import OAI.Geometry.Langlands.EF.Shrink.MotionAPI
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Desk
import OAI.Geometry.Langlands.EF.Shrink.Motion.Operation
import OAI.Geometry.Langlands.EF.Shrink.Motion.Scales
import OAI.Geometry.Langlands.EF.Shrink.Motion.MainDesk
import OAI.Geometry.Langlands.EF.Shrink.FusionClosure
import OAI.Geometry.Langlands.EF.TCGrid.All

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

theorem fees : ∃ f : Fees, @Fees.Laws f := by
  let : Fees := ⟨fun i => 4*i+1, by decide⟩
  have fee (i) : Fees.fee i = 4*i+1 := rfl
  refine ⟨inferInstance, ?_⟩
  constructor <;> simp only [Desk.WireRep, Desk.Count]
  · intro _ D
    exact (D.g.has_id D.enc).mono (Nat.zero_le _)
  · intro _ _ _ _ _ _ _ h e
    exact h.mono (by rw [fee, fee]; omega)
  · intro _ _ _ _ _ _ _ _ _ _ h k
    exact (h.pair k).mono (by rw [fee, fee, fee]; omega)
  · intro _ _ _ _ _ _ _ _ _ h e
    exact h.rewire e
  · intro _ _ _ _ _ _ h n
    exact h.toBitVec n
  · intro _ _ _ _ _ _ _ h c w
    exact (h.toNat c (w.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).mono
      (by rw [fee, fee]; omega)
  · intro _ _ _ _ _ _ _ h e
    exact h.mono (by rw [fee, fee]; omega)
  · intro _ _ _ _ _ _ _ _ h p c
    exact h.reindex p c
  · intro _ _ _ _ _ _ _ _ h k
    exact (h.add k).mono (by rw [fee, fee, fee]; omega)
  · intro _ _ _ _ _ _ _ _ h k
    exact (h.sub k).mono (by rw [fee, fee, fee]; omega)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h k u v
    exact (h.iteLE k u v).mono (by simp only [fee]; omega)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h k v
    refine ((h.sumEq k v).mono (by simp only [fee]; omega)).congr fun _ _ => ?_
    rw [finsum_eq_sum_of_fintype]

theorem claim : Claim :=
  let ⟨_, _⟩ := fees
  claim_of fusionAPI (Provision.of_windows Provision.windows) (toolbox ample)

end Motion

end OAI.Geometry.Langlands.EF.Shrink

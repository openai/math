module

public import OAI.NumberTheory.BSD.C12.Spine.Seed
public import OAI.NumberTheory.BSD.C07.Collision.Rule
public import OAI.NumberTheory.BSD.C07.Profile.Price

/-! # A normalized kernel from arity one and unit width -/

namespace OAI.NumberTheory.BSD.C12

public theorem seed [RFClosed] [Masks.GenericAPI] [Masks.InterpolationAPI] [StableAPI]
    [MasksKernel] [DiagTheory] [CollisionRule] : Seed where
  exists_kernel p := by
    let D := p.kit 1 Nat.one_pos
    have hs := p.success 1 Nat.one_pos
    have h := hs.good 1
    have hr : (D.pkt.R 1).rho = 1 := hs.rho_one
    have hpos : 0 < (D.pkt.R 1).rho := by rw [hr]; exact zero_lt_one
    have hk := h.kernel hpos
    refine ⟨(D.mask 1).kernel, hk, hr, hk.cost_good, ?_,
      h.collision (D.pkt.full 1) hpos _ p.trace⟩
    -- Bands regularity is regularity of a particular box profile
    let B : Box := ⟨⟨0, 1/8, by norm_num, by norm_num⟩, 1, zero_lt_one⟩
    exact (h.price hpos).regular_box hpos B

end OAI.NumberTheory.BSD.C12

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ramps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
import OAI.NumberTheory.Langlands.Jensen.TameCriteria

/-!
# Soundness of ramps from joint legality
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Mixed

variable {p : Nat.Primes} {B : Base} [LMS.RevalueAPI.{0}] [IsAlgClosed (C p)]
  {s : Spindle B.R} {d : Flow B s} {T : PlaceTower}

lemma ramps_sound (h : Marking.JointAt (ramps d T) p) : Marking.SoundAt (ramps d T) p where
  anti _ _ _ _ _ _ hv := ramps_antitone hv
  tame e _ _ hU _ _ hx := by
    obtain ⟨M, hm⟩ := bounded_of_ramps hx
    apply Jensen.TameOn.of_bounded ((h e hU).reg hx).cont
    intro v hv
    refine ⟨max 0 M, ?_⟩
    filter_upwards [v.tendsto_pt_cn.eventually (hU.isOpen.mem_nhds hv)] with z hz
    refine ⟨le_trans ?_ (hm z hz).1, (hm z hz).2.trans (shift_mono le_rfl (le_max_right ..))⟩
    exact (shift_mono le_rfl (neg_nonpos.mpr (le_max_left _ _))).trans_eq (shift_zero _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

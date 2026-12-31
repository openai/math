module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Passage of trials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Arith Filter

theorem trialTransfer [SampleAPI] [HubTransferAPI] [Marking.FlueAPI]
    [BoxBranchAPI] [HaveCanSpec] [LimitSpecAPI] : TrialTransfer := by
  constructor
  intro _ I U A B _ _ _ _ r T T' path K reach w x y pos ok b tr p F ι c fit loc m Y good a
  have trans := HubTransferAPI.transfer reach
  have pos' : 0 < y.X.rank := by
    rw [(trans.works ok tr).rank, one_mul]
    exact fit.width_pos
  have meets {e} (match_ : B.Matches T' e ι) :
      (Stream.along (r.prime p) b Y).Meets e pos' ι c (y.target p c) a 0 := by
    obtain ⟨s⟩ := SampleAPI.sample (r.prime p) e
    refine meets_along (q := fun i => (x i).target p c) s b pos pos'
      (fun _ => rfl) ?_ ?_ ?_
    · exact fun _ _ _ => tr.slot (Set.mem_univ F) _
    · exact fun _ _ _ => (trans.controlled ok).2.2 F trivial _
    · intro ε he
      filter_upwards [path match_ s, s.proj.eventually (good a ε he)] with j match' hj
      exact hj.meets match'
  refine ⟨pos', fun h => meets h, ?_⟩
  intro e match_ S D dom z hz _ s
  refine lift_play (ε := 1) (q := fun i => (x i).target p c) s fit loc dom hz pos (meets match_) ?_
  filter_upwards [path match_ s, s.proj.eventually (good a 1 zero_lt_one)] with j match' hj
  exact ⟨hj.meets match', hj.visible match' dom hz⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

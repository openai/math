module

public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.ActionA.RankRestrict
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Action
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Extending actions from PP generators
-/

public section

namespace OAI.NumberTheory.Langlands.AF.Generates

variable {K C D : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  [Abel D] [Measured D] [GenerationAPI]
  {S : ActionA C K} {i : AF C D}

/-- Lift action along PP generation, given the rank formula on generators.

This step gives scaling in the first (diagram) argument. We get biexactness
in applications using more, e.g. realizability. -/
theorem lift_action (hi : i.Generates) (h : S.RankFormula i) :
    ∃ (T : ActionA D K) (k : S.ModFun T),
      k.toAF = i ∧ (∀ a, (T.right a).Scales (len K a)) ∧ (S.Coherent → T.Coherent) := by
  refine (hi.naturals D).lift_action S (fun a L => L.Scales (len K a))
    (Exact.id _) (fun _ _ => Exact.seq) (fun _ _ hp => hp.exact) (fun a => ?_)
  refine hi.lift ((S.right a).seq i) ((len K).nonneg a) (fun _ _ f => ?_)
  exact (h f (aid a)).trans (by rw [Length.rk_aid, mul_comm])

end OAI.NumberTheory.Langlands.AF.Generates

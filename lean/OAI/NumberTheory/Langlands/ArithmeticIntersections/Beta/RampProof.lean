module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampMark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampSound

/-!
# Chamber ramps API proof block
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands

open Arith Mixed

lemma rampAPIProof [LMS.CompletionTheory.{0}]
    [HaveCanSpec] [EvalRank] [BoxBranchAPI] [Rack.NatTransferWorks.{0,0}]
    [Flow.QuotientsAPI]
    (h : ∀ (p : Nat.Primes) [IsAlgClosed (C p)], (Study.line (C p)).Admissible) :
    RampAPI where
  works := by
    intro _ B _ _ _ _ s d T p _ hs hd hj
    have hq := Flow.quotLaw hs hd hj
    have hr := hasRamps_of hs hq (h p)
    exact {
      admissible := h p
      has := hr
      sound := ramps_sound (by simpa using hr ⊥ (by simpa using hj))
      reg := fun D δ => D.reg_pad δ
      allows := fun hf he => ⟨_, Belt.Allows.of_picks T hf he⟩
      returns := fun hf => hf.ramp_returns hs hq
      pos := fun hf => hf.pos hs
      profile := fun hf => hf.profile_good hs
      continuous := fun hf e hx _ hk => hf.continuousOn_static hs e hx hk
    }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

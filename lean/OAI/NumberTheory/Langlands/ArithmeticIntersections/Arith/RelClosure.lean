module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftableCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! # Recovery calculus -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

attribute [local instance] RecoverRules.proof

theorem LiftRules.proof (p : Passage U R S) : LiftRules p where
  congr h _ e := ⟨h.recover.congr (e.mono fun _ => congrArg RelA.sb)⟩
  lifts_mor := Bridge.LiftProof.mor
  liftable {A B _ _ b} _ _ _ h := by
    refine ⟨h.rel.dom_top_iff.mp (by simp), h.rel.mulVal_bot_iff.mp (by simp), ?_⟩
    have hd := h.recover.degree
    rw [Bridge.LiftProof.d_graph_map] at hd
    have hm := (EReal.tendsto_coe.mpr b.tendsto_deg).neg
    have e : (B.deg : EReal) + -(B.deg : EReal) = 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    simpa only [Function.comp_def, e, sub_eq_add_neg] using Tendsto.comp
      (EReal.continuousAt_add (p := (↑B.deg, -(B.deg : EReal))) (by simp) (by simp))
      (hd.prodMk_nhds hm)
  exists_lifts b b' _ := b.exists_lifts_of_liftable b'
  seq h := Bridge.LiftProof.seq h
  prod h := Bridge.LiftProof.prod h
  right := Bridge.LiftProof.right
  left := Bridge.LiftProof.left
  push_ker h := Bridge.LiftProof.push_ker h
  range_ker := Bridge.LiftProof.range_ker

public theorem RelAPI.proof : RelAPI where
  recover _ := RecoverRules.proof
  rel _ := RelRules.proof
  lifts := LiftRules.proof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

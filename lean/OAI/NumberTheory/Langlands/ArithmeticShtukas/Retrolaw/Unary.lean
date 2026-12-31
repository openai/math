module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalAPI.Horizontal
public import OAI.NumberTheory.Langlands.WireOp
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.OpExternal
import OAI.NumberTheory.Langlands.OpWire

/-! # Unary horizontal comparison on opposite wires -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open ArithmeticIntersections FundamentalCurve

theorem unary [RC.HorizontalAPI] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] (m : T.unary.op.Model) :
    m.wire.Scales 1 ∧ m.wire.External := by
  have s := RC.HorizontalAPI.scales m.retro
  refine ⟨⟨fun _ _ _ _ _ h =>
    ShortExactA.op_iff.mp (s.exact (ShortExactA.unop_iff.mpr h)),
    fun X => s.len_mul X.unop, zero_le_one⟩, ?_⟩
  let : Abel B.R.N.op.op := inferInstanceAs (Abel B.R.N)
  exact TFun.External.of_retro (RC.HorizontalAPI.external m.retro)

theorem hc [RC.HorizontalAPI] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] (m : T.unary.op.Model) :
    m.wire.HC := by
  let : Abel B.R.N.op.op := inferInstanceAs (Abel B.R.N)
  exact TFun.HC.of_retro (RC.HorizontalAPI.hc m.retro)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

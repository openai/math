module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalAPI.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSat

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
open ArithmeticIntersections FundamentalCurve

/-- Same mechanism as `HorizontalAPI.hc`, from a corner sat witness. -/
class HorizontalCornerAPI : Prop where
  hc {B : Base} [B.Valid] [B.R.NeutralTensor]
      {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
      {m : TFun B.R.N C}
      (dense : m.SubquotDense) (hs : m.Scales 1)
      {c : Corner B.R m} (w : c.wire = .id _) (s : c.emb.Scales 1)
      (old : OldSat c) :
    m.HC

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

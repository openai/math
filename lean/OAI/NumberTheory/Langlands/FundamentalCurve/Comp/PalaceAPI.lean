module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Palace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Framing

/-! Frame clearance via compact law, interface. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections

class PalaceAPI : Prop where
  at_prime {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K)
    [Fintype q.G] {L : ℝ} {t : Tape B.P L} {l : t.Label q.G}
    (phase : l.Phase (T.motion q)) (full : t.Full) (one : t.mult = 1)
    {r} (hp : r ∈ (T.motion q).retained)
    (w : L < logPrime r) (z : ∃ e, (T.motion q).h r e = 1) :
    (∀ e, (T.motion q).h r e = 1) ∧
    (∃ sea : B.P.Eval r → q.G, Framing q sea) ∧
    ∀ sea : B.P.Eval r → q.G, Framing q sea → Palace l sea

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp

module

public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Seat.Reads
public import OAI.NumberTheory.BSD.C10.Match.Caps
public import OAI.NumberTheory.BSD.C11.B.Box
public import OAI.NumberTheory.BSD.C10.Variation.Dual
public import OAI.NumberTheory.BSD.C10.Variation.Hessian

public section
namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness

class Variation : Prop where
  dual {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
      {Ω : Sample} {X : XSystem e Ω}
      {M : Stage} [M.Tensor] [M.Full]
      {P : Carrier e.L M} {O : Outer X P} [O.Good]
      {π : P.Profile} (hf : O.Film π)
      {I : Idx} [Nonempty I] {j : X.Sel} {E : e.External}
      {m : QHerm I → ℝ} {K T : X.Tpl j I E}
      (hc : (X.space j I).Caps m K T) (hm : GoodRank m)
      {A : M.Obj} {s : (P.cube I E.lim).Subquot A}
      (hk : O.embed j K = s.pull ⊥) (ht : O.embed j T = s.pull ⊤)
      {q : QHerm I} {D W}
      (ag : (Carrier.Seat.mk E.lim s q).Agrees π D W)
      (bx : BoxField e.a D W) :
    DualVariation e.a D W (generalized m - m 0 • contract e.a q)

namespace Outer.Film
export Variation (dual)
end Outer.Film

end OAI.NumberTheory.BSD.C10

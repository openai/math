module

public import OAI.NumberTheory.BSD.C07.Horiz.Plain
public import OAI.NumberTheory.BSD.C12.BLex.Linear
public import OAI.NumberTheory.BSD.Central.Arith.Defs

/-!
# Linearity on arithmetic systems

It will suffice to test scalar agreement at valid widths, where
the action is literal by `pluck`. Constant multipliers act in
raw coordinates by scalar matrices; the arithmetic system
specifies their image.
-/

public section

namespace OAI.NumberTheory.BSD.Horiz

open RankCircuits.EC

class PlainLinear : Prop where
  plain_isLinear (S : ArithSys) (E : Geo) {J : Scope} (h : UniformDiv J) :
    (plain S.coord E J).IsLinear S.k

export PlainLinear (plain_isLinear)

end OAI.NumberTheory.BSD.Horiz

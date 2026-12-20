module

public import OAI.NumberTheory.BSD.C06.Match.Site
public import OAI.NumberTheory.BSD.C06.Match.Pair

public section

namespace OAI.NumberTheory.BSD.C06.Match
open AC

class Api : Prop where
  reflects (S : Site) (p : Pair S.A) (h : p.Scales) :
    ∃ f : S.Ext, Nonempty (p.Reflection f.F.toMap)

end OAI.NumberTheory.BSD.C06.Match

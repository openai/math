module

public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C13.Light.Defs
public import OAI.NumberTheory.BSD.C13.Mixed.Leading

public section

namespace OAI.NumberTheory.BSD.C13
open RankCircuits.EC (Geo)

class MixedAPI : Prop where
  /-- Leading term in scaling unrestricted variables. -/
  hasLeading {E : Geo} {J : Scope} {A : AC}
      {S : Split J} {F : BLex (widthChart E J) A}
      (L : Light S F) (good : ∀ W, S.pos W → F.gen.Good W) (X : F.RCut) :
    S.HasLeading X.degree
  /-- Semidefinite difference for nested cuts. -/
  leading_nested {E : Geo} {J : Scope} {A : AC}
      {S : Split J} {F : BLex (widthChart E J) A}
      (L : Light S F) (good : ∀ W, S.pos W → F.gen.Good W)
      {X Y : F.RCut} (h : X ≤ Y) {x} (hx : S.pos x) (hu : S.uu x = 0) :
    S.leading Y.degree x ≤ S.leading X.degree x
  /-- Square affinity and second difference for a flat cut.
  Flatness only needed generic, on open marker tail. -/
  hasFlatLeading {E : Geo} {J : Scope} {A : AC}
      {S : Split J} {F : BLex (widthChart E J) A}
      (L : Light S F) (good : ∀ W, S.pos W → F.gen.Good W)
      (X : F.RCut) {T} (flat : ∀ W, S.pos W → S.inTail T W → X.Good W) :
    S.HasFlatLeading T X.degree

end OAI.NumberTheory.BSD.C13

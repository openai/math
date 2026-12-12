module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PureDescent
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProperGrowth
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LogAtlas
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Compactify

/-!
# Pure descent theorem
-/

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

/-- Pure descent. -/
public theorem pureDescent : PureDescent where
  main V br := by
    obtain ⟨P⟩ := br.beacon
    obtain ⟨_,cm,m⟩ := P.descend
    obtain ⟨C,_,r⟩ := SNCModel.qcompactify V
    have g : C.AlgebraicSNCModel := ⟨r,cm,br⟩
    exact ⟨_,cm,g.atlas P,g.forms P m⟩

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

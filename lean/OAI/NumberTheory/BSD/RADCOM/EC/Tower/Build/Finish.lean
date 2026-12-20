module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Core
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.FullBridge
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Laws

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

public theorem existence [CubeLaw] [UnaryCover] [Curve.WidthRank] :
    Tower.Existence := by
  constructor
  intro E
  obtain ⟨T,hE,c,s⟩ := Raw.exists_seeds E
  have hl : T.Levels := levels
  have : T.BasicLaws := basic
  exact ⟨T,hE,laws,hl,full_bridge⟩

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction

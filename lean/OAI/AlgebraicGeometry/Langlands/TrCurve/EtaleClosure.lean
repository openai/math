module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.LynFormula
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockGF
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ribbon
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
import OAI.AlgebraicGeometry.Langlands.TrCurve.Line

/-! Trace input for Upper. -/

public section

namespace OAI.AlgebraicGeometry.Langlands.TrCurve

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

theorem lynFormula [ProperBC] [ProperAdic] [LynFacts] [LynBeam] [Concrete]
    [CoverCompactAPI] [CarouselTheory] [RibbonTheorem] [ClockLefschetz] :
    Upper.LynFormula := by
  constructor
  intro s ℓ _ ne A good f
  exact line_trace (k:=s.k) ne s.pos.ne' (cardGF _ _ _ s.pos.ne') s.x_fixed A good f

end OAI.AlgebraicGeometry.Langlands.TrCurve

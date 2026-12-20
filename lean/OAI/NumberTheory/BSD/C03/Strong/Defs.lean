module

public import OAI.NumberTheory.BSD.C03.Strong.Monoidal
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

/-!
# Strong extension
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

/-- Preservation of pressures (penalized calls). -/
class Map.PresTilt {A A' : AC} (F : Map A A') : Prop where
  pressure {X : A.Bundle} {x : A'.Bundle} (l : F.Link X x) (t : ℝ) (p : Penalty X.Cut) :
    x.D.pressure t (p.push l.fiber.cut) = X.D.pressure t p

theorem Map.Link.pressure {A A' : AC} {F : Map A A'} [F.PresTilt]
    {X : A.Bundle} {x : A'.Bundle} (l : F.Link X x) (t : ℝ) (p : Penalty X.Cut) :
    x.D.pressure t (p.push l.fiber.cut) = X.D.pressure t p :=
  PresTilt.pressure l t p

/-- Exact tensor map preserving bundles, generic rank, degrees, and all
penalized calls. For marked-place compatibility use `Map.PlaceLink`
and `Map.BarePlaceLink` separately. -/
structure Strong (A A' : AC) [A.Tensor] [A'.Tensor] extends Map A A' where
  [monoidal : toMap.Monoidal]
  [volG : toMap.G.Vol]
  [presDegree : toMap.PresDegree]
  [presTilt : toMap.PresTilt]

attribute [instance] Strong.monoidal Strong.volG Strong.presDegree Strong.presTilt

end OAI.NumberTheory.BSD.AC

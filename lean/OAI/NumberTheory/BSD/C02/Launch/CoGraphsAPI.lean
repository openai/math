module

public import OAI.NumberTheory.BSD.Cat.Opp.Stage
public import OAI.NumberTheory.BSD.C02.Launch.CoGraphs
public import OAI.NumberTheory.BSD.C02.Launch.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G

class CoGraphsAPI : Prop where
  make (F : NF) {A : AC} [A.Tensor] [A.G.Rational]
      {S : Stage F.wt} [Windowed S.toBare] {Λ : ℝ}
      (L : Launch S.rev Λ A) (h : HasGraphs F Set.univ S) :
    Nonempty (CoGraphs F L.place)

end OAI.NumberTheory.BSD.C02

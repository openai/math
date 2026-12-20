module

public import OAI.NumberTheory.BSD.C02.Launch.CoGraphs
public import OAI.NumberTheory.BSD.C03.Coord.Defs

public section

namespace OAI.NumberTheory.BSD.C02.CoGraphs

class CoordAPI : Prop where
  exists_coord {F : NF} {A : AC} [A.Tensor] {v : F.Pl → A.Place} (c : CoGraphs F v) :
    ∃ d : A.Coord F.field, d.U = c.U ∧
      ∀ (p : F.Pl) (t : ℝ), t ≤ 0 →
        d.line (t • (Spot.finite (F := F.field) p.2).budget le_rfl) ≤ (v p).line t

export CoordAPI (exists_coord)

end OAI.NumberTheory.BSD.C02.CoGraphs

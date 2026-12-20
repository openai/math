module

public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Transfer
public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C03.Strong.Tens
import OAI.NumberTheory.BSD.Cat.Grid.NCutLink

/-! # Arithmetic transport for horizontal cylinders -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.ArithSys.Ext
open RankCircuits RankCircuits.EC ShaFiniteness Stage Horiz C07

variable {S T : ArithSys} (e : S.Ext T) {η : Type} [Finite η]

/-- Tensor of the coordinate links for independent horizontal variables. -/
abbrev horizLink (c : η → ℚ) :
    e.F.Link (horizObj S.coord c) (horizObj T.coord c) :=
  .tensor (fun i => e.coord (unarySpace (c i)))

/-- Transport horizontal cylinder packets. -/
theorem rel_horizPkt [PktAPI] {E : Geo} {c : η → ℚ} (i : η)
    (hw : 0 < c i) {P : Pt} (hP : P ∈ Algebraic E) (r : ℝ) :
    (e.horizLink c).fiber.relCut
      (horizPkt S.coord E c i P r).ofDual (horizPkt T.coord E c i P r).ofDual :=
  AddFun.Link.rel_cyl (fun j => (e.coord (unarySpace (c j))).fiber) i
    (e.relCut_pkt hw hP r)

end OAI.NumberTheory.BSD.ArithSys.Ext

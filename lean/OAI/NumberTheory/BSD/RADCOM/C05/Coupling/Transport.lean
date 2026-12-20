module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym

/-!
# Transport of worlds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

def World.transport {T : Tower} {C D : Sheet} (W : World T C) (F : C.Map D) :
    World T D :=
  ⟨W.toPadGrid.map F, W.k, W.pool⟩

class WorldTransport : Prop where
  good {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
      [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      {D : Sheet} [D.Length] [D.Ranked] [D.Ab] [D.Tensor]
      [D.Rectangle] [D.ProductLength] [D.Biexact] [D.Linear KB] [D.Compatible KB]
      (W : World T C) [W.Good]
      (F : C.Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.StrictAdd]
      [F.Sym] [F.StrictMul] [F.Linear KB]
      (hi : Function.Injective F.ob) :
      (W.transport F).Good

end OAI.NumberTheory.BSD.RADCOM.C05

module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Price
public import OAI.NumberTheory.Langlands.BlochKato.Views
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Free
public import OAI.NumberTheory.Langlands.BlochKato.Dye
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs

/-!
# Workshop engine

Surface Stage Engine from workshop kit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  (K : Kit F)

/-- Workshop engine. -/
@[instance_reducible]
def engine : Engine B where
  X := K.X
  free := K.free
  remote := K.remote
  rel := K.rel
  axis := K.axis
  ray := K.ray
  H := K.H
  J := K.J
  pay := K.pay
  w := K.w
  dark := K.dark

end OAI.NumberTheory.Langlands.BlochKato.Kit

module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EILimitDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

public section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Energy

class MatrixLimitService : Prop where
  vRelax {ι : Type*} {u : Ultrafilter ι} [FreeUl u]
      {B : Blocks} {v : Dims B}
      {L : ι → Type 1} [∀ i, RankLat (L i)]
      {M : Type 1} [RankLat M] (C : RankCone u L M)
      {d : ∀ i, Deg (L i) (Form v)} {e E} :
    EINet u d e E → ∃ D, VRelax u C.Rep d D

end OAI.NumberTheory.BSD.RADCOM.Deg

module

public import OAI.NumberTheory.BSD.RADCOM.C12.BasisStage
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bake

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.BasisStage
open Coh Diag Sheet

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Strict] {f : W.Strong V} {L : Joint U V D}
  {G : QGroup} {Φ : CoreAction W G}

variable {T : Tower} {a : ℕ} {I : Type} [Fintype I]

structure Valid [D.C.Linear KB] (c : BasisStage T D a I (ZSeq G ι))
    (M : Rig f L Φ) : Prop where
  good : c.Good (fun z => (z.lim U).s)
  bake_hor (i q) : BakeH f L (c.F i (.hor q))
  bake_vert (i q) : BakeV M (fun z => c.F i (.vert q z))

end OAI.NumberTheory.BSD.RADCOM.C12.BasisStage

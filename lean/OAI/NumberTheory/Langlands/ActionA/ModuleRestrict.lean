module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
import OAI.NumberTheory.Langlands.AcBasic

/-! # Restriction of an action to a coefficient source -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A B C D : Ac} [Tensor A] [Tensor B]

/-- Restriction along a tensor functor. -/
@[instance_reducible] def restrict (S : ActionA C B) (i : TFun A B) : ActionA C A where
  toBiAF := S.pre (AF.id C) i
  assoc X a b :=
    (S.assoc X (i a) (i b)).trans (S.iso (IsoA.refl X) (i.mul a b))
  unit X :=
    (S.iso (IsoA.refl X) i.unit.symm).trans (S.unit X)
  assoc_nat f g h := by
    dsimp only [BiAF.pre, AF.id, IsoA.trans, IsoA.refl, BiAF.iso]
    rw [← Mor.seq_assoc, S.assoc_nat, Mor.seq_assoc, Mor.seq_assoc, ← S.map_seq,
      ← S.map_seq, Mor.aid_seq, Mor.seq_aid, i.mul_nat]
  unit_nat f := by
    dsimp only [BiAF.pre, AF.id, IsoA.trans, IsoA.symm, IsoA.refl, BiAF.iso]
    rw [i.map_aid, Mor.seq_assoc, ← S.unit_nat, ← Mor.seq_assoc, ← Mor.seq_assoc,
      ← S.map_seq, ← S.map_seq, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq, Mor.aid_seq]


variable {S : ActionA C B} {T : ActionA D B}

@[instance_reducible] def ModFun.restrict (F : ModFun S T) (i : TFun A B) :
    ModFun (S.restrict i) (T.restrict i) where
  toAF := F.toAF
  move X a := F.move X (i a)
  natural f g := F.natural f (i.map g)
  assoc X a b := by
    dsimp only [ActionA.restrict, BiAF.pre, AF.id, IsoA.trans, IsoA.refl, BiAF.iso]
    rw [i.map_aid, F.map_seq, ← Mor.seq_assoc _ (F.map _), ← Mor.seq_assoc, F.assoc,
      Mor.seq_assoc, Mor.seq_assoc]
    have h := F.natural (aid X) (i.mul a b).hom
    rw [F.map_aid] at h
    rw [h]
  unit X := by
    dsimp only [ActionA.restrict, BiAF.pre, AF.id, IsoA.trans, IsoA.symm, IsoA.refl, BiAF.iso]
    have h := F.natural (aid X) i.unit.inv
    rw [F.map_aid] at h
    rw [F.map_seq, ← Mor.seq_assoc, ← h, Mor.seq_assoc, F.unit]

end OAI.NumberTheory.Langlands.ActionA


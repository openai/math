module

public import OAI.NumberTheory.Langlands.ActionA.Functor
public import OAI.NumberTheory.Langlands.ATBasic

/-! # Operations with module natural transformations -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA.ModTrans

open scoped Ac

variable {A B C D E H : Ac} [Tensor A]
  {R : ActionA B A} {S : ActionA C A} {T : ActionA D A} {U : ActionA E A} {V : ActionA H A}
  {F G G' : ModFun S T}

def id (F : ModFun S T) : ModTrans F F where
  toAT := AT.id _
  natural_move := by intro X a; simp [AT.id]

def seq (t : ModTrans F G) (v : ModTrans G G') : ModTrans F G' where
  toAT := t.toAT.seq v.toAT
  natural_move X a := by
    have e := T.map_seq (t.app X) (v.app X) (aid a) (aid a)
    rw [Mor.aid_seq] at e
    dsimp only [AT.seq]
    rw [e, Mor.seq_assoc, v.natural_move, ← Mor.seq_assoc, t.natural_move, Mor.seq_assoc]

def pre (P : ModFun R S) (t : ModTrans F G) : ModTrans (P.seq F) (P.seq G) where
  toAT := t.toAT.pre P.toAF
  natural_move X a := by
    dsimp only [AT.pre, ModFun.seq, AF.seq_obj, IsoA.trans_hom, AF.iso]
    rw [← Mor.seq_assoc, t.natural_move, Mor.seq_assoc, ← t.natural, Mor.seq_assoc]

def post (t : ModTrans F G) (Q : ModFun T U) : ModTrans (F.seq Q) (G.seq Q) where
  toAT := t.toAT.post Q.toAF
  natural_move X a := by
    dsimp only [AT.post, ModFun.seq, AF.seq_obj, IsoA.trans_hom, AF.iso]
    rw [← Mor.seq_assoc, Q.natural, Mor.seq_assoc, ← Q.map_seq, t.natural_move, Q.map_seq,
        Mor.seq_assoc]

theorem symm_map (e : AI F.toAF G.toAF) (h : IsModuleMap F G e.hom) :
    IsModuleMap G F e.inv := by
  intro X a
  change T.map (e.app X).inv _ ≫ₐ _ = _ ≫ₐ (e.app _).inv
  rw [← (e.app (S X a)).seq_hom_eq_iff]
  have eh : _ = _ ≫ₐ (e.app (S X a)).hom := h X a
  change T.map (e.app X).hom _ ≫ₐ _ = _ at eh
  rw [Mor.seq_assoc, ← eh, ← Mor.seq_assoc, ← T.map_seq,
      (e.app X).inv_hom, Mor.aid_seq, T.map_aid, Mor.aid_seq]

noncomputable def invert (t : ModTrans F G) (h : ∀ X, (t.app X).IsIso) :
    ModTrans G F where
  toAT := (t.toAT.iso h).inv
  natural_move := symm_map (t.toAT.iso h) t.natural_move

theorem invert_seq (t : ModTrans F G) (h : ∀ X, (t.app X).IsIso) (X) :
    (t.invert h).app X ≫ₐ t.app X = aid _ :=
  ((t.toAT.iso h).app X).inv_hom

theorem seq_invert (t : ModTrans F G) (h : ∀ X, (t.app X).IsIso) (X) :
    t.app X ≫ₐ (t.invert h).app X = aid _ :=
  ((t.toAT.iso h).app X).hom_inv


theorem _root_.OAI.NumberTheory.Langlands.ActionA.ModFun.seq_assoc_hom
    (P : ModFun R S) (F : ModFun S T) (Q : ModFun T U) (X a) :
    (((P.seq F).seq Q).move X a).hom =
      ((P.seq (F.seq Q)).move X a).hom := by
  change (Q.move (F (P X)) a).hom ≫ₐ Q.map
      ((F.move (P X) a).hom ≫ₐ F.map (P.move X a).hom) =
    ((Q.move (F (P X)) a).hom ≫ₐ Q.map (F.move (P X) a).hom) ≫ₐ
      Q.map (F.map (P.move X a).hom)
  rw [Q.map_seq, Mor.seq_assoc]

def postBoth {P : ModFun R S} {P' : ModFun R V} {F' : ModFun V T}
    (t : ModTrans (P.seq F) (P'.seq F')) (Q : ModFun T U) :
    ModTrans (P.seq (F.seq Q)) (P'.seq (F'.seq Q)) where
  toAT := (t.post Q).toAT
  natural_move X a := by
    rw [← P.seq_assoc_hom, ← P'.seq_assoc_hom]
    exact (t.post Q).natural_move X a

@[simp] theorem postBoth_app {P : ModFun R S} {P' : ModFun R V} {F' : ModFun V T}
    (t : ModTrans (P.seq F) (P'.seq F')) (Q : ModFun T U) (X) :
    (t.postBoth Q).app X = Q.map (t.app X) := rfl

end OAI.NumberTheory.Langlands.ActionA.ModTrans


module

public import OAI.NumberTheory.Langlands.TensorInsert
import OAI.NumberTheory.Langlands.CylAction.Valid.InsertLaws
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Position insertion for active endomorphisms. -/

public section

namespace OAI.NumberTheory.Langlands.Active

open scoped Ac

variable {C D : Ac} [Tensor C] {F : AF C D} (A : Active F)

/-- Characterize transport by intertwining. -/
theorem action_map_eq {U V : C} (i : IsoA U V)
    (a : Mor (F U) (F U)) (b : Mor (F V) (F V)) :
    A.action.map i a = b ↔ a ≫ₐ F.map i.hom = F.map i.hom ≫ₐ b :=
  -- cancel i
  Iff.trans eq_comm ((F.iso i).hom_seq_eq_iff.symm.trans eq_comm)

theorem action_map_seq {U V : C} (i : IsoA U V) (a b : Mor (F U) (F U)) :
    A.action.map i (a ≫ₐ b) = A.action.map i a ≫ₐ A.action.map i b := by
  have u := (A.action_map_eq i a _).mp rfl
  have v := (A.action_map_eq i b _).mp rfl
  rw [A.action_map_eq, Mor.seq_assoc, v, raₐ% u]

theorem valid : A.action.Valid where
  refl a := by rw [action_map_eq, IsoA.refl_hom, F.map_aid, Mor.seq_aid, Mor.aid_seq]
  trans i j a := by
    change F.map (i.trans j).inv ≫ₐ a ≫ₐ F.map (i.trans j).hom =
      F.map j.inv ≫ₐ (F.map i.inv ≫ₐ a ≫ₐ F.map i.hom) ≫ₐ F.map j.hom
    rw [IsoA.trans_inv, IsoA.trans_hom]
    simp
  natural {X X' Y Y'} i j a := by
    have u := (A.action_map_eq i a _).mp rfl
    rw [action_map_eq]
    change A.wr a Y ≫ₐ F.map (i.tensor j).hom =
      F.map (i.tensor j).hom ≫ₐ A.wr (A.action.map i a) Y'
    rw [IsoA.tensor_hom, ← wl_seq_wr, F.map_seq,
      raₐ% A.wr_natural, ← A.wr_passive, ← A.wr_seq, u, A.wr_seq, Mor.seq_assoc]
  assoc a Y Z := (A.action_map_eq ..).mpr (A.wr_assoc a Y Z)
  unit a := (A.action_map_eq ..).mpr (A.wr_unit a)

variable {α β : Type*} {X Y Z : Ctx α}

local notation "E(" X "," L ")" => Mor (F (Ctx.eval X L)) (F (Ctx.eval X L))

theorem insert_eq {e : X.Emb Y} (s : e.Split) (L : α → C) (a : E(X,L)) :
    A.insert e L a =
    F.map (s.iso.coh L).inv ≫ₐ A.wr a (s.rest.eval L) ≫ₐ F.map (s.iso.coh L).hom :=
  A.valid.insert_eq s L a

theorem insert_inl (X Y : Ctx α) (L : α → C) (a : E(X,L)) :
    A.insert (.inl X Y) L a = A.wr a (Y.eval L) :=
  A.valid.insert_inl X Y L a

theorem insert_inr (X Y : Ctx α) (L : α → C) (a : E(Y,L)) :
    A.insert (.inr X Y) L a = A.wl (X.eval L) a := by
  exact (A.valid.insert_inr X Y L a).trans <|
    (A.action_map_eq ..).mpr (A.wr_braid a (X.eval L))

theorem insert_iso (e : X.Iso Y) (L : α → C) (a : E(X,L)) :
    A.insert e.emb L a = F.map (e.coh L).inv ≫ₐ a ≫ₐ F.map (e.coh L).hom :=
  A.valid.insert_iso e L a

theorem insert_refl (X : Ctx α) (L : α → C) (a : E(X,L)) :
    A.insert (.refl X) L a = a :=
  A.valid.insert_refl X L a

theorem insert_trans (e : X.Emb Y) (f : Y.Emb Z) (L : α → C) (a : E(X,L)) :
    A.insert (e.trans f) L a = A.insert f L (A.insert e L a) :=
  A.valid.insert_trans e f L a

theorem insert_relabel (e : X.Emb Y) (f : α → β) (L : β → C)
    (a : E(X.relabel f,L)) :
    A.insert (e.relabel f) L a = A.insert e (fun x => L (f x)) a :=
  A.valid.insert_relabel e f L a

variable (e : X.Emb Y) (L : α → C)

@[simp] theorem insert_aid : A.insert e L (aid _) = aid _ := by
  rw [A.insert_eq e.split, A.wr_aid, Mor.aid_seq, ← F.map_seq, IsoA.inv_hom, F.map_aid]

theorem insert_seq (a b : E(X,L)) :
    A.insert e L (a ≫ₐ b) = A.insert e L a ≫ₐ A.insert e L b := by
  rw [A.insert_eq e.split, A.wr_seq]
  exact A.action_map_seq (e.split.iso.coh L) (A.wr a (e.split.rest.eval L))
    (A.wr b (e.split.rest.eval L))

theorem insert_add (a b : E(X,L)) :
    A.insert e L (a + b) = A.insert e L a + A.insert e L b := by
  rw [A.insert_eq e.split, A.wr_add, Mor.add_seq, Mor.seq_add]
  rfl

@[simp] theorem insert_zero : A.insert e L 0 = 0 := by
  rw [A.insert_eq e.split, A.wr_zero, Mor.zero_seq, Mor.seq_zero]

theorem insert_join (f : Z.Emb Y) (h : e.Disjoint f) (a : E(X,L)) (b : E(Z,L)) :
    A.insert (e.join f h) L (A.map a b) =
      A.insert e L a ≫ₐ A.insert f L b := by
  rw [map, ← A.insert_inl X Z L, ← A.insert_inr X Z L, A.insert_seq,
    ← A.insert_trans, ← A.insert_trans]
  rfl

variable {A e L}

theorem Commute.insert_left {a : E(X,L)} {U V : C} {b : Mor (F U) (F V)}
    (c : A.Commute a b) (e : X.Emb Y) :
    A.Commute (A.insert e L a) b := by
  rw [A.insert_eq e.split]
  exact (Commute.passive_left ..).seq_left ((c.wr_left _).seq_left (Commute.passive_left ..))

theorem Commute.insert_right {a : E(X,L)} {U V : C} {b : Mor (F U) (F V)}
    (c : A.Commute b a) (e : X.Emb Y) :
    A.Commute b (A.insert e L a) :=
  (c.symm.insert_left e).symm

theorem Commute.insert_disjoint {a : E(X,L)} {b : E(Z,L)}
    (c : A.Commute a b) {f : Z.Emb Y} (h : e.Disjoint f) :
    A.insert e L a ≫ₐ A.insert f L b = A.insert f L b ≫ₐ A.insert e L a := by
  rw [← A.insert_join _ _ _ h, c.map_eq]
  rw [← A.insert_inl X Z L, ← A.insert_inr X Z L, A.insert_seq,
    ← A.insert_trans, ← A.insert_trans]
  rfl

end OAI.NumberTheory.Langlands.Active

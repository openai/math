module

public import OAI.NumberTheory.Langlands.TensorInsert
public import OAI.NumberTheory.Langlands.Ctx.SplitMore
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.Ctx.Iso.IsoTrivial

/-! Functoriality of insertion in any cylinder action. -/

public section

namespace OAI.NumberTheory.Langlands.CylAction.Valid

open scoped Ac
open Ctx Ctx.Iso

variable {C : Ac} [Tensor C] {P : C → Type*} {A : CylAction P}
variable {α β : Type*} {X Y Z : Ctx α}
variable (h : A.Valid)

include h

/-- Insertion via any splitting. -/
theorem insert_eq {e : X.Emb Y} (s : e.Split) (L : α → C) (a : P (X.eval L)) :
    A.insert e L a =
      A.map (s.iso.coh L) (A.cyl (s.rest.eval L) a) := by
  obtain ⟨f, hf⟩ := e.split.compare s
  rw [insert, hf, coh_trans, coh_pair, coh_refl, h.trans, h.natural, h.refl]

theorem insert_inl (X Y : Ctx α) (L : α → C) (a : P (X.eval L)) :
    A.insert (.inl X Y) L a = A.cyl (Y.eval L) a := by
  rw [h.insert_eq (e := .inl X Y) ⟨Y, .refl _, fun _ => rfl⟩]
  rw [coh_refl, h.refl]

theorem insert_inr (X Y : Ctx α) (L : α → C) (a : P (Y.eval L)) :
    A.insert (.inr X Y) L a =
      A.map (tBraid _ _) (A.cyl (X.eval L) a) := by
  rw [h.insert_eq (e := .inr X Y) ⟨X, .braid .., fun _ => rfl⟩, coh_braid]

theorem insert_iso (e : X.Iso Y) (L : α → C) (a : P (X.eval L)) :
    A.insert e.emb L a = A.map (e.coh L) a := by
  rw [h.insert_eq (e := e.emb) ⟨.one, (runit _).trans e, fun _ => rfl⟩,
    coh_trans, coh_runit, h.trans, h.unit]

theorem insert_refl (X : Ctx α) (L : α → C) (a : P (X.eval L)) :
    A.insert (.refl X) L a = a := by
  change A.insert (Iso.refl X).emb _ _ = _
  rw [h.insert_iso, coh_refl, h.refl]

theorem insert_trans (e : X.Emb Y) (f : Y.Emb Z) (L : α → C) (a : P (X.eval L)) :
    A.insert (e.trans f) L a = A.insert f L (A.insert e L a) := by
  let s := e.split
  let t := f.split
  have hu :
      ((Iso.assoc X s.rest t.rest).trans (s.trans t).iso) =
      (s.iso.pair (.refl _)).trans t.iso := by
    unfold Emb.Split.trans
    rw [← Iso.trans_assoc, Iso.trans_symm, Iso.refl_trans]
  rw [h.insert_eq (s.trans t), h.insert_eq s, h.insert_eq t]
  rw [← h.assoc a (s.rest.eval L) (t.rest.eval L),
      ← coh_assoc L X s.rest t.rest, ← h.trans, ← coh_trans, hu,
      coh_trans, coh_pair, coh_refl, h.trans, h.natural]

theorem insert_relabel (e : X.Emb Y) (f : α → β) (L : β → C)
    (a : P ((X.relabel f).eval L)) :
    A.insert (e.relabel f) L a = A.insert e (fun x => L (f x)) a := by
  induction e using Emb.induction with
  | inl X Y =>
    change A.insert ((Emb.inl _ _).trans (relabelPair X Y f).emb) L a = _
    rw [h.insert_trans, h.insert_iso, coh_relabelPair, h.refl, h.insert_inl, h.insert_inl]
  | iso e =>
    change A.insert (e.relabel f).emb L a = _
    rw [h.insert_iso, coh_relabel, h.insert_iso]
  | trans e g p q =>
    change A.insert ((e.relabel f).trans (g.relabel f)) L a = _
    rw [h.insert_trans, p, q, h.insert_trans]

end OAI.NumberTheory.Langlands.CylAction.Valid

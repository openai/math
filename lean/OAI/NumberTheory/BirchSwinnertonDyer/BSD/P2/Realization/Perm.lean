module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Transport

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Permuting axes and rectangles

On label groups, the permutation action respects box operations.
See also ArchAction (for the real component).
-/

namespace BSD.P2.Realization
open Probe Box P3

variable (R : Realization)
variable (g : R.Γ) (M : ModuleCat ℤ) (D : R.Rect)

@[instance_reducible]
def labelIso : (R.ρUp g).Iso ((R.label D).obj M)
    ((R.label (reindex (g none) D)).obj M) :=
  (R.symmUp_maps_q g).groupIso (R.symmUp_maps_rect g D) M

lemma sub_labels (M : Type) [AddCommGroup M] (D : R.Rect) :
    ((R.upAction M).act g).sub (R.labels D M) = R.labels (reindex (g none) D) M :=
  (R.symmUp_maps_q g).sub_group (R.symmUp_maps_rect g D) M

lemma conj_embed :
    (R.labelIso g M D).conj ((R.upAction M).act g) (R.embed D M) =
      R.embed (reindex (g none) D) M :=
  (R.symmUp_maps_q g).conj_arrow (R.symmUp_maps_rect g D)

lemma conj_label_map {M N : ModuleCat ℤ} (f : M ⟶ N) :
    (R.labelIso g M D).conj (R.labelIso g N D) ((R.label D).map f) =
      (R.label (reindex (g none) D)).map f :=
  (R.symmUp_maps_q g).conj_groupMap (R.symmUp_maps_rect g D) _

variable {D} {E : R.Rect} {u : Route ℝ Pole}

lemma conj_labelDiagram_map (f : D ⟶ E) :
    (R.labelIso g M D).conj (R.labelIso g M E) ((R.labelDiagram M).map f) =
      (rename (g none) (R.labelDiagram M)).map f :=
  (R.symmUp_maps_q g).conj_ofLE (R.symmUp_maps_rect g D) (R.symmUp_maps_rect g E)
    (R.field_mono f.le)

lemma conj_label_eval (h : u.Valid D E) :
    (R.labelIso g M D).conj (R.labelIso g M E) (h.eval (R.labelDiagram M)) =
      (h.reindex (g none)).eval (R.labelDiagram M) := by
  let τ : R.labelDiagram M ⟶ rename (g none) (R.labelDiagram M) ⋙ (R.ρUp g).pull :=
    { app := fun T => (R.labelIso g M T).iso.hom
      naturality := fun _ _ f =>
        ((Relabel.Iso.conj_eq_iff ..).mp (R.conj_labelDiagram_map g M f)).symm }
  rw [Relabel.Iso.conj_eq_iff, ← h.eval_rename (g none) (R.labelDiagram M)]
  erw [h.map_eval (rename (g none) (R.labelDiagram M)) (R.ρUp g).pull]
  exact (h.natural τ).symm

@[instance_reducible]
def coeffAction : Relabel.Action R.ρUp (R.coeff.obj M) :=
  (R.upAction M).restrict fun g => R.sub_labels g M base

-- At the base, `R.labelIso g M base` and `(R.coeffAction M).act g` are
-- definitionally equal (via `reindex_base`, may need default transparency).

lemma conj_coeff_embed :
    ((R.coeffAction M).act g).conj ((R.upAction M).act g) (R.embed base M) =
      R.embed base M :=
  R.conj_embed g M base

lemma conj_coeff_map {M N : ModuleCat ℤ} (f : M ⟶ N) :
    ((R.coeffAction M).act g).conj ((R.coeffAction N).act g) (R.coeff.map f) =
      R.coeff.map f :=
  R.conj_label_map g base f

lemma conj_eval_embed (h : u.Valid base D) :
    ((R.coeffAction M).act g).conj ((R.upAction M).act g)
        (h.eval (R.labelDiagram M) ≫ R.embed D M) =
      (show Valid (reindex (g none) u) base (reindex (g none) D) from h.reindex (g none)).eval
        (R.labelDiagram M) ≫ R.embed (reindex (g none) D) M := by
  rw [Relabel.Iso.conj_comp _ (R.labelIso g M D), R.conj_embed]
  congr 1; exact R.conj_label_eval g M h

lemma conj_eval_embed_fixed (h : u.Valid base D)
    (hu : ∀ i ∈ u.live, g none i = i)
    (hD : ∀ i ∈ D.live, g none i = i) :
    ((R.coeffAction M).act g).conj ((R.upAction M).act g)
        (h.eval (R.labelDiagram M) ≫ R.embed D M) = h.eval (R.labelDiagram M) ≫ R.embed D M := by
  rw [R.conj_eval_embed]
  let fn (D : R.Rect) (u : Route ℝ Pole) (h : u.Valid base D) :=
    h.eval (R.labelDiagram M) ≫ R.embed D M
  change fn _ _ _ = fn _ _ _
  congr 1
  · exact reindex_eq (e' := Equiv.refl _) _ _ (fun i hi => hD i hi)
  · exact reindex_eq (e' := Equiv.refl _) _ _ (fun i hi => hu i hi)

abbrev modAction (m : ℕ) : Relabel.Action R.ρUp (R.Wmod m) :=
  R.coeffAction (CoeffMod.cyc m)

lemma conj_trans {m n : ℕ} (h : m ∣ n) :
    ((R.modAction n).act g).conj ((R.modAction m).act g) (R.trans h) = R.trans h :=
  R.conj_coeff_map g _

lemma conj_times (k m : ℕ) :
    ((R.modAction m).act g).conj ((R.modAction (k*m)).act g) (R.times k m) = R.times k m :=
  R.conj_coeff_map g _

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer

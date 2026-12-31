module

public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic

import OAI.NumberTheory.Langlands.AG.AffineChart
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.Positive
import OAI.NumberTheory.Langlands.AG.QuasiCompact

/-!
# Projective embeddings of Grassmannians
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {X Y : Space k}

lemma QC.IsFinite.extPower {M : QC X} (h : M.IsFinite) (r : ℕ) :
    (M.exterior r).IsFinite := by
  intro A x
  have := h x
  rw [exterior_obj]
  exact inferInstanceAs (Module.Finite A (⋀[A]^r (M.obj x)))

variable [Grass.API]

lemma proper_projSpace (X : Space k) (ι : Type) [Finite ι] :
    Proper (ProjSpace.π X ι) :=
  Grass.proper_π (by intro A x; rw [free_obj]; infer_instance) 1

namespace ProjSpace

lemma ample_O1 (hx : IsAffine X) (ι : Type) [Finite ι] : Ample (O1 X ι) := by
  have := hx.scheme
  let h := (proper_projSpace X ι).finiteType
  refine Pic.isAmple_cls.mp ⟨h.locallyFiniteType.representable.scheme,
    (h.quasiCompact.isQuasiCompact hx.isQuasiCompact).compact, fun p => ?_⟩
  obtain ⟨i, hi⟩ := cover_chart X p
  rw [range_ptMap_chart] at hi
  exact ⟨_, (Pic.cut_cls.mpr ⟨coord X i, rfl⟩).pCut, hi,
    Sec.isOpen_nonvanishing _ (O1 _ _).isLine.isBundle, (affine_coord X i).isAffine hx⟩

end ProjSpace

variable [AmpleAPI]

omit [Grass.API] in
lemma RelAmple.of_spec_squares {L : Line X} {f : X ⟶ Y}
    (h : ∀ ⦃A⦄ (a : Spec A ⟶ Y), ∃ (V : Space k) (b : V ⟶ X) (c : V ⟶ Spec A),
      IsPullback b c f a ∧ Ample (L.pull b)) :
    RelAmple f L := by
  rintro W Z i g j sq ⟨A, ⟨e⟩⟩
  obtain ⟨V, b, c, s, ha⟩ := h (e.hom ≫ j)
  have t : IsPullback (𝟙 W) (g ≫ e.inv) g e.hom :=
    .of_horiz_isIso ⟨by rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]⟩
  have u : IsPullback i (g ≫ e.inv) f (e.hom ≫ j) := t.paste_horiz sq
  rw [← u.isoIsPullback_hom_fst _ _ s]
  exact ha.pull_affine (.of_isIso _)

private lemma ample_projB_spec {A : CommAlgCat.{0} k} {M : QC (Spec A)} (h : M.IsFinite) :
    Ample (ProjB.O1 M) := by
  obtain ⟨n, q, hq⟩ := finite_free_quotient h
  exact ((ProjSpace.ample_O1 (.spec _) (Fin n)).pull_affine
    (Grass.closedImm_pre 1 hq).affine).of_iso (Grass.preIso 1 hq)

variable {M : QC X}

lemma ProjB.relAmple_O1 (h : M.IsFinite) :
    RelAmple (Grass.π M 1) (O1 M) :=
  .of_spec_squares fun _ a =>
    ⟨_, _, _, Grass.isPullback a M 1, ample_projB_spec (h.pull a)⟩

lemma Grass.relAmple_pluckerLine (h : M.IsFinite) (r : ℕ) :
    RelAmple (π M r) (pluckerLine M r) := by
  rw [← plucker_π]
  exact ((ProjB.relAmple_O1 (h.extPower r)).pull
    (closedImm_plucker M r).affine.quasiAffine).of_iso (pluckerIso M r)

lemma Grass.projMap (h : M.IsFinite) (r : ℕ) : ProjMap (π M r) :=
  ⟨proper_π h r, _, relAmple_pluckerLine h r⟩

lemma ProjSpace.relAmple_O1 (X : Space k) (ι : Type) [Finite ι] :
    RelAmple (π X ι) (O1 X ι) :=
  ProjB.relAmple_O1 (by intro A x; rw [free_obj]; infer_instance)

end OAI.NumberTheory.Langlands.AG

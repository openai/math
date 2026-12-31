module

public import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Coordinate nonvanishing is relatively affine
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k]

lemma OpenImm.exists_iso_over {U V X : Space k} {a : U ⟶ X} {b : V ⟶ X}
    (ha : OpenImm a) (hb : OpenImm b) (h : Set.range (ptMap a) = Set.range (ptMap b)) :
    ∃ e : U ≅ V, e.hom ≫ b = a := by
  obtain ⟨f, hf⟩ := hb.exists_lift _ h.le
  obtain ⟨g, hg⟩ := ha.exists_lift _ h.ge
  have := ha.mono
  have := hb.mono
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono a, Category.assoc, hg, hf, Category.id_comp]
  · rw [← cancel_mono b, Category.assoc, hf, hg, Category.id_comp]

lemma affine_projection_affSpace (X : Space k) (ι : Type) : Affine (AffSpace.π X ι) := by
  intro A _ _ _ a sq
  exact IsAffine.of_iso ⟨_, ⟨asIso (AffSpace.ofSpec A ι)⟩⟩
    ((AffSpace.isPullback a ι).isoIsPullback _ _ sq)

lemma ProjSpace.affine_coord (X : Space k) {ι : Type} (i : ι) :
    Affine ((coord X i).away.ι ≫ π _ _) := by
  have h : OpenImm (coord X i).away.ι :=
    openImm_onSet ((coord X i).isOpen_nonvanishing (O1 _ _).isLine.isBundle)
  obtain ⟨e, he⟩ := h.exists_iso_over (openImm_chart X i)
    ((range_ptMap_onSet _).trans (range_ptMap_chart X i).symm)
  rw [← he, Category.assoc, chart_π]
  exact (Affine.of_isIso _).comp (affine_projection_affSpace ..)

end OAI.NumberTheory.Langlands.AG

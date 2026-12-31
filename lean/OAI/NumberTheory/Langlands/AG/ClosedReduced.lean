module

public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc

/-!
# Lifting reduced spaces through immersions
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

lemma ClosedImm.isIso_of_reduced {f : X ⟶ Y} (hf : ClosedImm f)
    (hy : Reduced Y) (hs : Function.Surjective (ptMap f)) : IsIso f := by
  have := hf.mono
  apply hf.affine.representable.relFpqc.isIso
  intro A y
  refine ((mem_red _).mp (hy y)).mono ?_
  rintro _ ψ ⟨B, hB, z, _, φ, e⟩
  obtain ⟨C, i, u, sq⟩ := hf.affine.exists_sq (ofPoint z)
  have hc := (closedImm_spec i).mp (hf.base sq)
  have hs' : Function.Surjective (ptMap (Spec.map i)) := by
    rw [← Set.range_eq_univ, sq.flip.range_ptMap, Set.range_eq_univ.mpr hs]
    rfl
  have hs'' : Function.Surjective (PrimeSpectrum.comap i.hom.toRingHom) := by
    intro p
    obtain ⟨x, hx⟩ := hs' ((ptSpec B).symm p)
    exact ⟨ptSpec C x, show primeMap i _ = _ by rw [← ptSpec_ptMap, hx]; simp⟩

  have hk := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp hs''.denseRange
  rw [nilradical_eq_zero] at hk
  let e' := AlgEquiv.ofBijective i.hom
    ⟨(RingHom.injective_iff_ker_eq_bot i.hom.toRingHom).mpr (bot_unique hk), hc⟩
  have hi : IsIso i := ⟨CommAlgCat.ofHom e'.symm.toAlgHom,
    by ext x; exact e'.symm_apply_apply x, by ext x; exact e'.apply_symm_apply x⟩
  refine ⟨u.app (inv i ≫ φ), (sq.w_app _).trans ?_⟩
  change Y.map (i ≫ inv i ≫ φ) z = _
  rwa [IsIso.hom_inv_id_assoc]

lemma ClosedImm.exists_lift {i : X ⟶ Y} (hi : ClosedImm i)
    (hz : Reduced Z) (g : Z ⟶ Y)
    (hs : Set.range (ptMap g) ⊆ Set.range (ptMap i)) :
    ∃ h, h ≫ i = g := by
  have sq := pb.isPullback i g
  have hh := (hi.base sq).isIso_of_reduced hz (by
    rw [← Set.range_eq_univ, sq.flip.range_ptMap]
    exact Set.preimage_eq_univ_iff.mpr hs)
  exact ⟨inv (pb.snd i g) ≫ pb.fst i g, by rw [Category.assoc, sq.w, IsIso.inv_hom_id_assoc]⟩

lemma Immersion.exists_lift {k' : X ⟶ Y} (h : Immersion k')
    (hz : Reduced Z) (g : Z ⟶ Y)
    (hs : Set.range (ptMap g) ⊆ Set.range (ptMap k')) :
    ∃ f, f ≫ k' = g := by
  obtain ⟨_, i, j, hi, hj, rfl⟩ := h
  obtain ⟨u, hu⟩ := hj.exists_lift g (hs.trans (by
    rintro _ ⟨t, rfl⟩
    exact ⟨ptMap i t, by simp⟩))
  have h' : Set.range (ptMap u) ⊆ Set.range (ptMap i) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := hs ⟨x, rfl⟩
    exact ⟨t, hj.pt.injective (by simpa [← hu] using ht)⟩
  obtain ⟨f, hf⟩ := hi.exists_lift hz u h'
  exact ⟨f, by rw [← Category.assoc, hf, hu]⟩

lemma ClosedImm.exists_lift_of_dense {i : X ⟶ Y} (hi : ClosedImm i)
    (hz : Reduced Z) (g : Z ⟶ Y)
    (hs : Dense (ptMap g ⁻¹' Set.range (ptMap i))) :
    ∃ h, h ≫ i = g := by
  apply hi.exists_lift hz
  rintro _ ⟨z, rfl⟩
  have h := hs z
  rwa [(hi.pt.isClosed_range.preimage (continuous_ptMap g)).closure_eq] at h

lemma Separated.ext_dense {f : X ⟶ Y} (hf : Separated f)
    (hz : Reduced Z) {g h : Z ⟶ X} (e : g ≫ f = h ≫ f)
    (i : W ⟶ Z) (hi : DenseRange (ptMap i)) (he : i ≫ g = i ≫ h) :
    g = h := by
  let a := pb.lift g h e
  have ha : i ≫ a = (i ≫ g) ≫ Space.diagonal f := by
    apply hom_ext
    intro A x
    refine Subtype.ext (Prod.ext rfl ?_)
    exact congrArg (fun k : W ⟶ X => k.app x) he.symm
  have hd : Dense (ptMap a ⁻¹' Set.range (ptMap (Space.diagonal f))) := by
    apply hi.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨ptMap (i ≫ g) x, by rw [← ptMap_comp, ← ha, ptMap_comp]⟩
  obtain ⟨u, hu⟩ := hf.diagonal.exists_lift_of_dense hz a hd
  change a ≫ pb.fst f f = a ≫ pb.snd f f
  rw [← hu]; rfl

end OAI.NumberTheory.Langlands.AG

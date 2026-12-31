module

public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.InvSystem.Spec
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra

/-! # Open sets on limits -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

open Space

variable {L : Space k}

private noncomputable def via {A : CommAlgCat.{0} k} {X : Space k} (e : Spec A ≅ X) :
    PrimeSpectrum A ≃ₜ X.Pt :=
  (ptSpec A).symm.trans (ptHomeo e)

private lemma via_map {A B : CommAlgCat.{0} k} {X Y : Space k}
    {e : Spec A ≅ X} {d : Spec B ≅ Y} {f : Y ⟶ X} {φ : A ⟶ B}
    (sq : d.hom ≫ f = Spec.map φ ≫ e.hom) (p : PrimeSpectrum B) :
    ptMap f (via d p) = via e (primeMap φ p) := by
  simp only [via, Homeomorph.trans_apply, ptHomeo_apply]
  rw [← ptMap_comp, sq, ptMap_comp, ptMap_ptSpec_symm]

variable {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i} [Nonempty ι] [IsDirectedOrder ι]

lemma IsLimit.detectOpen_affine (h : s.IsLimit π) (ha : ∀ i, IsAffine (s.obj i)) :
    s.DetectOpen π := by
  intro i U hU hπ
  obtain ⟨A, c, hc, e, e₀, he, he₀⟩ := h.exists_model ha
  have hh := AlgebraColim.lands_open hc (hU.preimage (via (e i)).continuous)
  obtain ⟨j, a, hj⟩ := hh (Set.eq_univ_of_forall fun p =>
    show via (e i) (primeMap (c.ι.app i) p) ∈ U from via_map (he₀ i) p ▸ hπ _)
  refine ⟨j, a, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := (via (e j)).surjective x
  rw [via_map (he a)]
  exact Set.eq_univ_iff_forall.mp hj p

lemma IsLimit.openBasis_affine (h : s.IsLimit π) (ha : ∀ i, IsAffine (s.obj i)) :
    s.OpenBasis π := by
  intro V hV x hx
  obtain ⟨A, c, hc, e, e₀, he, he₀⟩ := h.exists_model ha
  obtain ⟨p, rfl⟩ := (via e₀).surjective x
  obtain ⟨_, ⟨r, rfl⟩, hp, hr⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ via e₀ ⁻¹' V from hx) (hV.preimage (via e₀).continuous)
  obtain ⟨i, a, rfl⟩ := AlgebraColim.lift hc r
  let U := (via (e i)).symm ⁻¹' (PrimeSpectrum.basicOpen a : Set _)
  have iff (q : PrimeSpectrum c.pt) : ptMap (π i) (via e₀ q) ∈ U ↔
      q ∈ PrimeSpectrum.basicOpen (c.ι.app i a) := by
    rw [via_map (he₀ i)]
    simp only [U, Set.mem_preimage, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨i, U, (PrimeSpectrum.basicOpen a).isOpen.preimage (via (e i)).symm.continuous,
    (iff p).mpr hp, fun y hy => ?_⟩
  obtain ⟨q, rfl⟩ := (via e₀).surjective y
  exact hr ((iff q).mp hy)

end OAI.NumberTheory.Langlands.AG.InvSystem

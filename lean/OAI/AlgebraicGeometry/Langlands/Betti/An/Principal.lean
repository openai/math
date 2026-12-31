module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Alg

/-!
# Principal open conveniences
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

def forgetMap {A B : CommAlgCat.{0} ℤ} (φ : A →+* B) : A ⟶ B :=
  CommAlgCat.ofHom ⟨φ, DFunLike.congr_fun
    (show φ.comp _ = _ from Subsingleton.elim _ _)⟩

/-- Change between the bundled and canonical ℤ-algebra structures. -/
def normalize (A : CommAlgCat.{0} ℤ) : spec A ≅ Spec A where
  hom := Spec.map (forgetMap (RingHom.id _))
  inv := Spec.map (forgetMap (RingHom.id _))
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev Away (a : A) := Localization.Away a
abbrev aw (a : A) : A →ₐ[ℂ] Away a := IsScalarTower.toAlgHom ..
abbrev shrink (a : A) : ofAlg (Away a) ⟶ ofAlg A := spAlg (aw a)

lemma shrink_open (a : A) : OpenImm (shrink a).left := by
  let b : CommAlgCat.of ℤ A := a
  exact (OpenImm.of_isIso (normalize (AwayAlg b)).hom).comp (openImm_toAway b)

lemma range_spAlg (φ : A →ₐ[ℂ] B) :
    Set.range (ptMap (spAlg φ).left) =
      toSpec A ⁻¹' Set.range (PrimeSpectrum.comap φ.toRingHom) :=
  range_ptMap_Spec_map (CommAlgCat.ofHom φ.toRingHom.toIntAlgHom)

lemma shrink_range (a : A) :
    Set.range (ptMap (shrink a).left) =
      toSpec A ⁻¹' (PrimeSpectrum.basicOpen a) := by
  refine (range_spAlg (aw a)).trans ?_
  exact congrArg (toSpec A ⁻¹' ·) (range_primeMap_toAway (A := CommAlgCat.of ℤ A) a)

lemma shrink_iff (x : An (ofAlg A)) (a : A) :
    x ∈ Set.range (map (shrink a)) ↔ x.value a ≠ 0 := by
  rw [range_map_open (shrink_open a), shrink_range]
  rfl

lemma exists_shrink {U : Set (ofAlg A).left.Pt} (o : IsOpen U) {x} (h : x ∈ U) :
    ∃ a : A, x ∈ Set.range (ptMap (shrink a).left) ∧ Set.range (ptMap (shrink a).left) ⊆ U := by
  obtain ⟨_, ⟨a, rfl⟩, m, s⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show toSpec A x ∈ toSpec A '' U from ⟨_, h, rfl⟩) ((toSpec A).isOpenMap _ o)
  refine ⟨a, ?_⟩
  rw [shrink_range]
  exact ⟨m, fun y hy ↦ (toSpec A).injective.mem_set_image.mp (s hy)⟩

/-- Lift through a specified chart containing the image. -/
lemma factor {Z : Over (spec ℂ)} (f : Z ⟶ X)
    {g : Y ⟶ X} (o : OpenImm g.left)
    (h : Set.range (ptMap f.left) ⊆ Set.range (ptMap g.left)) :
    ∃ k : Z ⟶ Y, k ≫ g = f := by
  obtain ⟨k, e⟩ := o.exists_lift f.left h
  exact ⟨Over.homMk k (by rw [← Over.w g, ← Category.assoc, e, Over.w]),
    Over.OverMorphism.ext e⟩

lemma shrink_factor (f : ofAlg A ⟶ X)
    {g : Y ⟶ X} (o : OpenImm g.left)
    {x} (h : ptMap f.left x ∈ Set.range (ptMap g.left)) :
    ∃ (a : A) (k : ofAlg (Away a) ⟶ Y),
      x ∈ Set.range (ptMap (shrink a).left) ∧
      k ≫ g = shrink a ≫ f := by
  obtain ⟨a, m, w⟩ := exists_shrink (o.isOpen.preimage (continuous_ptMap f.left)) h
  obtain ⟨k, e⟩ := factor (shrink a ≫ f) o (by
    rintro _ ⟨y, rfl⟩
    rw [Over.comp_left, ptMap_comp]
    exact w (Set.mem_range_self y))
  exact ⟨_, _, m, e⟩

lemma spAlg_comp {C : Type} [CommRing C] [Algebra ℂ C]
    (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) :
    spAlg (ψ.comp φ) = spAlg ψ ≫ spAlg φ := rfl

end OAI.AlgebraicGeometry.Langlands.Betti.An

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Closed images on geometric points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open AlgebraicGeometry Land

variable {X Y : Land} {f : Y ⟶ X}

abbrev UC (f : Y ⟶ X) := UniversallyClosed f.scm

theorem Proper.uc (h : Proper f) : UC f := by unfold UC; infer_instance
theorem IntMap.uc (h : IntMap f) : UC f := by unfold UC; infer_instance

namespace UC

private theorem field_point {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    (u : Spec (.of L) ⟶ Spec (.of K)) (hu : UniversallyClosed u) :
    ∃ s, s ≫ u = 𝟙 _ := by
  obtain ⟨r,rfl⟩ := Spec.map_surjective u
  have hi := IsIntegralHom.SpecMap_iff.mp
    (IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨hu, inferInstance⟩)
  let : Algebra K L := r.hom.toAlgebra
  have : Algebra.IsIntegral K L := ⟨hi⟩
  let g : L →ₐ[K] K := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ?_⟩
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact g.commutes a

private theorem closed_point {K : Type} [Field K] [IsAlgClosed K]
    {Z : Scheme} (u : Z ⟶ Spec (.of K)) [UniversallyClosed u]
    {S : Set Z} (cls : IsClosed S) (ne : S.Nonempty) :
    ∃ s, s ≫ u = 𝟙 _ ∧ ∀ p, s p ∈ S := by
  have : CompactSpace Z := ⟨u.isProperMap.isCompact_preimage isCompact_univ⟩
  obtain ⟨z,hz,c⟩ := cls.exists_closed_singleton ne
  have := isClosed_singleton_iff_isClosedImmersion.mp c
  obtain ⟨g,e⟩ := field_point (Z.fromSpecResidueField z ≫ u)
    (inferInstanceAs (UniversallyClosed (Z.fromSpecResidueField z ≫ u)))
  change Spec _ ⟶ Spec (Z.residueField z) at g
  refine ⟨g ≫ Z.fromSpecResidueField z, (Category.assoc ..).trans e, fun p ↦ ?_⟩
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  exact hz

open Limits

-- As in `Base.lean` for finite type, use the scheme fiber over the test
-- point. Here we can't assume the fiber itself small/noetherian.
theorem image (h : UC f) {S : Set Y.scm} (cls : IsClosed S) (x : X.Pt) :
    x.top ∈ f.scm '' S ↔ ∃ y : Y.Pt, f y = x ∧ y.top ∈ S := by
  constructor
  · rintro ⟨y,m,e⟩
    let l := x.asArrow.scm
    let a := pullback.fst f.scm l
    obtain ⟨p,hp,-⟩ := Scheme.exists_preimage_of_isPullback
      (.of_hasPullback f.scm l) y (IsLocalRing.closedPoint _) e
    obtain ⟨s,u,v⟩ := closed_point (K := Ω x.color) (pullback.snd f.scm l)
      (cls.preimage a.continuous) ⟨p,show a p ∈ S from hp.symm ▸ m⟩
    let r : spec (Ω x.color) ⟶ Y := arrow (s ≫ a)
    have er : r ≫ f = x.asArrow := by
      apply arrow_ext
      dsimp only [r,a]
      rw [comp_scm, arrow_scm, Category.assoc, pullback.condition, ← Category.assoc, u]
      exact Category.id_comp _
    refine ⟨r (center _), by rw [← comp_apply, er, asArrow_center], ?_⟩
    dsimp only [r]
    rw [apply_top, arrow_scm]
    exact v _
  · rintro ⟨y,rfl,m⟩
    exact ⟨_,m,(apply_top f y).symm⟩

theorem core_open (h : UC f) (U : Y.scm.Opens) :
    ∃ V : X.scm.Opens, ∀ x : X.Pt, x.top ∈ V ↔ ∀ y : Y.Pt, f y = x → y.top ∈ U := by
  have c := U.isOpen.isClosed_compl
  refine ⟨⟨_,(f.scm.isClosedMap _ c).isOpen_compl⟩,fun x ↦ ?_⟩
  change (¬ x.top ∈ _) ↔ _
  simp [h.image c]

theorem bc {V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {g : W ⟶ V}
    (h : UC f) (pb : PB a g f b) : UC g :=
  MorphismProperty.of_isPullback pb.scm h

end UC
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer

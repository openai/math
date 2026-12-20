module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.VerticalBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ProperModel
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Image
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
# Bound comparing model heights

Take the closure of the graph relating the two models. Neither model
need be proper if we already have the sections to compare.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable (B : Base)

private lemma image_bound {G Z : Scheme.{0}} [IsIntegral G]
    (g : G ⟶ Sp B.K) [QuasiCompact g] (j : G ⟶ Z)
    (r : Z ⟶ B.X) [IsSeparated r] [LocallyOfFiniteType r] [QuasiCompact r]
    (e : j ≫ r = g ≫ B.η.hom)
    (hj : IsClosedImmersion (pullback.lift j g e))
    (L : Z.Pic) (h : j.picMap L = 0) :
    ∃ c : ℚ, ∀ (s : B.X ⟶ Z) (x : Sp B.K ⟶ G), s ≫ r = 𝟙 _ → B.η.hom ≫ s = x ≫ j →
      |B.degQ (s.picMap L)| ≤ c := by
  have : AlgebraicGeometry.IsNoetherian B.X := {}
  have : QuasiCompact B.η.hom := inferInstanceAs (QuasiCompact (B.X.fromSpecStalk _))
  have : QuasiCompact (j ≫ r) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp j r
  have := Resolution.integral_image j
  have := (j.imageι ≫ r).noetherian_dom
  have sq := j.isPullback_toImage_of_lift_closed _ _ _ e hj
  obtain ⟨c,b⟩ := B.vertical_bound sq (j.imageι.picMap L) (by simpa)
  refine ⟨c, fun s x hs he => ?_⟩
  have := (isSchemeTheoreticallyDominant_iff_isDominant _).mpr B.dominant_η
  obtain ⟨t,rfl⟩ := IsSchemeTheoreticallyDominant.exists_lift B.η.hom s
    (x ≫ j.toImage) j.imageι (by simpa)
  rw [← Scheme.Hom.picMap_picMap]
  exact b t (by rwa [← Category.assoc])

public lemma model_bound {G X Y : Scheme.{0}} [IsIntegral G]
    (p : X ⟶ B.X) [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (q : Y ⟶ B.X) [IsSeparated q] [LocallyOfFiniteType q] [QuasiCompact q]
    {i : G ⟶ X} {g : G ⟶ Sp B.K} (sq : IsPullback i g p B.η.hom)
    (k : G ⟶ Y) (ek : k ≫ q = g ≫ B.η.hom)
    (L : X.Pic) (M : Y.Pic) (h : i.picMap L = k.picMap M) :
    ∃ c : ℚ, ∀ (s : B.X ⟶ X) (t : B.X ⟶ Y) (x : Sp B.K ⟶ G),
      s ≫ p = 𝟙 _ → t ≫ q = 𝟙 _ → B.η.hom ≫ s = x ≫ i → B.η.hom ≫ t = x ≫ k →
      |B.degQ (s.picMap L) - B.degQ (t.picMap M)| ≤ c := by
  have : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  let j := pullback.lift i k (sq.w.trans ek.symm)
  let f := pullback.fst p q
  let r := f ≫ p
  have e : j ≫ r = g ≫ B.η.hom := (pullback.lift_fst_assoc ..).trans sq.w
  have hj : IsClosedImmersion (pullback.lift j g e) := by
    let u := pullback.fst r B.η.hom
    let v := pullback.snd r B.η.hom
    have w : (u ≫ f) ≫ p = v ≫ B.η.hom := by rw [Category.assoc]; exact pullback.condition
    have id : pullback.lift j g e ≫ sq.lift _ _ w = 𝟙 _ := by
      apply sq.hom_ext
      · rw [Category.assoc,sq.lift_fst,Category.id_comp]
        exact (pullback.lift_fst_assoc ..).trans (pullback.lift_fst ..)
      · rw [Category.assoc,sq.lift_snd,Category.id_comp]
        exact pullback.lift_snd ..
    exact IsClosedImmersion.of_comp_sep _ _ v g (sq.lift_snd _ _ w)
      (by rw [id]; infer_instance)
  obtain ⟨c,b⟩ := image_bound B g j r e hj
    ((pullback.fst p q).picMap L - (pullback.snd p q).picMap M)
    (by unfold j; rw [map_sub, Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap,
      pullback.lift_fst,pullback.lift_snd,h,sub_self])
  refine ⟨c,fun s t x hs ht us ut => ?_⟩
  have z := b (pullback.lift s t (hs.trans ht.symm)) x ((pullback.lift_fst_assoc ..).trans hs)
    (by
      unfold j
      apply pullback.hom_ext <;> rw [Category.assoc,Category.assoc]
      · rw [pullback.lift_fst,pullback.lift_fst,us]
      · rw [pullback.lift_snd,pullback.lift_snd,ut])
  simpa only [map_sub,Scheme.Hom.picMap_picMap,pullback.lift_fst,pullback.lift_snd] using z

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base

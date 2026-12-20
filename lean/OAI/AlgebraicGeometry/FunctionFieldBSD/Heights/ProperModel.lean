module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.AlgebraicGeometry.SpreadingOut

/-! Proper models carrying line bundles, and unique prolongation. -/

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable (B : Base) {X : Scheme.{0}}

public lemma dominant_η : IsDominant B.η.hom :=
  ⟨fun x => (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure ⟨Classical.ofNonempty,B.η_apply _⟩)⟩

public lemma proper_extend (p : X ⟶ B.X) [IsProper p] (q : Sp B.K ⟶ X)
    (hq : q ≫ p = B.η.hom) :
    ∃! s, s ≫ p = 𝟙 _ ∧ B.η.hom ≫ s = q := by
  have := B.dominant_η
  obtain ⟨U,hU,f,e,h⟩ := spread_out_of_isGermInjective' B.π (p ≫ B.π)
    (x := genericPoint B.X) q ((Category.assoc q p B.π).symm.trans (hq =≫ B.π))
  have := Opens.isDominant_ι (U.isOpen.dense ⟨_,hU⟩)
  obtain ⟨s,es,hs⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.extend B.π _ U.ι f h
  rw [← es, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι] at e
  have e : B.η.hom ≫ s = q := e.symm
  have w : s ≫ p = 𝟙 _ := ext_of_isDominant_of_isSeparated B.π
    (by rw [Category.assoc,hs,Category.id_comp]) B.η.hom
    (by rw [← Category.assoc,e,hq,Category.comp_id])
  exact ⟨s,⟨w,e⟩, fun _ h' =>
    ext_of_isDominant_of_isSeparated p (h'.1.trans w.symm) _ (h'.2.trans e.symm)⟩

-- Compare OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Relative, projective_closure (without line)
private lemma model_of_two (f : X ⟶ Sp B.K) [IsProper f]
    {ι κ : Type} [Finite ι] [Finite κ] (g : X ⟶ PSpace ι) (k : X ⟶ PSpace κ)
    [IsClosedImmersion (prod.lift f g)] :
    ∃ (M : Scheme) (p : M ⟶ B.X) (i : X ⟶ M) (a : M ⟶ PSpace ι) (b : M ⟶ PSpace κ),
      IsProper p ∧ IsPullback i f p B.η.hom ∧ i ≫ a = g ∧ i ≫ b = k := by
  let Z := (B.X ⨯ PSpace ι) ⨯ PSpace κ
  let u : X ⟶ Z := prod.lift (prod.lift (f ≫ B.η.hom) g) k
  let p : Z ⟶ B.X := prod.fst ≫ prod.fst
  let a : Z ⟶ PSpace ι := prod.fst ≫ prod.snd
  have : IsProper p := by unfold p Z; infer_instance
  have e : u ≫ p = f ≫ B.η.hom := (prod.lift_fst_assoc ..).trans (prod.lift_fst ..)
  have h : u ≫ a = g := (prod.lift_fst_assoc ..).trans (prod.lift_snd ..)
  have : QuasiCompact B.η.hom := inferInstanceAs (QuasiCompact (B.X.fromSpecStalk _))
  have : QuasiCompact (u ≫ p) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp u p
  refine ⟨_,u.imageι ≫ p,u.toImage,u.imageι ≫ a,u.imageι ≫ prod.snd,inferInstance,
    u.isPullback_toImage_of_lift_closed _ _ _ e ?_,by simpa,by simpa using prod.lift_snd _ k⟩
  apply IsClosedImmersion.of_comp_sep _
    (prod.lift (pullback.snd p B.η.hom) (pullback.fst _ _ ≫ a)) _ _ (prod.lift_fst ..)
  rw [prod.comp_lift, pullback.lift_snd, pullback.lift_fst_assoc,h]
  infer_instance

public lemma proper_model (f : X ⟶ Sp B.K) [IsProjective f] (P : X.Pic) :
    ∃ (M : Scheme) (p : M ⟶ B.X) (i : X ⟶ M) (L : M.Pic),
      IsProper p ∧ IsPullback i f p B.η.hom ∧ i.picMap L = P := by
  have := IsProjective.isProper f
  obtain ⟨K,rfl⟩ := X.pic_surjective P
  obtain ⟨L,amp⟩ := IsProjective.exists_isAmple f
  obtain ⟨n,u,v⟩ :=
    ((amp.eventually_isVeryAmple_mul K f).and (amp.eventually_isVeryAmple f)).exists
  obtain ⟨ι,_,g,_,e⟩ := u.exists_closed
  obtain ⟨κ,_,k,_,h⟩ := v.exists_closed
  obtain ⟨M,p,i,a,b,hp,sq,rfl,rfl⟩ := B.model_of_two f g k
  refine ⟨_,_,_,a.picMap ((PSpace ι).pic (PSpace.O1 ι)) -
    b.picMap ((PSpace κ).pic (PSpace.O1 κ)),hp,sq,?_⟩
  rw [map_sub, Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_pic,
    Scheme.Hom.picMap_pic, X.pic_eq.mpr e,X.pic_eq.mpr h, X.pic_mul,add_sub_cancel_left]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base

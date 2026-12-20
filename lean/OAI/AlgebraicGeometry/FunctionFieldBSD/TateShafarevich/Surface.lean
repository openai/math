module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.RelPic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.StrictPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Strict
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono

import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.UnitClass
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Extend
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Relative Picard on the surface

For the pointed model:

* 𝔾_m has direct image 𝔾_m.
* `R¹ f_* 𝔾_m` surjects onto the extension from the generic point
  (direct image). On strict localizations, edge representatives
  are line bundles; extend them by regularity.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.RelPic

open Mu

variable {X Y S T : Scheme.{0}}

lemma strict_flat_mono (f : X ⟶ Y) [Flat f] [Mono f] [QuasiCompact f] :
    StrictUniqueLift f where
  homExt _ _ _ _ e _ := (cancel_mono f).mp e
  existsLift p hp g a e := by
    obtain ⟨l,hl⟩ := f.exists_lift_flat_mono g fun x => by
      have sp : g x ⤳ (a ≫ f) default := by
        rw [e]
        exact (hp.specializes x).map g.continuous
      obtain ⟨y,-,h⟩ := Flat.generalizingMap f sp
      exact ⟨y,h⟩
    exact ⟨l,hl,(cancel_mono f).mp (by rw [Category.assoc,hl,e])⟩

private lemma descend_top {f : X ⟶ S} {g : Y ⟶ T} {v : T ⟶ S} {j : Y ⟶ X}
    [Flat f] [IsSchemeTheoreticallyDominant v] [QuasiCompact v]
    [Smooth g] [IsProper g] [GeometricallyConnected g] [IsLocallyNoetherian T]
    (pb : IsPullback j g f v) (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) :
    Function.Bijective f.appTop := by
  obtain ⟨t,ht,h⟩ := sec_lift pb s hs
  have : Function.LeftInverse s.appTop f.appTop := fun x => by
    rw [← Scheme.Hom.comp_appTop_apply, hs]
    rfl
  refine ⟨this.injective, fun x => ⟨s.appTop x, ?_⟩⟩
  have : QuasiCompact j := MorphismProperty.of_isPullback pb.flip inferInstance
  have := IsSchemeTheoreticallyDominant.of_isPullback pb.flip
  obtain ⟨y,hy⟩ := (g.bijective_appTop_of_smooth_proper t ht).2 (j.appTop x)
  apply show Function.Injective j.appTop from j.app_injective ⊤
  rw [← Scheme.Hom.comp_appTop_apply, pb.w, Scheme.Hom.comp_appTop_apply,
    ← Scheme.Hom.comp_appTop_apply v, ← h, Scheme.Hom.comp_appTop_apply, ← hy,
    ← Scheme.Hom.comp_appTop_apply t, ht]
  rfl

variable {B : Base} {f : X ⟶ B.X} {g : Y ⟶ Sp B.K} {a : Y ⟶ X}

private lemma cube (pb : IsPullback a g f B.η.hom) (x : B.X.GeomPt) :
    ∃ (X' Y' T : Scheme.{0}) (f' : X' ⟶ x.loc) (g' : Y' ⟶ T) (v : T ⟶ x.loc)
      (u : T ⟶ Sp B.K) (a' : Y' ⟶ X') (j : Y' ⟶ Y) (i : X' ⟶ X),
      AlgebraicGeometry.IsNoetherian T ∧ IsLocallyNoetherian x.loc ∧
      IsPullback u v B.η.hom x.locMap ∧ IsPullback j g' g u ∧
      IsPullback i f' f x.locMap ∧ IsPullback a' g' f' v ∧ a' ≫ i = j ≫ a := by
  obtain ⟨_,_, -⟩ := val_strict (𝟙 _) x
  obtain ⟨u,p⟩ := pb_frac B.η.hom x
  have h := IsPullback.of_hasPullback f x.locMap
  have k := IsPullback.of_hasPullback g u
  have b := k.paste_horiz pb
  rw [p.w] at b
  obtain ⟨a',ia',fa'⟩ := h.exists_lift _ _ (b.w.trans (Category.assoc ..).symm)
  rw [← ia'] at b
  exact ⟨_,_,_,_,_,_,_,a',_,_, inferInstance,
    inferInstanceAs (IsLocallyNoetherian (Sp x.O)), p,k,h,b.of_right fa' h,ia'⟩

variable [EtLocalBC.{0}] [IsProper f]

lemma pointed_surface [Flat f] [Smooth g] [GeometricallyConnected g]
    (pb : IsPullback a g f B.η.hom) (s : B.X ⟶ X) (hs : s ≫ f = 𝟙 _) : Pointed f := by
  refine ⟨⟨s, hs⟩, AbSh.Arrow.isPush_of_strictTest (unitsMap_base f) (fun x => ?_)⟩
  obtain ⟨X',Y',T,f',g',v,u,a',j,i, _, _,p,k,h,b,-⟩ := cube pb x
  have := B.η.hom.isDominant_of_flat
  have := IsSchemeTheoreticallyDominant.of_isDominant B.η.hom
  have := IsSchemeTheoreticallyDominant.of_isPullback p
  have : QuasiCompact v := MorphismProperty.of_isPullback p inferInstance
  have : Flat f' := MorphismProperty.of_isPullback h inferInstance
  have : Smooth g' := MorphismProperty.of_isPullback k inferInstance
  have : IsProper g := MorphismProperty.of_isPullback pb inferInstance
  have : IsProper g' := MorphismProperty.of_isPullback k inferInstance
  have : GeometricallyConnected g' := MorphismProperty.of_isPullback k inferInstance
  have := StrictUniqueLift.base_change h.flip
  obtain ⟨t,ht,-⟩ := sec_lift h s hs
  exact ⟨_,_,_,h,_,_,_,_,unitsMap f', isPull_unitsMap i, isPull_unitsMap x.locMap,
    rfl,rfl,rfl, by rw [← unitsMap_comp, ← unitsMap_comp, h.w],
    .of_bijective (pullU_zero_bijective _ (descend_top b t ht))⟩

variable [IsLocallyNoetherian X]

lemma res_strictTest (pb : IsPullback a g f B.η.hom) (po : Pointed g)
    (reg : ∀ y, IsRegularLocalRing (X.Os y))
    (x : B.X.GeomPt) :
    AbSh.Arrow.StrictTest.{1,1,1,1} (res pb.w) B.η.hom x False := by
  obtain ⟨X',Y',T,f',g',v,u,a',j,i, _, _,p,k,h,b,e⟩ := cube pb x
  have := StrictUniqueLift.base_change h.flip
  have := StrictUniqueLift.base_change p.flip
  have : IsProper f' := MorphismProperty.of_isPullback h inferInstance
  have : IsProper g := MorphismProperty.of_isPullback pb inferInstance
  have : IsProper g' := MorphismProperty.of_isPullback k inferInstance
  have : Flat v := MorphismProperty.of_isPullback p inferInstance
  have : Flat a' := MorphismProperty.of_isPullback b.flip inferInstance
  have := p.mono_snd_of_mono
  have := b.flip.mono_snd_of_mono
  have := LocallyOfFiniteType.isLocallyNoetherian f'
  have := LocallyOfFiniteType.isLocallyNoetherian g'
  have := QuasiCompact.compactSpace_of_compactSpace g'
  have : AlgebraicGeometry.IsNoetherian Y' := {}
  exact ⟨T,u,v,p,_,_,_,_,res b.w, isPull_res k, isPull_res h, rfl,rfl,rfl,
    (res_comp h.w b.w (k.paste_horiz pb).w e p.w.symm).trans
      (res_comp pb.w k.w _ rfl rfl).symm,
    surj_zero b.w (po.bc k) (a'.picMap_surjective (i.regular_strict reg)),
    fun h => h.elim⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.RelPic

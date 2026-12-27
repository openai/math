module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology
import OAI.NumberTheory.BirchSwinnertonDyer.Trivial
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Riemann existence: descent from ℂ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Plate.Retro
open _root_.Topology Topology Sch

variable {k : Type} [Field k] [IsAlgClosed k] {X : Sch k}

private lemma pathSpec (σ : k →+* ℂ)
    (R : Type) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsDomain R]
    (x : (spec (algebraMap k R)).pt σ) (hx : Function.Injective x.1) :
    ∃ z : (spec (algebraMap k R)).pt (.id k),
      Joined x ((spec _).map σ rfl z) := by
  have : CharZero k := σ.charZero
  have : Algebra.IsSmoothAt k (⊥ : Ideal R) := by
    unfold Algebra.IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    change Algebra.FormallySmooth k (FractionRing R)
    exact Algebra.FormallySmooth.of_perfectField
  have : Algebra.FinitePresentation k R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal R)
  let a := algebraMap k R
  let U := loc a f
  have : Smooth U.scheme.hom := by
    rw [smooth_spec_hom, ← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
    exact hs
  obtain ⟨y,e⟩ := (range_locProj a f σ x).mpr
    (isUnit_iff_ne_zero.mpr fun he => hf (show f = 0 from hx (he.trans (map_zero _).symm)))
  have := U.openLC_pt σ
  obtain ⟨z,hz⟩ := U.component_contains_point σ y
  rw [← pathComponent_eq_connectedComponent] at hz
  let u := locProj a f
  refine ⟨u.app _ z, ?_⟩
  rw [← u.naturality σ rfl, ← e]
  obtain ⟨p⟩ := hz
  exact ⟨p.map (u.continuous_app _)⟩

omit [IsAlgClosed k] in
private lemma bcFix {a : k →+* k} (X : Sch k) (ha : a = .id k) (σ : k →+* ℂ) :
    ∃ i : X.bc a ≅ X,
      ∀ y : X.pt (σ.comp a),
        X.map (.id ℂ) (show σ = σ.comp a from by rw [ha];rfl) (i.hom.app σ y) = y := by
  subst a
  exact ⟨Iso.refl X, fun y => X.map_id _⟩

private lemma specialize {R : Type} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [IsDomain R] [IsSeparated X.scheme.hom] {Y : Sch R} {u : Y ⟶ X.bc (algebraMap k R)}
    (hu : u.IsEtCover) (j : R →+* ℂ) (hj : Function.Injective j) :
    HasModel (X := X) (σ := j.comp (algebraMap k R)) (u.app j) (𝟙 X) := by
  let a := algebraMap k R
  let σ := j.comp a
  let B := (spec a).pt σ
  let x : B := ⟨j,rfl⟩
  obtain ⟨z,hz⟩ := pathSpec σ R x hj
  let b := z.1
  let y : B := (spec a).map σ rfl z
  let path : Path y x := hz.symm.some
  let τ := Param.spec a σ
  -- Straighten the constant target family.
  have h (t : B) : σ = (τ t).comp a := t.2.symm
  let e : B × X.pt σ ≃ₜ (X.bc a).total τ :=
    (X.constTotal B σ).symm.trans
      (X.mapTotalHomeo (ω := τ.pre a) (.id ℂ) continuous_id h)
  have e_eq (t : B) (s : X.pt σ) :
      e (t,s) = (X.bc a).incl τ t (X.map (.id ℂ) (h t) s) := rfl
  -- Special fiber
  obtain ⟨i,hi⟩ := bcFix X z.2 σ
  let v : Y.bc b ⟶ X := u.bc b ≫ i.hom
  have hv : v.IsEtCover := (hu.bc b).comp (.of_isIso _)
  have km : IsHomeomorph (X.map (.id ℂ) (h y)) :=
    (X.mapHomeo (a := σ) (.refl _) (h y) continuous_id continuous_id).isHomeomorph
  have sq : TopPB id (v.app σ) (u.app (τ y)) (X.map (.id ℂ) (h y)) :=
    .of_isHomeomorph (u.continuous_app _) (Homeomorph.refl _).isHomeomorph km fun _ => (hi _).symm
  -- Transport along path
  have := hu.finite
  have := hu.etale
  have : IsSeparated (X.bc (algebraMap k R)).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc _) inferInstance
  have : IsSeparated Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have := isSeparated_spec_hom a
  have := (spec a).t2Space_pt σ
  have := Y.t2Space_total τ
  have cov := IsFiniteCover.of_proper (u.isProperMap_total τ) (u.isLocalHomeomorph_total τ)
  let F (w : unitInterval × X.pt σ) := e (path w.1,w.2)
  have s₀ : TopPB (Y.incl τ y) (v.app σ) (u.total τ) (fun s => F (0,s)) := by
    change TopPB _ _ _ (fun s => e (path 0,s))
    rw [path.source]
    simp only [e_eq]
    exact sq.paste_horiz (u.topPB_incl τ y)
  have hF : Continuous F :=
    e.continuous.comp ((path.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨g,s₁⟩ := cov.isCoveringMap.homotopyStable hF s₀
  have e₁ (s : X.pt σ) : F (1,s) = (X.bc a).incl τ x s := by
    change e (path 1,s) = _
    rw [path.target,e_eq]
    exact congrArg _ (X.map_id s)
  obtain ⟨r,hr,-⟩ := s₁.factor (u.topPB_incl τ x) continuous_id e₁
  exact ⟨_,v,hv,r,hr⟩

private lemma qfin {Z W : Scheme.{0}} (f : Z ⟶ W) [Etale f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  have := f.etale_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  exact inferInstanceAs (Algebra.QuasiFinite _ _)

open RingNet

variable [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]

private lemma descend [Algebra k ℂ]
    {Y : Sch ℂ} {u : Y ⟶ X.bc (algebraMap k ℂ)} (hu : u.IsEtCover) :
    HasModel (X := X) (σ := algebraMap k ℂ) (u.app (.id ℂ)) (𝟙 X) := by
  let D := finStageNet k ℂ
  have fx := fp_of_ft X
  have := hu.finite
  have := hu.etale
  obtain ⟨i,Y₀,h₀,⟨e⟩⟩ := D.descend_obj Y (.of_map u (fx.bc _))
  let a := algebraMap k i.subalg
  have := h₀.qc
  have := h₀.qs
  have := (fx.bc a).lfp
  obtain ⟨j,hij,v,hv⟩ := D.exists_hom (Y := X.bc a) (i := i) (e.hom ≫ u)
  have hv' : v.bc (D.ι j) = e.hom ≫ u := hv
  have cv : (v.bc (D.ι j)).IsEtCover := by
    rw [hv']; exact (NatHom.IsEtCover.of_isIso _).comp hu
  have := cv.finite
  obtain ⟨t,ht,het⟩ :=
    ((spreadable_isProper.holds (D.tailBase j) (h₀.bc _) ((fx.bc _).bc _) v inferInstance).and
      (spreadable_etale.holds (D.tailBase j) (h₀.bc _) ((fx.bc _).bc _) v cv.etale)).exists
  let w := v.bc ((D.tailBase j).of t)
  have hw : w.IsEtCover := ⟨(IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr
    ⟨ht,qfin _⟩,het⟩
  have := t.val.subalg.fg_iff_finiteType.mp t.val.fg
  obtain ⟨A,g,hg,r,pb⟩ := specialize (X := X) (R := t.val.subalg) (u := w) hw
    (D.ι t.val) Subtype.val_injective
  have q : TopPB (e.hom.app (.id ℂ)) (w.app (D.ι t.val)) (u.app (.id ℂ)) id :=
    .of_isHomeomorph (u.continuous_app _) (isoPtHomeo e _).isHomeomorph
      (Homeomorph.refl _).isHomeomorph (fun x => congr($(hv'.symm).app (.id ℂ) x))
  exact ⟨A,g,hg,_,pb.paste_horiz q⟩

theorem model (σ : k →+* ℂ) {T : Type} [TopologicalSpace T]
    (p : T → X.pt σ) (hp : IsFiniteCover p) : HasModel p (𝟙 X) := by
  let := σ.toAlgebra
  have : Smooth (X.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
  have : IsSeparated (X.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
  have : QuasiCompact (X.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
  obtain ⟨Y,u,hu,t,pb⟩ := model_complex (Z := X.bc σ) hp
  obtain ⟨A,g,hg,r,q⟩ := descend (X := X) hu
  exact ⟨A,g,hg,_,q.paste_horiz pb⟩

end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer

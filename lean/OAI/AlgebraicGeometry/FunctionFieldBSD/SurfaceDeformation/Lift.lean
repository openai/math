module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.LiftRing
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Fair

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {X D S T Z : Scheme.{0}}

/-- ISO on V(t). -/
def Single (t : X.Raw) (f : Z ⟶ X) :=
  ∀ {Y : Scheme} (b : Y ⟶ X), b.rawMap t = 0 → ∃! c, c ≫ f = b

/-- Approximation property at level n. -/
def Lifts (s : D ⟶ S) (p : S.Raw) (n : ℕ) :=
  ∀ {X B : Scheme} [IsAffine X] (r : X ⟶ S), (∀ x, IsRegular (r.rawMap p x)) →
    ∀ (q : B ⟶ X), q.IsHypersurface (r.rawMap p ^ n) →
    ∀ (x : B ⟶ D), x ≫ s = q ≫ r →
    ∃ (Z : Scheme) (f : Z ⟶ X) (y : Z ⟶ D),
      Etale f ∧ Single (r.rawMap p) f ∧ y ≫ s = f ≫ r ∧
        ∀ {T} (a : T ⟶ Z) (b : T ⟶ B),
          a ≫ f = b ≫ q → (a ≫ f).rawMap (r.rawMap p) = 0 → a ≫ y = b ≫ x

open Scheme.Hom

private abbrev rawΓ (X : Scheme) := X.toSpecΓ.spCoord

private lemma inj (X : Scheme) : Function.Injective (rawΓ X) :=
  fun _ _ h => X.germOs_ext fun x _ => by
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ]; exact congrFun h x

private lemma rawΓ_app (f : X ⟶ S) (t) :
    rawΓ X (f.appTop.hom t) = f.rawMap (rawΓ S t) := by
  unfold rawΓ; rw [← coord_comp, Scheme.toSpecΓ_naturality]
  exact (spCoord_comp_map ..).symm

open Scheme

private def morph [IsAffine X] {R : CommRingCat} (g : Γ(X, ⊤) ⟶ R) : Spec R ⟶ X :=
  Spec.map g ≫ X.isoSpec.inv

private lemma morph_app [IsAffine X] {R : CommRingCat} (g : Γ(X, ⊤) ⟶ R) :
    (morph g).appTop = g ≫ (ΓSpecIso _).inv := by
  rw [ΓSpecIso_inv_naturality, morph, comp_appTop]
  congr 1
  rw [← cancel_epi (ΓSpecIso _).hom, Iso.hom_inv_id, ← toSpecΓ_appTop,
    ← comp_appTop, ← isoSpec_hom, Iso.inv_hom_id, id_appTop]

private lemma app_surj [IsAffine X] (g : Γ(X, ⊤) ⟶ Γ(T, ⊤)) :
    ∃ f : T ⟶ X, f.appTop = g :=
  ⟨T.toSpecΓ ≫ morph g, by
    rw [comp_appTop,morph_app, toSpecΓ_appTop, Category.assoc,
      Iso.inv_hom_id,Category.comp_id]⟩

private lemma dvd_ker [IsAffine X] (p : Γ(X, ⊤)) (q : S ⟶ X)
    (hq : q.IsHypersurface (rawΓ X p)) (a) (ha : q.appTop.hom a = 0) : p ∣ a := by
  let b := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {p}))
  have z : b.hom p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨c,hc⟩ := hq.lift (morph b) (by
    rw [← rawΓ_app,morph_app, CommRingCat.hom_comp, RingHom.comp_apply,z,map_zero,map_zero])
  have e : b = q.appTop ≫ c.appTop ≫ (ΓSpecIso _).hom := by
    rw [← Category.assoc, ← comp_appTop, hc,morph_app,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  have z : b.hom a = 0 := by
    rw [e,CommRingCat.hom_comp,RingHom.comp_apply,ha,map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp z)

private lemma smooth [IsAffine D] [IsAffine S] (s : D ⟶ S) (p : Γ(S, ⊤))
    (h : ∀ x, IsUnit (rawΓ S p (s x)) → s.SmoothAt x) :
    ((algebraMap Γ(D, ⊤) (Localization.Away (s.appTop.hom p))).comp s.appTop.hom).Smooth := by
  let b := CommRingCat.ofHom (algebraMap Γ(D, ⊤) (Localization.Away (s.appTop.hom p)))
  suffices ∀ {R} (b : Γ(D, ⊤) ⟶ R), IsOpenImmersion (Spec.map b) →
      IsUnit (b.hom (s.appTop.hom p)) → (s.appTop ≫ b).hom.Smooth from
    this b (IsOpenImmersion.of_isLocalization (s.appTop.hom p))
      (IsLocalization.Away.algebraMap_isUnit _)
  intro R b ob ub
  let a := morph b
  have u : IsUnit (a.rawMap (s.rawMap (rawΓ S p))) := by
    rw [← rawΓ_app, ← rawΓ_app, show a.appTop = _ from morph_app b,
      CommRingCat.hom_comp, RingHom.comp_apply]
    exact IsUnit.map _ (IsUnit.map _ ub)
  have oa : IsOpenImmersion a :=
    inferInstanceAs (IsOpenImmersion (_ ≫ _))
  have sm : Smooth (a ≫ s) := by
    refine smooth_iff_forall_smoothAt.mpr (fun x => (a.smoothAt x).comp (h _ ?_))
    simpa only [rawMap_apply,isUnit_map_iff] using Pi.isUnit_iff.mp u x
  change (s.appTop ≫ b).hom.Smooth
  rw [← HasRingHomProperty.Spec_iff (P := @Smooth), Spec.map_comp,
    ← Category.comp_id (Spec.map s.appTop), ← S.isoSpec.inv_hom_id,
    ← Category.assoc (Spec.map s.appTop), isoSpec_inv_naturality, ← Category.assoc,
    ← Category.assoc]
  change Smooth ((a ≫ s) ≫ _)
  infer_instance

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Pullback

private lemma hood [IsAffine X] {R : CommRingCat} {φ : Γ(X, ⊤) ⟶ R}
    {t : Γ(X, ⊤)} (h : Hood.IsHood (Ideal.span {t}) φ) :
    Etale (morph φ) ∧ Single (rawΓ X t) (morph φ) := by
  have : Etale (Spec.map φ) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h.etale
  refine ⟨inferInstanceAs (Etale (_ ≫ _)), ?_⟩
  intro T b z
  have z : b.appTop.hom t = 0 := inj _ (by rw [rawΓ_app,z,map_zero])
  obtain ⟨c,e,u⟩ := h.thin b.appTop
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr z))
  obtain ⟨f,ef⟩ := app_surj ((ΓSpecIso _).hom ≫ c)
  refine ⟨f, ext_of_isAffine ?_,fun g eg => ext_of_isAffine ?_⟩
  · rw [comp_appTop,morph_app,ef,Category.assoc,Iso.inv_hom_id_assoc,e]
  · have v := u ((ΓSpecIso _).inv ≫ g.appTop)
      (by dsimp only at eg ⊢; rw [← Category.assoc, ← morph_app, ← comp_appTop, eg])
    rw [ef,← v,Iso.hom_inv_id_assoc]

/-- Uniform lifting to étale neighbourhoods for generically smooth targets.
See Correction (compactness) and LiftRing (henselization). -/
lemma lifts [IsAffine D] [IsAffine S] (s : D ⟶ S)
    [LocallyOfFinitePresentation s] {p : S.Raw} (hp : ∀ x, S.RegAt x p)
    (sm : ∀ x, IsUnit (p (s x)) → s.SmoothAt x) :
    ∀ᶠ n in Filter.atTop, Lifts s p n := by
  obtain ⟨p',e⟩ := RegOn.exists_section (U := ⊤) (fun x _ => hp x)
  obtain rfl : rawΓ S p' = p :=
    funext fun x => (spCoord_toSpecΓ ..).trans (e x trivial)
  obtain ⟨N,h⟩ := Correction.approximate _ _ s.finitePresentation_appTop
    (smooth _ _ sm)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro X B _ r reg q hq x hx
  let t := r.appTop.hom p'
  rw [← rawΓ_app] at reg hq ⊢
  have rt : IsRegular t := by
    rw [Commute.isRegular_iff (.all _)]
    intro a b eq
    refine inj _ (funext fun x => (reg x).1 ?_)
    dsimp only
    rw [← Pi.mul_apply, ← Pi.mul_apply, ← map_mul, ← map_mul]
    exact congr( rawΓ X $(eq) x )
  have := hq.closed
  have sur := (IsClosedImmersion.isAffine_surjective_of_isAffine q).2
  rw [← map_pow] at hq
  obtain ⟨R,φ,y,hh,hy,u⟩ := h _ q.appTop x.appTop rt sur
    (fun a ha => (pow_dvd_pow t hn).trans (dvd_ker _ _ hq _ ha))
    (by rw [← comp_appTop, hx, comp_appTop])
  refine ⟨_, morph φ,morph y,(hood hh).1,(hood hh).2,ext_of_isAffine ?_,?_⟩
  · rw [comp_appTop,comp_appTop,morph_app,morph_app,← Category.assoc,hy,Category.assoc]
  intro T a b e z
  apply ext_of_isAffine
  rw [comp_appTop,comp_appTop,morph_app,Category.assoc]
  apply u
  · rw [← Category.assoc, ← morph_app, ← comp_appTop,e,comp_appTop]
  · rw [← Category.assoc, ← morph_app, ← comp_appTop]
    exact inj _ (by rw [rawΓ_app,z,map_zero])

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD

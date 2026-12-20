module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Window
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Flat.EquationalCriterion
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Algebra
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-! Representation of affine windows in a Weil restriction. -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p : Z ⟶ Y}

namespace Affine

open scoped TensorProduct
open Algebra.TensorProduct

local notation "π" R:max A:max => Sp.map (algebraMap R A)
local notation "Specₐ " φ:arg => Sp.map (AlgHom.toRingHom φ)

variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D] [Algebra R S] [Algebra S D]
  {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

variable {i : Sp R ⟶ X} {j : Sp S ⟶ Y} {k : Sp D ⟶ Z}

structure Frame (f : Y ⟶ X) (p : Z ⟶ Y)
    (i : Sp R ⟶ X) (j : Sp S ⟶ Y) (k : Sp D ⟶ Z) : Prop where
  sq : IsPullback (π R S) j i f
  over : k ≫ p = π S D ≫ j

namespace Frame

variable (h : Frame f p i j k)

private lemma exists_alg (g : Sp B ⟶ Sp A) (e : g ≫ π R A = π R B) :
    ∃ φ : A →ₐ[R] B, Specₐ φ = g := by
  rw [← Sp.map_pre g, ← Sp.map_comp] at e
  replace e := congrArg Sp.pre e
  rw [Sp.pre_map, Sp.pre_map] at e
  exact ⟨⟨Sp.pre g,RingHom.congr_fun e⟩, Sp.map_pre g⟩

@[reassoc]
private lemma spec_over (φ : A →ₐ[R] B) :
    Specₐ φ ≫ π R A = π R B := by rw [← Sp.map_comp]; simp

private abbrev g (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] : Sp (S ⊗[R] A) ⟶ Sp A :=
  Specₐ includeRight

include h in
private lemma pb (A : Type) [CommRing A] [Algebra R A] :
    IsPullback (g R S A) (π S _ ≫ j) (π R A ≫ i) f :=
  (Sp.pb_tensor R S A).flip.paste_vert h.sq

private abbrev lift (S : Type) [CommRing S] [Algebra R S] (φ : A →ₐ[R] B) :
    S ⊗[R] A →ₐ[S] S ⊗[R] B := map (AlgHom.id _ _) φ

private lemma square (φ : A →ₐ[R] B) :
    Specₐ (lift S φ) ≫ g R S A = g R S B ≫ Specₐ φ := by
  unfold g
  rw [← Sp.map_comp, ← Sp.map_comp]
  apply congrArg Sp.map
  apply RingHom.ext
  intro a
  change (lift S φ) ((1 : S) ⊗ₜ[R] a) = (1 : S) ⊗ₜ[R] φ a
  rw [lift, map_tmul]; rfl

/-- A probe expressed by affine coordinates. -/
structure Coord (h : Frame f p i j k) (x : Probe f p (Sp A))
    (z : D →ₐ[S] S ⊗[R] A) : Prop where
  base : x.t = π R A ≫ i
  ev : x.ev (g R S A) (π S _ ≫ j) (by rw [base]; exact (h.pb A).w) = Specₐ z ≫ k

lemma coord_exists (z : D →ₐ[S] S ⊗[R] A) :
    ∃ x, h.Coord x z := by
  obtain ⟨x, ht, he⟩ := Probe.exists_ev (h.pb A) (Specₐ z ≫ k)
    (by rw [Category.assoc, h.over, spec_over_assoc])
  exact ⟨x, ht, he⟩

variable {h} {x : Probe f p (Sp A)} {z : D →ₐ[S] S ⊗[R] A}

lemma Coord.unique (hx : h.Coord x z) {y : Probe f p (Sp A)}
    (hy : h.Coord y z) : x = y :=
  Probe.ext_ev (hx.base.trans hy.base.symm) (hx.base.symm ▸ h.pb A)
    (hx.ev.trans hy.ev.symm)

lemma Coord.inj [Mono k] (hx : h.Coord x z) {z' : D →ₐ[S] S ⊗[R] A}
    (hy : h.Coord x z') : z = z' := by
  have e := congrArg Sp.pre ((cancel_mono k).mp (hx.ev.symm.trans hy.ev))
  rw [Sp.pre_map, Sp.pre_map] at e
  exact AlgHom.ext (RingHom.congr_fun e)

lemma Coord.pull (hx : h.Coord x z) (φ : A →ₐ[R] B) :
    h.Coord (x.pull (Specₐ φ)) ((lift S φ).comp z) := by
  have ht : (x.pull (Specₐ φ)).t = π R B ≫ i := by
    rw [Probe.pull_t, hx.base, spec_over_assoc]
  refine ⟨ht, ?_⟩
  rw [Probe.pull_ev, ← x.comp_ev _ _ (by rw [hx.base]; exact (h.pb A).w)
      _ (square φ) (spec_over_assoc _ j), hx.ev, ← Sp.map_comp_assoc]
  rfl

variable [IsFinite f] [IsOpenImmersion i] [IsOpenImmersion k]

local notation "Ω" => window f p i.opensRange k.opensRange

lemma Coord.lands (hx : h.Coord x z) : (Ω).locus x = ⊤ := by
  refine (window_full_iff x (hx.base.symm ▸ h.pb A) _ _).mpr ?_
  rw [hx.ev, hx.base]
  exact ⟨by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩, by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩⟩

variable (h)

lemma of_lands {C : Type} [CommRing C] (y : Probe f p (Sp C))
    (hy : (Ω).locus y = ⊤) :
    ∃ (_ : Algebra R C) (w : D →ₐ[S] S ⊗[R] C), h.Coord y w := by
  have hi : Set.range y.t ⊆ Set.range i :=
    ((window_full_iff y (.of_hasPullback ..) _ _).mp hy).1
  let : Algebra R C := (Sp.pre (IsOpenImmersion.lift i y.t hi)).toAlgebra
  have ht : y.t = π R C ≫ i := by
    change _ = Sp.map (Sp.pre _) ≫ _
    rw [Sp.map_pre, IsOpenImmersion.lift_fac]
  have sq : IsPullback (g R S C) (π S _ ≫ j) y.t f := ht.symm ▸ h.pb C
  let a := y.ev _ _ sq.w
  have ha : Set.range a ⊆ Set.range k := ((window_full_iff y sq _ _).mp hy).2
  let v := IsOpenImmersion.lift k a ha
  have hv : v ≫ k = a := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion j := MorphismProperty.of_isPullback h.sq inferInstance
  obtain ⟨w, hw⟩ := exists_alg (R := S) v (by
    rw [← cancel_mono j, Category.assoc, ← h.over, ← Category.assoc, hv]
    exact y.ev_over ..)
  exact ⟨_, w, ht, by rw [hw, hv]⟩

variable {h}

lemma Coord.chart (hx : h.Coord x z)
    (hz : ∀ {C : Type} [CommRing C] [Algebra R C] (w : D →ₐ[S] S ⊗[R] C),
      ∃! φ : A →ₐ[R] C, (lift S φ).comp z = w) :
    OpenAtlas.Chart Ω x := by
  have affine {C : Type} [CommRing C] (y : Probe f p (Sp C)) (hy : (Ω).locus y = ⊤) :
      ∃! a, x.pull a = y := by
    obtain ⟨_, w, hw⟩ := h.of_lands y hy
    obtain ⟨φ, hφ, hh⟩ := hz w
    refine ⟨Specₐ φ, hw.unique (hφ ▸ hx.pull φ) |>.symm, ?_⟩
    intro a ha
    obtain ⟨ψ, rfl⟩ := exists_alg (R := R) a (by
      rw [← cancel_mono i, Category.assoc, ← hx.base, ← hw.base]
      exact congrArg Probe.t ha)
    rw [hh ψ ((ha ▸ hx.pull ψ).inj hw)]
  refine OpenAtlas.Chart.of_affine (isSheaf ..) hx.lands ?_
  intro T _ y hy
  change Probe f p T at y
  change ∃! a, x.pull a = y
  let e : T ≅ Sp Γ(T, ⊤) := T.isoSpec
  obtain ⟨a, ha, hh⟩ := affine (y.pull e.inv) (OpenAtlas.locus_map_eq_top hy e.inv)
  refine ⟨e.hom ≫ a, ?_, ?_⟩
  · change x.pull _ = y
    rw [← Probe.pull_pull, ha, Probe.pull_pull, Iso.hom_inv_id, Probe.pull_id]
  · intro b hb
    rw [← cancel_epi e.inv, Iso.inv_hom_id_assoc]
    exact hh _ ((x.pull_pull ..).symm.trans (by rw [hb]))

variable (h) [IsLocallyNoetherian X] [Flat f] [LocallyOfFiniteType p]
include h

lemma chart :
    ∃ (T : Scheme) (x : Probe f p T),
      IsAffine T ∧ LocallyOfFiniteType x.t ∧ OpenAtlas.Chart Ω x := by
  have : IsNoetherianRing R :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion i)
  have fin : IsFinite (π R S) := MorphismProperty.of_isPullback h.sq.flip inferInstance
  have fl : Flat (π R S) := MorphismProperty.of_isPullback h.sq.flip inferInstance
  have : Module.Finite R S := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp fin)
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp fl)
  have := Module.finitePresentation_of_finite R S
  have : Module.Projective R S := Module.Flat.projective_of_finitePresentation
  have : LocallyOfFiniteType (π S D ≫ j) := by rw [← h.over]; infer_instance
  have : Algebra.FiniteType S D := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp (locallyOfFiniteType_of_comp (π S D) j))
  obtain ⟨C, _, _, hc, z, hz⟩ := Res.Algebra.exists_universal R S D
  have : LocallyOfFiniteType (π R C) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hc)
  obtain ⟨w, hw⟩ := h.coord_exists z
  exact ⟨_, w, inferInstance, by rw [hw.base]; infer_instance, hw.chart hz⟩

end Frame
end Affine

public theorem affine_chart [IsLocallyNoetherian X] (f : Y ⟶ X) (p : Z ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFiniteType p]
    {V : X.Opens} {W : Z.Opens}
    (hv : IsAffineOpen V) (hw : IsAffineOpen W) (h : W ≤ p ⁻¹ᵁ f ⁻¹ᵁ V) :
    ∃ (T : Scheme.{0}) (x : Probe f p T),
      IsAffine T ∧ LocallyOfFiniteType x.t ∧ OpenAtlas.Chart (window f p V W) x := by
  have hj : IsAffineOpen (f ⁻¹ᵁ V) := hv.preimage f
  let := (f.appLE V _ le_rfl).hom.toAlgebra
  let := (p.appLE _ _ h).hom.toAlgebra
  have H : Affine.Frame f p hv.fromSpec hj.fromSpec hw.fromSpec := by
    constructor
    · exact IsOpenImmersion.isPullback _ _ _ _
        (hv.SpecMap_appLE_fromSpec f hj le_rfl).symm
        (by rw [hv.opensRange_fromSpec, hj.opensRange_fromSpec])
    · exact (hj.SpecMap_appLE_fromSpec p hw h).symm
  simpa only [hv.opensRange_fromSpec, hw.opensRange_fromSpec] using H.chart

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res

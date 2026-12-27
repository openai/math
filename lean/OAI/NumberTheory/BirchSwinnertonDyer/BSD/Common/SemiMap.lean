module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Functoriality of semi-abelian presentations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {K : Type} [Field K]

lemma scheme_ext_kernel {X Y Z : Scheme.{0}} [Scheme.IsSeparated Y] {f g : X ⟶ Y}
    (i : Z ⟶ X) (hi : i.ker = ⊥) (h : i ≫ f = i ≫ g) : f = g := by
  have : IsIso (equalizer.ι f g) := by
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply le_bot_iff.mp
    rw [← hi, ← equalizer.lift_ι i h]
    exact Scheme.Hom.le_ker_comp _ _
  exact (cancel_epi (equalizer.ι f g)).mp (equalizer.condition f g)

set_option backward.isDefEq.respectTransparency false in
lemma ker_spMap_of_injective {i : S →+* T} (hi : Function.Injective i) :
    (spMap i).ker = ⊥ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply]
  apply (RingHom.injective_iff_ker_eq_bot _).mp
  intro x y e
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).hom).1
  apply hi
  let a := CommRingCat.ofHom i
  change ((Scheme.ΓSpecIso _).hom ≫ a) x = ((Scheme.ΓSpecIso _).hom ≫ a) y
  rw [← Scheme.ΓSpecIso_naturality]
  exact congrArg (Scheme.ΓSpecIso (.of T)).hom e

namespace Sch

variable (X : Sch R) {a : R →+* S}

lemma map_injective_sep [IsSeparated X.scheme.hom] {i : S →+* T} {b : R →+* T}
    (hi : Function.Injective i) (w : i.comp a = b) : Function.Injective (X.map i w) := by
  have : X.scheme.left.IsSeparated := by
    constructor; rw [← terminal.comp_from X.scheme.hom]; infer_instance
  intro x y e
  exact X.probe_injective (scheme_ext_kernel _ (ker_spMap_of_injective hi) (by
    rw [← probe_map i w, ← probe_map i w, e]))

variable [IsDomain S] [ValuationRing S] [Algebra S K] [IsFractionRing S K] {b : R →+* K}

set_option backward.isDefEq.respectTransparency false in
lemma map_surjective_valuation [h : UniversallyClosed X.scheme.hom]
    (w : (algebraMap S K).comp a = b) :
    Function.Surjective (X.map (algebraMap S K) w) := by
  intro x
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  let v : ValuativeCommSq X.scheme.hom :=
    { R := S, K := K, i₁ := X.probe x, i₂ := spMap a
      commSq := ⟨(probe_over _).trans (by rw [← w, spMap_comp]; rfl)⟩ }
  obtain ⟨⟨⟨l,hl,h'⟩⟩⟩ := h.left v
  obtain ⟨y,e⟩ := exists_probe_of_over (f := a) l h'
  exact ⟨y,X.probe_injective (by rw [probe_map, e]; exact hl)⟩

lemma map_bijective_valuation [IsProper X.scheme.hom]
    (w : (algebraMap S K).comp a = b) :
    Function.Bijective (X.map (algebraMap S K) w) :=
  ⟨X.map_injective_sep (IsFractionRing.injective S K) w, X.map_surjective_valuation w⟩

end Sch

namespace GS

lemma map_injective_sep (X : GS R) [X.Separated] {a : R →+* S} {i : S →+* T} {b : R →+* T}
    (hi : Function.Injective i) (w : i.comp a = b) : Function.Injective (X.map i w) :=
  @Sch.map_injective_sep _ _ _ _ _ _ X.space _ (inferInstanceAs (IsSeparated X.scheme.hom))
    _ _ hi w

lemma map_bijective_valuation (X : GS R) [IsProper X.scheme.hom]
    [IsDomain S] [ValuationRing S] [Algebra S K] [IsFractionRing S K]
    {a : R →+* S} {b : R →+* K} (w : (algebraMap S K).comp a = b) :
    Function.Bijective (X.map (algebraMap S K) w) :=
  letI : IsProper X.space.scheme.hom := inferInstanceAs (IsProper X.scheme.hom)
  X.space.map_bijective_valuation w

section

variable {A : GS K} [A.IsAV]

/-- If scaling by c is induced by a valuation-ring endomorphism acting trivially after
specialization, then c maps to zero. Apply to formal rescaling. -/
private lemma gm_rescale (u : Gm K ⟶ A) (c : Kˣ)
    [IsDomain S] [ValuationRing S] (F : Type) [Field F] [Algebra S F] [IsFractionRing S F]
    (a : K →+* S) (q : S →+* K) (qa : q.comp a = .id K)
    (σ : S →+* S) (σa : σ.comp a = a) (qσ : q.comp σ = q) (hσ : Function.Injective σ)
    (t : S) (ht : t ≠ 0) (e : σ t = a c * t) :
    u.app (.id K) (Additive.ofMul c) = 0 := by
  let i := algebraMap S F
  have hi := IsFractionRing.injective S F
  let b := i.comp a
  let τ : F →+* F := IsFractionRing.map hσ
  have w : τ.comp i = i.comp σ := by
    ext x; change IsFractionRing.map (K := F) (L := F) hσ (algebraMap S F x) = _
    unfold IsFractionRing.map; rw [IsLocalization.map_eq]; rfl
  have τb : τ.comp b = b := by
    rw [show b = i.comp a from rfl, ← RingHom.comp_assoc, w, RingHom.comp_assoc, σa]
  let c' : (Gm K).pt (.id K) := Additive.ofMul c
  let t' : (Gm K).pt b := Additive.ofMul (Units.mk0 (i t) ((map_ne_zero_iff i hi).mpr ht))
  have e' : (Gm K).map τ τb t' = (Gm K).map b rfl c' + t' := by
    apply Additive.toMul.injective
    apply Units.ext
    change τ (i t) = i (a c) * i t
    rw [← map_mul, ← e]; exact DFunLike.congr_fun w t

  have bij := A.map_bijective_valuation (a := a) (b := b) rfl
  obtain ⟨x,hx⟩ := bij.2 (u.app b t')
  change A.map i rfl x = u.app b t' at hx
  have k : A.map σ σa x = A.map a rfl (u.app _ c') + x := by
    apply bij.1
    change A.map i rfl _ = A.map i rfl _
    have m := Sch.map_square (X := A.space) (hi := rfl) (hj := σa)
      (ha := τb) (hb := rfl) w x
    change A.map τ τb (A.map i rfl x) = A.map i rfl (A.map σ σa x) at m
    rw [← m, map_add, hx, ← u.naturality, e', map_add]
    exact congrArg (· + u.app b t') ((u.naturality b rfl c').trans
      (A.map_map a rfl i rfl (u.app _ c')).symm)
  have l : A.map q qa x = u.app _ c' + A.map q qa x := by
    have m : A.map q qa (A.map σ σa x) = A.map q qa x := by
      rw [map_map]; exact A.map_congr qσ _
    rw [k, map_add] at m
    exact m.symm.trans (congrArg (· + A.map q qa x)
      ((A.map_map_eq (hi := rfl) (hj := qa) (hij := rfl) qa (u.app _ c')).trans
        (A.map_id _)))
  exact (add_right_cancel (l.symm.trans (zero_add _).symm))

open PowerSeries in
lemma gm_app_zero (u : Gm K ⟶ A) (c : (Gm K).pt (.id K)) :
    u.app (.id K) c = 0 := by
  let d : Kˣ := Additive.toMul c
  refine gm_rescale u d (FractionRing (PowerSeries K)) C constantCoeff (by ext; simp)
    (rescale (d : K)) ?_ ?_ (rescale_injective d.ne_zero) X X_ne_zero (rescale_X _)
  · ext r n
    simp only [RingHom.coe_comp, Function.comp_apply, coeff_rescale, coeff_C]
    split_ifs with h; · simp [h]
    exact mul_zero _
  · ext x
    simp only [RingHom.coe_comp, Function.comp_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale, pow_zero, one_mul]

private lemma gm_zero_ac [IsAlgClosed K] (u : Gm K ⟶ A) : u = 0 := by
  have : GeometricallyIntegral (Gm K).scheme.hom := Gm.geomInt
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (Gm K).scheme.hom
  apply (forgetSpace K).map_injective
  exact @Sch.hom_ext_ac _ _ _ (Gm K).space A.space
    (inferInstanceAs (LocallyOfFiniteType (Gm K).scheme.hom))
    (inferInstanceAs (LocallyOfFiniteType A.scheme.hom))
    (inferInstanceAs (AlgebraicGeometry.IsReduced (Gm K).scheme.left))
    (inferInstanceAs (IsSeparated A.scheme.hom)) _ _ (gm_app_zero u)

private lemma split_zero_ac [IsAlgClosed K] {D : GS K} (h : D.Split) (u : D ⟶ A) : u = 0 := by
  obtain ⟨n,⟨e⟩⟩ := h
  rw [← cancel_epi e.inv, comp_zero, ← Category.id_comp (e.inv ≫ u),
    ← pi_total, Preadditive.sum_comp]
  exact Finset.sum_eq_zero (fun i _ => by
    rw [Category.assoc, gm_zero_ac (piι (fun _ => Gm K) i ≫ e.inv ≫ u), comp_zero])

lemma from_torus_zero {D : GS K} [h : D.IsTorus] (u : D ⟶ A) : u = 0 := by
  let a := algebraMap K (AlgebraicClosure K)
  exact bc_injective_ff (ff_field a) (split_zero_ac (h.geometric_split a) (u.bc a))

end

section

variable {D G A D' G' A' D'' G'' A'' : GS K}
  {i : D ⟶ G} {p : G ⟶ A} {i' : D' ⟶ G'} {p' : G' ⟶ A'} {i'' : D'' ⟶ G''} {p'' : G'' ⟶ A''}
  [D.IsTorus] [A'.IsAV]

namespace SmoothExact

lemma exists_map (h : SmoothExact i p) (h' : SmoothExact i' p') (u : G ⟶ G') :
    ∃ (v : D ⟶ D') (w : A ⟶ A'), i ≫ u = v ≫ i' ∧ u ≫ p' = p ≫ w := by
  obtain ⟨v,hv⟩ := h'.fpqc.lift (i ≫ u) (from_torus_zero _)
  obtain ⟨w,hw⟩ := h.fpqc.desc (u ≫ p') (from_torus_zero _)
  exact ⟨v,w,hv.symm,hw.symm⟩

variable (h : SmoothExact i p) (h' : SmoothExact i' p')

def torusMap (u : G ⟶ G') : D ⟶ D' := (h.exists_map h' u).choose

def avMap (u : G ⟶ G') : A ⟶ A' := (h.exists_map h' u).choose_spec.choose

lemma torusMap_comp_i (u : G ⟶ G') :
    h.torusMap h' u ≫ i' = i ≫ u :=
  (h.exists_map h' u).choose_spec.choose_spec.1.symm

lemma comp_avMap (u : G ⟶ G') :
    p ≫ h.avMap h' u = u ≫ p' :=
  (h.exists_map h' u).choose_spec.choose_spec.2.symm

lemma torusMap_eq {u : G ⟶ G'} {v : D ⟶ D'} (e : v ≫ i' = i ≫ u) :
    h.torusMap h' u = v := by
  have := h'.mono
  rw [← cancel_mono i', torusMap_comp_i, e]

lemma avMap_eq {u : G ⟶ G'} {w : A ⟶ A'} (e : p ≫ w = u ≫ p') :
    h.avMap h' u = w := by
  have := h.epi
  rw [← cancel_epi p, comp_avMap, e]

@[simp] lemma torusMap_id [A.IsAV] : h.torusMap h (𝟙 G) = 𝟙 D :=
  torusMap_eq _ _ (by simp)

@[simp] lemma avMap_id [A.IsAV] : h.avMap h (𝟙 G) = 𝟙 A :=
  avMap_eq _ _ (by simp)

def torusMapAddHom : (G ⟶ G') →+ (D ⟶ D') :=
  AddMonoidHom.mk' (h.torusMap h') (fun _ _ => torusMap_eq _ _ (by simp [torusMap_comp_i]))

def avMapAddHom : (G ⟶ G') →+ (A ⟶ A') :=
  AddMonoidHom.mk' (h.avMap h') (fun _ _ => avMap_eq _ _ (by simp [comp_avMap]))

variable [D'.IsTorus] [A''.IsAV] (h'' : SmoothExact i'' p'')

lemma torusMap_comp (u : G ⟶ G') (v : G' ⟶ G'') :
    h.torusMap h'' (u ≫ v) = h.torusMap h' u ≫ h'.torusMap h'' v :=
  torusMap_eq _ _ (by rw [Category.assoc, torusMap_comp_i, ← Category.assoc,
    torusMap_comp_i, Category.assoc])

lemma avMap_comp (u : G ⟶ G') (v : G' ⟶ G'') :
    h.avMap h'' (u ≫ v) = h.avMap h' u ≫ h'.avMap h'' v :=
  avMap_eq _ _ (by rw [← Category.assoc, comp_avMap, Category.assoc,
    comp_avMap, Category.assoc])

variable [A.IsAV]

def torusMapIso (e : G ≅ G') : D ≅ D' where
  hom := h.torusMap h' e.hom
  inv := h'.torusMap h e.inv
  hom_inv_id := by rw [← torusMap_comp]; simp
  inv_hom_id := by rw [← torusMap_comp]; simp

def avMapIso (e : G ≅ G') : A ≅ A' where
  hom := h.avMap h' e.hom
  inv := h'.avMap h e.inv
  hom_inv_id := by rw [← avMap_comp]; simp
  inv_hom_id := by rw [← avMap_comp]; simp

end SmoothExact

end

end GS

set_option backward.isDefEq.respectTransparency false in
lemma affine_ext_point {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [IsAffine Y]
    (f : X ⟶ Spec (.of K)) [UniversallyClosed f] (x : Spec (.of K) ⟶ X)
    {u v : X ⟶ Y} (h : x ≫ u = x ≫ v) : u = v := by
  apply ext_of_isAffine
  have h' : u.appTop ≫ x.appTop = v.appTop ≫ x.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h]
  let := (isField_of_universallyClosed K f).toField
  ext s
  exact x.appTop.hom.injective (congr($(h') s))

namespace Sch

lemma affine_ext_point {X Y : Sch K} [AlgebraicGeometry.IsIntegral X.scheme.left]
    [UniversallyClosed X.scheme.hom] [IsAffine Y.scheme.left] (x : X.pt (.id K))
    {u v : X ⟶ Y} (h : u.app _ x = v.app _ x) : u = v := by
  apply (toOver K).map_injective
  ext1
  exact Common.affine_ext_point X.scheme.hom (X.probe x)
    ((probe_app u x).symm.trans ((congrArg Y.probe h).trans (probe_app v x)))

end Sch

namespace GS

variable {A D : GS K} [A.IsAV]

lemma to_affine_zero [hd : IsAffine D.scheme.left] (u : A ⟶ D) : u = 0 := by
  apply (forgetSpace K).map_injective
  exact @Sch.affine_ext_point _ _ A.space D.space
    (GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.scheme.hom)
    (inferInstanceAs (UniversallyClosed A.scheme.hom)) hd
    (0 : A.pt (.id K)) _ _ (map_zero (u.app (.id K)))

lemma Gm.isAffine : IsAffine (Gm R).scheme.left := by
  have : IsAffine (Gm.model R).obj.left :=
    inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial R))))
  have := (Sch.prop_model_iff (@IsAffineHom) (Gm.model R) (Gm R).model).mp inferInstance
  exact isAffine_of_isAffineHom (Gm R).model.obj.hom

private lemma to_split_zero (h : D.Split) (u : A ⟶ D) : u = 0 := by
  obtain ⟨n,⟨e⟩⟩ := h
  have := Gm.isAffine (R := K)
  rw [← cancel_mono e.hom, zero_comp]
  apply pi_ext; intro i
  rw [zero_comp]
  exact to_affine_zero _

lemma to_torus_zero [h : D.IsTorus] (u : A ⟶ D) : u = 0 := by
  let a := algebraMap K (AlgebraicClosure K)
  exact bc_injective_ff (ff_field a) (to_split_zero (h.geometric_split a) (u.bc a))

variable {G D' G' A' : GS K} {i : D ⟶ G} {p : G ⟶ A} {i' : D' ⟶ G'} {p' : G' ⟶ A'}
  [D'.IsTorus]

lemma SmoothExact.hom_ext (h : SmoothExact i p) (h' : SmoothExact i' p') {f g : G ⟶ G'}
    (left : i ≫ f = i ≫ g) (right : f ≫ p' = g ≫ p') : f = g := by
  obtain ⟨d,hd⟩ := h.fpqc.desc (f-g) (by simp [left])
  have := h.epi
  obtain ⟨t,ht⟩ := h'.fpqc.lift d (by
    rw [← cancel_epi p, ← Category.assoc, hd]
    simp [right])
  exact sub_eq_zero.mp (by rw [← hd, ← ht, to_torus_zero t, zero_comp, comp_zero])

lemma SmoothExact.map_ext [D.IsTorus] [A'.IsAV] (h : SmoothExact i p) (h' : SmoothExact i' p')
    {f g : G ⟶ G'} (left : h.torusMap h' f = h.torusMap h' g)
    (right : h.avMap h' f = h.avMap h' g) : f = g :=
  h.hom_ext h' (by rw [← h.torusMap_comp_i h', ← h.torusMap_comp_i h', left])
    (by rw [← h.comp_avMap h', ← h.comp_avMap h', right])

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

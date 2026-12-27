module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Affine space and smooth charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory MvPolynomial

set_option autoImplicit false

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {ι : Type}

namespace AffineSpace

def equiv (f : R →+* T) : (ι → T) ≃ (spec (C (σ := ι))).pt f where
  toFun x := ⟨eval₂Hom f x, by ext; simp⟩
  invFun j i := j.val (X i)
  left_inv x := funext fun _ => by simp
  right_inv j := Subtype.ext (ringHom_ext
    (fun r => by simpa using RingHom.congr_fun j.property.symm r) (fun i => by simp))

end AffineSpace

/-- Affine space. Points are definitionally coordinate vectors. -/
@[instance_reducible]
def affineSpace (R : Type) [CommRing R] (ι : Type) : Sch R where
  pt {T} _ _ := ι → T
  map j _ x := j ∘ x
  representable := ⟨.affine C AffineSpace.equiv (by
    intro S T _ _ f g j w x
    subst g
    exact (comp_eval₂Hom f x j).symm)⟩

namespace AffineSpace

lemma bc (a : R →+* S) (ι : Type) : (affineSpace R ι).bc a = affineSpace S ι := rfl

lemma map_apply {f : R →+* S} {g : R →+* T} (j : S →+* T) (w : j.comp f = g)
    (x : (affineSpace R ι).pt f) (i : ι) :
    (affineSpace R ι).map j w x i = j (x i) := rfl

@[instance_reducible]
def generic (R : Type) [CommRing R] (ι : Type) :
    (affineSpace R ι).pt (C (σ := ι)) := X

instance : IsIso ((affineSpace R ι).probe (generic R ι)) := by
  rw [prop_probe_iff (@IsIso _ _), isIso_scheme_iff, isIso_iff_app]
  exact fun f => (equiv f).symm.bijective

variable (R ι) in
def presentation : Algebra.SubmersivePresentation R (MvPolynomial ι R) ι Empty where
  val := X
  σ' := id
  aeval_val_σ' := by simp
  relation := Empty.elim
  span_range_relation_eq_ker := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    symm
    change RingHom.ker (aeval (R := R) (X (R := R) (σ := ι))) = ⊥
    rw [← RingHom.injective_iff_ker_eq_bot]
    rw [aeval_X_left]
    exact Function.injective_id
  map := Empty.elim
  map_inj := Function.injective_of_subsingleton _
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty, map_one]
    exact isUnit_one

lemma standard_C [Finite ι] :
    RingHom.IsStandardSmoothOfRelativeDimension (Nat.card ι) (C (R := R) (σ := ι)) :=
  (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr
    ((presentation R ι).isStandardSmoothOfRelativeDimension
      (by simp [Algebra.Presentation.dimension]))

instance [Finite ι] :
    SmoothOfRelativeDimension (Nat.card ι) (affineSpace R ι).scheme.hom := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _)
    ((affineSpace R ι).probe (generic R ι)), probe_over]
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)).mpr
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ standard_C

instance (n : ℕ) : SmoothOfRelativeDimension n (affineSpace R (Fin n)).scheme.hom := by
  simpa using (inferInstance :
    SmoothOfRelativeDimension (Nat.card (Fin n)) (affineSpace R (Fin n)).scheme.hom)

instance [Finite ι] : Smooth (affineSpace R ι).scheme.hom :=
  SmoothOfRelativeDimension.smooth (Nat.card ι) _

variable {a : R →+* S}

lemma probe_eq (x : (affineSpace R ι).pt a) :
    (affineSpace R ι).probe x =
      spMap (eval₂Hom a x) ≫ (affineSpace R ι).probe (generic R ι) := by
  rw [← probe_map _ (show (eval₂Hom a x).comp C = a by ext; simp)]
  congr 1
  exact funext fun i => by rw [map_apply]; simp [generic]

lemma etale_probe_iff (x : (affineSpace R ι).pt a) :
    Etale ((affineSpace R ι).probe x) ↔ (eval₂Hom a x).Etale := by
  rw [probe_eq, MorphismProperty.cancel_right_of_respectsIso (@Etale)]
  exact HasRingHomProperty.Spec_iff (P := @Etale)

end AffineSpace

variable {Y Z : Sch R} {f : R →+* S} {n : ℕ}

namespace AffChart

variable (d : Y.AffChart) (ι)

abbrev polyBase : R →+* MvPolynomial ι d.S := C.comp d.a

abbrev polyPt : (Y.prod (affineSpace R ι)).pt (d.polyBase ι) :=
  (Y.map C rfl d.pt, X)

lemma polyPt_square : PtPullback (specMap (a := d.a) (b := d.polyBase ι) C rfl)
    ((Y.prod (affineSpace R ι)).ofPt (d.polyPt ι))
    d.hom (Y.prodFst (affineSpace R ι)) where
  w := by rw [hom, specMap_ofPt, ofPt_comp]; rfl
  ext {S} _ f z z' h₁ h₂ := by
    refine Subtype.ext (ringHom_ext (fun s => ?_) (fun i => ?_))
    · exact congrArg (fun t => t.val s) h₁
    · exact congrArg (fun t => t.2 i) h₂
  lift x y h := by
    let k := eval₂Hom x.val y.2
    have e : k.comp C = x.val := by ext; simp [k]
    refine ⟨⟨k, by rw [polyBase, ← RingHom.comp_assoc, e, x.property]⟩, Subtype.ext e,
      Prod.ext ?_ (funext fun i => show k (X i) = _ from by simp [k])⟩
    exact (Y.map_map_eq e d.pt).trans h

/-- Product with affine space. -/
@[instance_reducible]
def poly : (Y.prod (affineSpace R ι)).AffChart where
  S := MvPolynomial ι d.S
  a := d.polyBase ι
  pt := d.polyPt ι
  openImmersion := by
    rw [prop_probe_iff (@IsOpenImmersion)]
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (d.polyPt_square ι).scheme inferInstance

variable {ι}

lemma eval_poly_comp {y : Y.pt f} (hy : d.contains y) (v : ι → S) :
    (eval₂Hom (d.lift hy) v).comp (d.poly ι).a = f := by
  have e : (eval₂Hom (d.lift hy) v).comp C = d.lift hy := by ext; simp
  change ((eval₂Hom _ _).comp C).comp d.a = _
  rw [e, lift_a]

lemma map_eval_poly {y : Y.pt f} (hy : d.contains y) (v : ι → S) :
    (Y.prod _).map _ (d.eval_poly_comp hy v) (d.poly ι).pt = (y,v) := by
  have e : (eval₂Hom (d.lift hy) v).comp C = d.lift hy := by ext; simp
  exact Prod.ext ((Y.map_map_eq e d.pt).trans (d.map_lift hy))
    (funext fun i => show eval₂Hom _ _ (X i) = _ from by simp)

lemma poly_contains {y : Y.pt f} (hy : d.contains y) (v : ι → S) :
    (d.poly ι).contains (y,v) := by
  rw [← d.map_eval_poly hy v]
  exact AffChart.contains_map_pt ..

lemma poly_lift {y : Y.pt f} (hy : d.contains y) (v : ι → S) :
    (d.poly ι).lift (d.poly_contains hy v) = eval₂Hom (d.lift hy) v :=
  (d.poly ι).map_inj ((AffChart.map_lift _ _).trans (d.map_eval_poly hy v).symm)

lemma poly_etale {y : Y.pt f} (hy : d.contains y) (v : ι → S) :
    Etale ((Y.prod (affineSpace R ι)).probe (y,v)) ↔ (eval₂Hom (d.lift hy) v).Etale := by
  rw [← d.poly_lift hy v]
  constructor
  · exact (d.poly ι).ringProp_lift _ (@Etale)
  · intro h
    rw [← (d.poly ι).probe_lift (d.poly_contains hy v)]
    have : Etale (spMap ((d.poly ι).lift (d.poly_contains hy v))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h
    infer_instance

variable (c : Z.AffChart)

/-- Morphism from chart to affine space given by coordinate functions. -/
abbrev toAffine (v : ι → c.S) : spec c.a ⟶ affineSpace R ι :=
  (affineSpace R ι).ofPt v

/-- Morphism to relative affine space. -/
abbrev toRelative (u : Z ⟶ Y) (v : ι → c.S) :
    spec c.a ⟶ Y.prod (affineSpace R ι) :=
  prodLift (c.hom ≫ u) (c.toAffine v)

lemma etale_toAffine_iff (v : ι → c.S) :
    Etale (c.toAffine v).scheme.left ↔ (eval₂Hom c.a v).Etale :=
  (prop_probe_iff (@Etale) _).symm.trans (AffineSpace.etale_probe_iff _)

variable {c d}

lemma MapsTo.etale_toRelative_iff {u : Z ⟶ Y} (h : c.MapsTo u d) (v : ι → c.S) :
    Etale (c.toRelative u v).scheme.left ↔ (eval₂Hom h.map v).Etale := by
  have e : c.toRelative u v = (Y.prod _).ofPt (u.app _ c.pt, v) := by
    rw [toRelative, hom, ofPt_comp]
    rfl
  rw [e, ← prop_probe_iff (@Etale)]
  exact d.poly_etale h v

end AffChart

lemma exists_eval_etale (h : f.IsStandardSmoothOfRelativeDimension n) :
    ∃ v : Fin n → S, (eval₂Hom f v).Etale := by
  obtain ⟨k,hk,h⟩ := h.exists_etale_mvPolynomial
  subst f
  refine ⟨k ∘ X, ?_⟩
  have : eval₂Hom (k.comp C) (k ∘ X) = k := by ext <;> simp
  rwa [this]

lemma exists_n_standard (h : f.IsStandardSmooth) :
    ∃ n, f.IsStandardSmoothOfRelativeDimension n := by
  let := f.toAlgebra
  change Algebra.IsStandardSmooth R S at h
  obtain ⟨_,_,_,_,⟨P⟩⟩ := h.out
  exact ⟨_, P.isStandardSmoothOfRelativeDimension rfl⟩

namespace AffChart

variable [IsLocalRing S] {x : Z.pt f} {c : Z.AffChart}

lemma exists_standard [h : Smooth Z.scheme.hom] (hx : c.contains x) :
    ∃ (b : Z.AffChart) (n : ℕ), b.contains x ∧ b ≤ c ∧
      b.a.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨b,hx,hle,hb⟩ := exists_refine hx
    (RingHom.smooth_iff_locally_isStandardSmooth.mp c.smooth)
  obtain ⟨n,e⟩ := exists_n_standard hb
  exact ⟨_,_,hx,hle,e⟩

lemma exists_standard_dim (n : ℕ) [h : SmoothOfRelativeDimension n Z.scheme.hom]
    (hx : c.contains x) :
    ∃ b : Z.AffChart, b.contains x ∧ b ≤ c ∧ b.a.IsStandardSmoothOfRelativeDimension n :=
  exists_refine hx (c.ringProp (@SmoothOfRelativeDimension _) h)

variable {u : Z ⟶ Y} {d : Y.AffChart}

lemma MapsTo.exists_standard [h : Smooth u.scheme.left]
    (hc : c.MapsTo u d) (hx : c.contains x) :
    ∃ (b : Z.AffChart) (hb : b.MapsTo u d) (n : ℕ),
      b.contains x ∧ b ≤ c ∧ hb.map.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨b,hb,hx,hle,e⟩ := hc.exists_refine hx
    (RingHom.smooth_iff_locally_isStandardSmooth.mp (hc.ringProp (@Smooth) h))
  obtain ⟨n,e⟩ := exists_n_standard e
  exact ⟨_,_,_,hx,hle,e⟩

lemma MapsTo.exists_standard_dim (n : ℕ) [h : SmoothOfRelativeDimension n u.scheme.left]
    (hc : c.MapsTo u d) (hx : c.contains x) :
    ∃ (b : Z.AffChart) (hb : b.MapsTo u d),
      b.contains x ∧ b ≤ c ∧ hb.map.IsStandardSmoothOfRelativeDimension n :=
  hc.exists_refine hx (hc.ringProp (@SmoothOfRelativeDimension _) h)

end AffChart

variable [IsLocalRing S]

lemma exists_etale_chart (Z : Sch R)
    [Smooth Z.scheme.hom] (x : Z.pt f) :
    ∃ (c : Z.AffChart) (n : ℕ) (v : Fin n → c.S), c.contains x ∧
      Etale (c.toAffine v).scheme.left := by
  obtain ⟨c,hx⟩ := Z.exists_affChart_contains x
  obtain ⟨b,n,hx,-,e⟩ := AffChart.exists_standard hx
  obtain ⟨v,hv⟩ := exists_eval_etale e
  exact ⟨b,n,v,hx,(b.etale_toAffine_iff v).mpr hv⟩

lemma NatHom.exists_etale_chart (u : Z ⟶ Y)
    [Smooth u.scheme.left] (x : Z.pt f) :
    ∃ (c : Z.AffChart) (n : ℕ) (v : Fin n → c.S), c.contains x ∧
      Etale (c.toRelative u v).scheme.left := by
  obtain ⟨d,hd⟩ := Y.exists_affChart_contains (u.app f x)
  obtain ⟨c,hx,hc⟩ := AffChart.exists_mapsTo hd
  obtain ⟨b,hb,n,hx,-,e⟩ := hc.exists_standard hx
  obtain ⟨v,hv⟩ := exists_eval_etale e
  exact ⟨b,n,v,hx,(hb.etale_toRelative_iff v).mpr hv⟩

lemma exists_etale_chart_dim (Z : Sch R) (n : ℕ)
    [SmoothOfRelativeDimension n Z.scheme.hom] (x : Z.pt f) :
    ∃ (c : Z.AffChart) (v : Fin n → c.S), c.contains x ∧
      Etale (c.toAffine v).scheme.left := by
  obtain ⟨c,hx⟩ := Z.exists_affChart_contains x
  obtain ⟨b,hx,-,e⟩ := AffChart.exists_standard_dim n hx
  obtain ⟨v,hv⟩ := exists_eval_etale e
  exact ⟨b,v,hx,(b.etale_toAffine_iff v).mpr hv⟩

lemma NatHom.exists_etale_chart_dim (u : Z ⟶ Y) (n : ℕ)
    [SmoothOfRelativeDimension n u.scheme.left] (x : Z.pt f) :
    ∃ (c : Z.AffChart) (v : Fin n → c.S), c.contains x ∧
      Etale (c.toRelative u v).scheme.left := by
  obtain ⟨d,hd⟩ := Y.exists_affChart_contains (u.app f x)
  obtain ⟨c,hx,hc⟩ := AffChart.exists_mapsTo hd
  obtain ⟨b,hb,hx,-,e⟩ := hc.exists_standard_dim n hx
  obtain ⟨v,hv⟩ := exists_eval_etale e
  exact ⟨b,v,hx,(hb.etale_toRelative_iff v).mpr hv⟩

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer

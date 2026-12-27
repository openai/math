module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
# Affine line and multiplicative group in QP
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace GeoOps

@[instance_reducible]
def gaIso (R : Type) [CommRing R] :
    (GS.Ga R).space ≅ Sch.affineSpace R Unit where
  hom := ⟨fun _ x _ => x, fun _ _ _ => rfl⟩
  inv := ⟨fun _ x => x (), fun _ _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

@[instance_reducible]
def gmIncl (R : Type) [CommRing R] : (GS.Gm R).space ⟶ (GS.Ga R).space :=
  ⟨fun _ x => (Additive.toMul x).val, fun _ _ _ => rfl⟩

def gaX (R : Type) [CommRing R] : (GS.Ga R).space.pt Polynomial.C :=
  Polynomial.X

def gmT (R : Type) [CommRing R] : (GS.Gm R).space.pt LaurentPolynomial.C :=
  Additive.ofMul (LaurentPolynomial.isUnit_T 1).unit

instance : IsIso ((GS.Ga R).space.probe (gaX R)) := by
  rw [← Sch.probe_ofPt]
  have := (Sch.isIso_scheme_iff _).mpr ((Sch.isIso_iff_app ((GS.Ga R).space.ofPt (gaX R))).mpr
    fun a => (GS.Vector.ptEquiv a).symm.bijective)
  infer_instance

instance : IsIso ((GS.Gm R).space.probe (gmT R)) := by
  rw [← Sch.probe_ofPt]
  have := (Sch.isIso_scheme_iff _).mpr ((Sch.isIso_iff_app ((GS.Gm R).space.ofPt (gmT R))).mpr
    fun a => by
      convert! ((GS.MultiplicativeGroup.ptEquiv a).symm.trans Additive.ofMul).bijective
      funext x
      exact Additive.toMul.injective (Units.ext rfl))
  infer_instance

instance : IsOpenImmersion (gmIncl R).scheme.left := by
  let j := algebraMap (Polynomial R) (LaurentPolynomial R)
  have hj : j.comp Polynomial.C = LaurentPolynomial.C := by
    ext; simp [j, LaurentPolynomial.algebraMap_eq_toLaurent]
  have H : (gmIncl R).app _ (gmT R) = (GS.Ga R).space.map j hj (gaX R) := by
    change LaurentPolynomial.T 1 = j Polynomial.X
    simp [j, LaurentPolynomial.algebraMap_eq_toLaurent]
  apply (MorphismProperty.cancel_left_of_respectsIso (@IsOpenImmersion)
    ((GS.Gm R).space.probe (gmT R)) _).mp
  rw [← Sch.probe_app, H, Sch.probe_map]
  have : IsOpenImmersion (spMap j) := .of_isLocalization Polynomial.X
  infer_instance

lemma gaAffine (R : Type) [CommRing R] : IsAffine (GS.Ga R).space.scheme.left :=
  .of_isIso (inv ((GS.Ga R).space.probe (gaX R)))

lemma gmAffine (R : Type) [CommRing R] : IsAffine (GS.Gm R).space.scheme.left :=
  .of_isIso (inv ((GS.Gm R).space.probe (gmT R)))

lemma gaSmooth (R : Type) [CommRing R] : Smooth (GS.Ga R).space.scheme.hom := by
  have := (Sch.isIso_scheme_iff (gaIso R).hom).mpr inferInstance
  rw [← Over.w (gaIso R).hom.scheme]; infer_instance

lemma gmSmooth (R : Type) [CommRing R] : Smooth (GS.Gm R).space.scheme.hom := by
  have := gaSmooth R
  rw [← Over.w (gmIncl R).scheme]; infer_instance

end GeoOps

namespace QP

variable {I J : Type} [Finite I] [Finite J]
variable {X Y Z W : QP R}

/-- The affine line. -/
@[instance_reducible]
def ga (R : Type) [CommRing R] : QP R :=
  ofAffine (GS.Ga R).space (GeoOps.gaAffine R) (GeoOps.gaSmooth R)

/-- The multiplicative group (points written additively). -/
@[instance_reducible]
def gm (R : Type) [CommRing R] : QP R :=
  ofAffine (GS.Gm R).space (GeoOps.gmAffine R) (GeoOps.gmSmooth R)

instance : IsAffine (ga R).space.scheme.left := GeoOps.gaAffine R
instance : IsAffine (gm R).space.scheme.left := GeoOps.gmAffine R

@[instance_reducible]
def gaIso (R : Type) [CommRing R] : ga R ≅ affine R Unit :=
  isoMk (GeoOps.gaIso R)

@[instance_reducible]
def gmIncl (R : Type) [CommRing R] : gm R ⟶ ga R := ⟨GeoOps.gmIncl R⟩

instance : IsOpenImmersion (gmIncl R).hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion (GeoOps.gmIncl R).scheme.left)

lemma range_gmIncl (a : R →+* S) (x : S) :
    x ∈ Set.range ((gmIncl R).hom.app a) ↔ IsUnit x :=
  ⟨fun ⟨u,e⟩ => ⟨Additive.toMul u,e⟩, fun ⟨u,e⟩ => ⟨Additive.ofMul u,e⟩⟩

lemma ga_dim (R : Type) [CommRing R] : (ga R).Dim 1 := by
  simpa using (affine_dim R Unit).of_etale (gaIso R).hom

lemma gm_dim (R : Type) [CommRing R] : (gm R).Dim 1 :=
  (ga_dim R).of_etale (gmIncl R)

@[instance_reducible]
def gaZero (R : Type) [CommRing R] : trivial R ⟶ ga R :=
  ⟨⟨fun {S} _ _ _ => (0:S), fun i _ _ => (map_zero i).symm⟩⟩

@[instance_reducible]
def gmOne (R : Type) [CommRing R] : trivial R ⟶ gm R :=
  ⟨⟨fun {S} _ _ _ => Additive.ofMul (1:Sˣ), fun i _ _ =>
    Additive.toMul.injective (Units.ext (map_one i).symm)⟩⟩

@[instance_reducible]
def gaOne (R : Type) [CommRing R] : trivial R ⟶ ga R :=
  gmOne R ≫ gmIncl R

@[instance_reducible]
def gaAdd (R : Type) [CommRing R] : (ga R).prod (ga R) ⟶ ga R :=
  ⟨⟨fun {S} _ _ x => (x.1 + x.2 : S), fun i _ _ => (map_add i _ _).symm⟩⟩

@[instance_reducible]
def gaNeg (R : Type) [CommRing R] : ga R ⟶ ga R :=
  ⟨⟨fun {S} _ _ x => (-x : S), fun i _ _ => (map_neg i _).symm⟩⟩

@[instance_reducible]
def gaMul (R : Type) [CommRing R] : (ga R).prod (ga R) ⟶ ga R :=
  ⟨⟨fun {S} _ _ x => (x.1 * x.2 : S), fun i _ _ => (map_mul i _ _).symm⟩⟩

@[instance_reducible]
def gmMul (R : Type) [CommRing R] : (gm R).prod (gm R) ⟶ gm R :=
  ⟨⟨fun {S} _ _ x => (fun a b : Additive Sˣ => a+b) x.1 x.2, fun i _ _ =>
    Additive.toMul.injective (Units.ext (map_mul i _ _).symm)⟩⟩

@[instance_reducible]
def gmPow (R : Type) [CommRing R] (n : ℤ) : gm R ⟶ gm R :=
  ⟨⟨fun {S} _ _ x => (fun a : Additive Sˣ => n • a) x, fun {_ _} _ _ {a _} i h x =>
    (map_zsmul (G := (GS.Gm R).pt a) ((GS.Gm R).map i h) n (g := x)).symm⟩⟩

/-- Morphism to `gm` for a map to `ga` with unit values. -/
def gmLift (u : X ⟶ ga R)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (x : X.space.pt a),
      IsUnit (M := S) (u.hom.app a x)) : X ⟶ gm R :=
  ⟨⟨fun _ x => Additive.ofMul (h x).unit, fun i w x =>
    Additive.toMul.injective (Units.ext (u.hom.naturality i w x))⟩⟩

lemma gmLift_comp (u : X ⟶ ga R)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (x : X.space.pt a),
      IsUnit (M := S) (u.hom.app a x)) : gmLift u h ≫ gmIncl R = u := rfl

@[instance_reducible]
def affineπ (R : Type) [CommRing R] (i : I) : affine R I ⟶ ga R :=
  ⟨⟨fun _ x => x i, fun _ _ _ => rfl⟩⟩

@[instance_reducible]
def affineLift (u : I → (X ⟶ ga R)) : X ⟶ affine R I :=
  ⟨⟨fun a x i => (u i).hom.app a x, fun j h x =>
    funext fun i => (u i).hom.naturality j h x⟩⟩

lemma affine_ext {u v : X ⟶ affine R I}
    (h : ∀ i, u ≫ affineπ R i = v ≫ affineπ R i) : u = v :=
  congrArg affineLift (funext h)

/-- In fact `affine` is a `pi`, by definition. -/
lemma affine_eq_pi (R : Type) [CommRing R] (I : Type) [Finite I] :
    affine R I = pi (fun _ : I => ga R) := rfl

/-- Constant map determined by an `R`-point. -/
def const (X : QP R) {Y : QP R} (y : Y.space.pt (.id R)) : X ⟶ Y :=
  ⟨⟨fun a _ => Y.space.map a rfl y, fun i h _ =>
    (by subst_vars; exact (Y.space.map_map _ _ i _ y).symm)⟩⟩

def trivialHomEquiv (X : QP R) : (trivial R ⟶ X) ≃ X.space.pt (.id R) where
  toFun u := u.hom.app _ ()
  invFun := const _
  left_inv u := by
    ext S _ a x : 2
    exact (u.hom.naturality (f := .id R) a rfl ()).symm
  right_inv y := X.space.map_id y

instance (u : trivial R ⟶ X) : IsClosedImmersion u.hom.scheme.left := by
  have : IsClosedImmersion (u.hom.scheme.left ≫ X.space.scheme.hom) := by
    rw [Over.w]; infer_instance
  exact IsClosedImmersion.of_comp _ X.space.scheme.hom

/-- Canonical section at a constant parameter. -/
@[instance_reducible]
def atParam (X : QP R) {Y : QP R} (t : trivial R ⟶ Y) : X ⟶ X.prod Y :=
  prodLift (𝟙 X) (X.toTrivial ≫ t)

lemma pb_atParam (X : QP R) {Y : QP R} (t : trivial R ⟶ Y) :
    PB X.toTrivial (X.atParam t) t (prodSnd X Y) where
  w := rfl
  ext _ k := congrArg Prod.fst k
  lift _ y h := ⟨y.1, rfl, Prod.ext rfl h⟩

instance (t : trivial R ⟶ Y) : IsClosedImmersion (X.atParam t).hom.scheme.left :=
  (pb_atParam X t).prop @IsClosedImmersion inferInstance

/-- The algebraic cylinder. -/
abbrev cyl (X : QP R) := X.prod (ga R)

abbrev atZero (X : QP R) : X ⟶ X.cyl := X.atParam (gaZero R)
abbrev atOne (X : QP R) : X ⟶ X.cyl := X.atParam (gaOne R)

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

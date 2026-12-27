module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Bundle singular cochains as a `Theory`.
* `Sing M` with `tCoeff`, `tCupWith`, `tCup`
* `Sing.RawTh M` with analogous operations
* `tQ M` comparison
-/

open CategoryTheory

/-- Cubical singular cochains modulo locally zero, on topological spaces. -/
@[instance_reducible]
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing (M : Type) [AddCommGroup M] : Theory TopCat.{0} where
  obj X := Co X M
  pull f := pull f.hom.continuous M
  pull_id X a := DFunLike.congr_fun (pull_id X M) a
  pull_comp f g a := (pull_pull f.hom.continuous g.hom.continuous a).symm

variable {X Y : TopCat.{0}}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

theorem obj_eq (X : TopCat.{0}) (M : Type) [AddCommGroup M] :
    (Sing M).obj X = Co X M := rfl

theorem pull_eq (f : X ⟶ Y) (M : Type) [AddCommGroup M] :
    (Sing M).pull f = pull f.hom.continuous M := rfl

instance [Module R M] (X : TopCat.{0}) : Module R ((Sing M).obj X) :=
  (inferInstance : Module R (Co X M))

instance [Module R M] : (Sing M).Linear R where
  obj X := (inferInstance : (Co X M).Linear R)
  pull f := pull_linear f.hom.continuous _ _

@[instance_reducible]
def tCoeff (u : M →+ N) : (Sing M).Hom (Sing N) where
  app X := coeff X u
  natural f a := (pull_coeff f.hom.continuous u a).symm

theorem tCoeff_app (u : M →+ N) (X : TopCat.{0}) :
    (tCoeff u).app X = coeff X u := rfl

theorem tCoeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (tCoeff u).Semilinear σ :=
  fun X => coeff_semilinear X u σ h

theorem tCoeff_linear (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (tCoeff u).Linear R :=
  tCoeff_semilinear u _ h

theorem tCoeff_ring (σ : R →+* R') : (tCoeff σ.toAddMonoidHom).Semilinear σ :=
  tCoeff_semilinear _ _ (map_mul σ)

@[simp] theorem tCoeff_id (M : Type) [AddCommGroup M] :
    tCoeff (.id M) = (Sing M).id :=
  Theory.Hom.ext fun X a => DFunLike.congr_fun (coeff_id X M) a

theorem tCoeff_comp (u : N →+ L) (v : M →+ N) :
    tCoeff (u.comp v) = (tCoeff u).comp (tCoeff v) :=
  Theory.Hom.ext fun _ a => (coeff_coeff u v a).symm

@[instance_reducible]
def tCupWith (p : M →+ N →+ L) :
    (Sing M).Pair (Sing N) (Sing L) where
  app X := cupWith X p
  natural f := pull_cupWith f.hom.continuous p

theorem tCupWith_app (p : M →+ N →+ L) (X : TopCat.{0}) :
    (tCupWith p).app X = cupWith X p := rfl

theorem tCupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (tCupWith p).Bilinear R :=
  fun X => cupWith_bilinear X p R hl hr

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem tCupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (tCupWith p).CommSq (tCupWith p') (tCoeff u) (tCoeff v) (tCoeff w) :=
  fun _ => coeff_cupWith p p' u v w h

@[instance_reducible]
def tCup (R : Type) [CommRing R] :
    (Sing R).Pair (Sing R) (Sing R) where
  app X := cup X R
  natural f := pull_cup f.hom.continuous

theorem tCup_app (R : Type) [CommRing R] (X : TopCat.{0}) :
    (tCup R).app X = cup X R := rfl

theorem tCup_eq (R : Type) [CommRing R] : tCup R = tCupWith .mul := rfl

theorem tCup_bilinear (R : Type) [CommRing R] : (tCup R).Bilinear R :=
  fun X => cup_bilinear X R

theorem tCup_coeff (σ : R →+* R') :
    (tCup R).CommSq (tCup R') (tCoeff σ.toAddMonoidHom)
      (tCoeff σ.toAddMonoidHom) (tCoeff σ.toAddMonoidHom) :=
  fun _ => coeff_cup σ

open Shape

/-- Ordinary cubical singular cochains. -/
@[instance_reducible]
def RawTh (M : Type) [AddCommGroup M] : Theory TopCat.{0} where
  obj X := Raw X M
  pull f := rPull (space_map f.hom.continuous) M
  pull_id X a := DFunLike.congr_fun (rPull_id (space X) M) a
  pull_comp f g a := (rPull_rPull (space_map f.hom.continuous) (space_map g.hom.continuous) a).symm

theorem RawTh_obj (X : TopCat.{0}) (M : Type) [AddCommGroup M] :
    (RawTh M).obj X = Raw X M := rfl

theorem RawTh_pull (f : X ⟶ Y) (M : Type) [AddCommGroup M] :
    (RawTh M).pull f = rPull (space_map f.hom.continuous) M := rfl

instance [Module R M] (X : TopCat.{0}) : Module R ((RawTh M).obj X) :=
  (inferInstance : Module R (Raw X M))

instance [Module R M] : (RawTh M).Linear R where
  obj X := (inferInstance : (Raw X M).Linear R)
  pull f := rPull_linear (space_map f.hom.continuous) _ _

@[instance_reducible]
def trCoeff (u : M →+ N) : (RawTh M).Hom (RawTh N) where
  app X := rCoeff (space X) u
  natural f a := (rPull_rCoeff (space_map f.hom.continuous) u a).symm

theorem trCoeff_app (u : M →+ N) (X : TopCat.{0}) :
    (trCoeff u).app X = rCoeff (space X) u := rfl

theorem trCoeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (trCoeff u).Semilinear σ :=
  fun X => rCoeff_semilinear (space X) u σ h

theorem trCoeff_linear (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (trCoeff u).Linear R :=
  trCoeff_semilinear u _ h

theorem trCoeff_ring (σ : R →+* R') : (trCoeff σ.toAddMonoidHom).Semilinear σ :=
  trCoeff_semilinear _ _ (map_mul σ)

@[simp] theorem trCoeff_id (M : Type) [AddCommGroup M] :
    trCoeff (.id M) = (RawTh M).id :=
  Theory.Hom.ext fun X a => DFunLike.congr_fun (rCoeff_id (space X) M) a

theorem trCoeff_comp (u : N →+ L) (v : M →+ N) :
    trCoeff (u.comp v) = (trCoeff u).comp (trCoeff v) :=
  Theory.Hom.ext fun _ a => (rCoeff_rCoeff u v a).symm

@[instance_reducible]
def trCupWith (p : M →+ N →+ L) :
    (RawTh M).Pair (RawTh N) (RawTh L) where
  app X := rCupWith (space X) p
  natural f := rPull_rCupWith (space_map f.hom.continuous) p

theorem trCupWith_app (p : M →+ N →+ L) (X : TopCat.{0}) :
    (trCupWith p).app X = rCupWith (space X) p := rfl

theorem trCupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (trCupWith p).Bilinear R :=
  fun X => rCupWith_bilinear (space X) p R hl hr

theorem trCupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (trCupWith p).CommSq (trCupWith p') (trCoeff u) (trCoeff v) (trCoeff w) :=
  fun _ => rCoeff_rCupWith p p' u v w h

/-- Quotient comparison. -/
@[instance_reducible]
def tQ (M : Type) [AddCommGroup M] : (RawTh M).Hom (Sing M) where
  app X := q X M
  natural f a := (pull_q f.hom.continuous a).symm

theorem tQ_app (M : Type) [AddCommGroup M] (X : TopCat.{0}) :
    (tQ M).app X = q X M := rfl

theorem tQ_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (tQ M).Linear R :=
  fun X => q_linear X M R

theorem tQ_coeff (u : M →+ N) :
    (tQ N).comp (trCoeff u) = (tCoeff u).comp (tQ M) :=
  Theory.Hom.ext fun _ a => (coeff_q u a).symm

theorem tQ_cupWith (p : M →+ N →+ L) :
    (trCupWith p).CommSq (tCupWith p) (tQ M) (tQ N) (tQ L) :=
  fun _ a b => (cupWith_q p a b).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

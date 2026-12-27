module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Sheaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamilyConst
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiTheory

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-! Cubical cochain sheaf family: ingredient of the comparison Sing → GS ← CS. -/

open CategoryTheory
open Sing TopologicalSpace

/-- Cubical cochain sheaf family. -/
@[instance_reducible]
def GSF (M : Type) [AddCommGroup M] : SheafFamily (SheafFamily.stay TopCat.{0}) where
  obj X := CoSheaf X M
  pull f := CoSheaf.pull (.top f) M
  pull_id X x s := by
    change CoSheaf.pull (.id X) M x (s x) = _
    rw [CoSheaf.pull_id]; rfl
  pull_comp f g x s := (CoSheaf.pull_pull (.top f) (.top g) x _).symm

namespace GSF

variable {X Y : TopCat.{0}}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

instance [Module R M] (X : TopCat.{0}) (x : X) : Module R (((GSF M).obj X).stalk x) :=
  inferInstanceAs (Module R ((CoSheaf X M).stalk x))

instance [Module R M] : (GSF M).Linear R where
  obj X := inferInstanceAs ((CoSheaf X M).Linear R)
  pull f := CoSheaf.pull_linear (.top f) M R

theorem obj_eq (X : TopCat.{0}) (M : Type) [AddCommGroup M] :
    (GSF M).obj X = CoSheaf X M := rfl

theorem pull_eq (f : X ⟶ Y) (M : Type) [AddCommGroup M] :
    (GSF M).pull f = CoSheaf.pull (.top f) M := rfl

@[instance_reducible]
def coeff (u : M →+ N) : (GSF M).Hom (GSF N) where
  app X := CoSheaf.coeff X u
  natural f x s := (CoSheaf.pull_coeff (.top f) u x (s _)).symm

theorem coeff_app (u : M →+ N) (X : TopCat.{0}) :
    (coeff u).app X = CoSheaf.coeff X u := rfl

theorem coeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff u).Semilinear σ :=
  fun X => CoSheaf.coeff_semilinear X u σ h

theorem coeff_linear (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (coeff u).Linear R :=
  coeff_semilinear u _ h

theorem coeff_ring (σ : R →+* R') : (coeff σ.toAddMonoidHom).Semilinear σ :=
  coeff_semilinear _ _ (map_mul σ)

@[simp] theorem coeff_id (M : Type) [AddCommGroup M] :
    coeff (.id M) = (GSF M).id :=
  SheafFamily.Map.ext fun X x a => by
    change CoSheaf.coeff X (.id M) x a = a
    rw [CoSheaf.coeff_id]; rfl

theorem coeff_comp (u : N →+ L) (v : M →+ N) :
    coeff (u.comp v) = (coeff u).comp (coeff v) :=
  SheafFamily.Map.ext fun _ x a => (CoSheaf.coeff_coeff u v x a).symm

@[instance_reducible]
def cupWith (p : M →+ N →+ L) :
    (GSF M).Pair (GSF N) (GSF L) where
  app X := CoSheaf.cupWith X p
  natural f := CoSheaf.pull_cupWith (.top f) p

theorem cupWith_app (p : M →+ N →+ L) (X : TopCat.{0}) :
    (cupWith p).app X = CoSheaf.cupWith X p := rfl

theorem cupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (cupWith p).Bilinear R :=
  fun X => CoSheaf.cupWith_bilinear X p R hl hr

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (cupWith p).CommSq (cupWith p') (coeff u) (coeff v) (coeff w) :=
  fun _ => CoSheaf.coeff_cupWith p p' u v w h

abbrev cup (R : Type) [CommRing R] :
    (GSF R).Pair (GSF R) (GSF R) :=
  cupWith .mul

theorem cup_app (R : Type) [CommRing R] (X : TopCat.{0}) :
    (cup R).app X = CoSheaf.cup X R := rfl

theorem cup_eq (R : Type) [CommRing R] : cup R = cupWith .mul := rfl

theorem cup_bilinear (R : Type) [CommRing R] : (cup R).Bilinear R :=
  fun X => CoSheaf.cup_bilinear X R

theorem cup_coeff (σ : R →+* R') :
    (cup R).CommSq (cup R') (coeff σ.toAddMonoidHom)
      (coeff σ.toAddMonoidHom) (coeff σ.toAddMonoidHom) :=
  cupWith_coeff (.mul : R →+ R →+ R) (.mul : R' →+ R' →+ R')
    σ.toAddMonoidHom σ.toAddMonoidHom σ.toAddMonoidHom (map_mul σ)

/-! Comparison span before R. -/

variable (M) in
@[instance_reducible] def cnst : (CSF M).Hom (GSF M) where
  app X := CoSheaf.cnst X M
  natural f x s := (CoSheaf.pull_cnst (.top f) x (s _)).symm

variable (M) in
theorem cnst_app (X) : (cnst M).app X = CoSheaf.cnst X M := rfl

variable (M R) in
theorem cnst_linear [Module R M] : (cnst M).Linear R :=
  fun X => CoSheaf.cnst_linear X M R

theorem cnst_coeff (u : M →+ N) :
    (cnst N).comp (CSF.coeff u) = (coeff u).comp (cnst M) :=
  SheafFamily.Map.ext fun _ x m => (CoSheaf.coeff_cnst _ u x m).symm

theorem cnst_cupWith (p : M →+ N →+ L) :
    (CSF.cupWith p).CommSq (cupWith p) (cnst M) (cnst N) (cnst L) :=
  fun _ x m n => (CoSheaf.cupWith_cnst _ p x m n).symm

variable (M) in
theorem cnst_qi (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] (x : X) :
    ((cnst M).app X x).QI :=
  CoSheaf.cnst_qi M x

variable (M) in
@[instance_reducible] def toΓ : (Sing M).Hom (GSF M).ΓTh where
  app X := CoSheaf.toΓ X M
  natural f a := (CoSheaf.pull_toΓ (.top f) a).symm

variable (M) in
theorem toΓ_app (X) : (toΓ M).app X = CoSheaf.toΓ X M := rfl

variable (M R) in
theorem toΓ_linear [Module R M] : (toΓ M).Linear R :=
  fun X => CoSheaf.toΓ_linear X M R

theorem toΓ_coeff (u : M →+ N) :
    (toΓ N).comp (Sing.tCoeff u) = (coeff u).ΓTh.comp (toΓ M) :=
  Theory.Hom.ext fun _ a => (CoSheaf.coeff_toΓ u a).symm

theorem toΓ_cupWith (p : M →+ N →+ L) :
    (Sing.tCupWith p).CommSq (cupWith p).ΓTh (toΓ M) (toΓ N) (toΓ L) :=
  fun _ a b => (CoSheaf.cupWith_toΓ p a b).symm

variable (M) in
theorem toΓ_bijective (X : TopCat.{0}) [MetrizableSpace X] :
    Function.Bijective ((toΓ M).app X) :=
  CoSheaf.toΓ_bijective X M

theorem toΓ_cnst (X : TopCat.{0}) (m : M) :
    (toΓ M).app X (Sing.cnst X M m) =
      (cnst M).ΓTh.app X (Sheaf.constantSection X M m) := rfl

end GSF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

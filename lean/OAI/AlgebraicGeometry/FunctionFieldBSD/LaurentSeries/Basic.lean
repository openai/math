module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import Mathlib.RingTheory.FiniteType

/-!
# Laurent basics
-/

@[expose] public section
noncomputable section
open Function
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
open LaurentPolynomial

lemma G_principal (K : Type*) [Field K] : IsPrincipalIdealRing (LaurentPolynomial K) := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X (R := K))) _ I]
  infer_instance

lemma Gmap_injective {f : R →+* S} (hf : Injective f) : Injective (Gmap f) :=
  AddMonoidAlgebra.map_injective f.toAddMonoidHom hf

lemma Gmap_surjective {f : R →+* S} (hf : Surjective f) : Surjective (Gmap f) :=
  AddMonoidAlgebra.map_surjective f.toAddMonoidHom hf

lemma Gmap_single (f : R →+* S) (i : ℤ) (x : R) :
    Gmap f (AddMonoidAlgebra.single i x) = AddMonoidAlgebra.single i (f x) :=
  AddMonoidAlgebra.mapRingHom_single ..

lemma Gmap_C (f : R →+* S) (x : R) : Gmap f (C x) = C (f x) :=
  Gmap_single _ 0 _

lemma Gmap_T (f : R →+* S) (i : ℤ) : Gmap f (LaurentPolynomial.T i) = LaurentPolynomial.T i := by
  change Gmap f (AddMonoidAlgebra.single i 1) = _
  rw [Gmap_single, map_one]; rfl

lemma Lmap_eq (f : R →+* S) : Lmap f = LaurentSeries.mapHom f := by
  ext; rfl

lemma ι_C (v : Bool) (x : R) : ι v (C x) = HahnSeries.C x := by
  have := ι_single v 0 x; rw [mul_zero] at this; exact this

lemma ι_T (v : Bool) (i : ℤ) :
    ι v (LaurentPolynomial.T i : LaurentPolynomial R) = HahnSeries.single (sgn v * i) 1 :=
  ι_single v i _

lemma ι_injective (v : Bool) : Injective (ι (R := R) v) := by
  intro x y h
  ext i
  simpa only [coeff_ι, sgntwist] using congrArg (fun z => z.coeff (sgn v * i)) h

lemma Lmap_injective {f : R →+* S} (hf : Injective f) : Injective (Lmap f) := by
  rw [Lmap_eq]; exact LaurentSeries.mapHom_injective hf
lemma Lmap_surjective {f : R →+* S} (hf : Surjective f) : Surjective (Lmap f) := by
  rw [Lmap_eq]; exact LaurentSeries.mapHom_surjective hf

lemma Lmap_single (f : R →+* S) (i : ℤ) (x : R) :
    Lmap f (HahnSeries.single i x) = HahnSeries.single i (f x) := by
  rw [Lmap_eq, LaurentSeries.mapHom_single]

lemma Lmap_C (f : R →+* S) (x : R) : Lmap f (HahnSeries.C x) = HahnSeries.C (f x) :=
  Lmap_single _ 0 _

lemma Lmap_coe (f : R →+* S) (x : PowerSeries R) :
    Lmap f x = ↑(PowerSeries.map f x) := by
  rw [Lmap_eq, LaurentSeries.mapHom_coe]

lemma eval₂_single (f : R →+* S) (a : Sˣ) (i : ℤ) (x : R) :
    eval₂ f a (AddMonoidAlgebra.single i x) = f x * ↑(a ^ i) := by
  rw [single_eq_C_mul_T, eval₂_C_mul_T]

lemma eval₂_Gmap (f : R →+* S) (g : S →+* T) (a : Tˣ) (x : LaurentPolynomial R) :
    eval₂ g a (Gmap f x) = eval₂ (g.comp f) a x := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | C_mul_T => rw [← single_eq_C_mul_T, Gmap_single, eval₂_single, eval₂_single]; rfl

lemma map_eval₂ (f : R →+* S) (a : Sˣ) (g : S →+* T) (x : LaurentPolynomial R) :
    g (eval₂ f a x) = eval₂ (g.comp f) (Units.map g.toMonoidHom a) x := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | C_mul_T => rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, ← map_zpow]; rfl

/-! Characteristic p compatibilities -/

variable (p : ℕ) [Fact p.Prime]

lemma cG_injective : Injective (cG p) := Gmap_injective (ck p).injective

lemma val_ιg (v : Bool) (x : Gg p) : (ιg v x).val = ι v x := rfl

lemma ιg_injective (v : Bool) : Injective (ιg (p := p) v) :=
  fun _ _ h => ι_injective v (congrArg Subtype.val h)

lemma val_cL (x : L p) : (cL p x).val = Lmap (ck p) x := rfl

lemma cL_ι (v : Bool) (x : G p) : cL p (ι v x) = ιg v (cG p x) :=
  Subtype.ext (Lmap_ι ..)

lemma val_CLg (x : k p) : (CLg p x).val = HahnSeries.C x := ι_C false x

lemma ιg_C (v : Bool) (x : k p) : ιg v (C x) = CLg p x := by
  exact Subtype.ext (by rw [val_CLg, val_ιg, ι_C])

lemma cL_C (x : ZMod p) : cL p (HahnSeries.C x) = CLg p (ck p x) := by
  exact Subtype.ext (by rw [val_CLg, val_cL, Lmap_C])

lemma φk_ck (x : ZMod p) : φk p (ck p x) = ck p x :=
  (ak p).symm_apply_eq.mpr (ak_ck p x).symm

lemma coeff_aG (x : Gg p) (i : ℤ) : (aG p x).coeff i = ak p (x.coeff i) := rfl

lemma val_aL (x : Lg p) : (aL p x).val = Lequiv (ak p) x.val := rfl

lemma aL_ιg (v : Bool) (x : Gg p) : aL p (ιg v x) = ιg v (aG p x) :=
  Subtype.ext (Lequiv_ι (ak p) _ _)

lemma aG_C (x : k p) : aG p (C x) = C (ak p x) := Gmap_C (ak p).toRingHom x

lemma aL_CLg (x : k p) : aL p (CLg p x) = CLg p (ak p x) := by
  rw [← ιg_C p false, aL_ιg, aG_C, ιg_C]

lemma aG_cG (x : G p) : aG p (cG p x) = cG p x := by
  ext; rw [cG, coeff_aG, coeff_Gmap, ak_ck]

lemma aL_cL (x : L p) : aL p (cL p x) = cL p x := by
  apply Subtype.ext; rw [val_aL, val_cL]; ext; rw [coeff_Lequiv, coeff_Lmap, ak_ck]

lemma coeff_φG (x : Gg p) (i : ℤ) : (φG p x).coeff i = φk p (x.coeff i) := rfl

lemma val_φL (x : Lg p) : (φL p x).val = Lequiv (φk p) x.val := rfl

lemma φL_ιg (v : Bool) (x : Gg p) : φL p (ιg v x) = ιg v (φG p x) :=
  Subtype.ext (Lequiv_ι (φk p) _ _)

lemma φG_C (x : k p) : φG p (C x) = C (φk p x) := Gmap_C (φk p).toRingHom x

lemma φL_CLg (x : k p) : φL p (CLg p x) = CLg p (φk p x) := by
  rw [← ιg_C p false, φL_ιg, φG_C, ιg_C]

lemma φG_cG (x : G p) : φG p (cG p x) = cG p x := by
  ext; rw [cG, coeff_φG, coeff_Gmap, φk_ck]

lemma φL_cL (x : L p) : φL p (cL p x) = cL p x := by
  apply Subtype.ext; rw [val_φL, val_cL]; ext; rw [coeff_Lequiv, coeff_Lmap, φk_ck]

end OAI.AlgebraicGeometry.FunctionFieldBSD.La

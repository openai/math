module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.WDefs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Defs

/-!
# Global weak base

`GW p`: weak completion of ℤ[t^{±1}]. Elements can be read by their
p-adic coefficients (linearly decaying with the absolute exponent).
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

variable (p : ℕ)

def GW : Type := DaggerRing p (LaurentPolynomial ℤ)

instance : CommRing (GW p) :=
  inferInstanceAs (CommRing (DaggerRing p (LaurentPolynomial ℤ)))

def GW.of : LaurentPolynomial ℤ →+* GW p := inWeak p ⊥

section
variable {A B : Type*} [CommRing A] [CommRing B] (S : Subring A) (n : ℕ)

def weakReduce (f : A →+* B) (h : (p : B)^n = 0) : Weak p S →+* B :=
  (ModPower.factor p f h).comp (Weak.reduce p S n)

lemma weakReduce_inWeak (f : A →+* B) (h : (p : B)^n = 0) (x : A) :
    weakReduce p S n f h (inWeak p S x) = f x :=
  by rw [weakReduce, RingHom.comp_apply, Weak.reduce_inWeak, ModPower.factor_mk]

end

def rGW : GW p →+* G p :=
  weakReduce p ⊥ 1 (Gmap (Int.castRingHom _)) (by
    rw [pow_one, ← map_natCast (LaurentPolynomial.C (R := ZMod p)),
      ZMod.natCast_self, map_zero])

lemma rGW_of (x : LaurentPolynomial ℤ) :
    rGW p (GW.of p x) = Gmap (Int.castRingHom _) x :=
  weakReduce_inWeak ..

variable [Fact p.Prime]
def rGWn (n : ℕ) : GW p →+* LaurentPolynomial (ModPower p ℤ_[p] n) :=
  weakReduce p ⊥ n (Gmap (Int.castRingHom _))
    (ModPower.nil_of_hom LaurentPolynomial.C)

lemma rGWn_of (n : ℕ) (x : LaurentPolynomial ℤ) :
    rGWn p n (GW.of p x) = Gmap (Int.castRingHom _) x :=
  weakReduce_inWeak ..

lemma zComplete : IsAdicComplete (powerIdeal p ℤ_[p]) ℤ_[p] := by
  rw [powerIdeal, ← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

namespace GW

lemma coeff_exists (i : ℤ) :
    ∃ f : GW p →+ ℤ_[p], ∀ x, f (GW.of p x) = x.coeff i := by
  have := zComplete p
  let g : LaurentPolynomial ℤ →+ ℤ_[p] := {
    toFun x := x.coeff i
    map_zero' := Int.cast_zero
    map_add' _ _ := Int.cast_add .. }
  exact Weak.exists_add_extension (p := p) (S := ⊥) g
    (fun _ _ => ModPower.exists_limit (Digits.compatible_read ..))

def coeffAdd (i : ℤ) := (coeff_exists p i).choose
variable {p}
def coeff (x : GW p) (i : ℤ) : ℤ_[p] := coeffAdd p i x

lemma coeff_of (x : LaurentPolynomial ℤ) (i : ℤ) :
    coeff (GW.of p x) i = x.coeff i :=
  (coeff_exists p i).choose_spec x

end GW

variable {R : Type*} [CommRing R]
def teichU (a : Rˣ) : (WittVector p R)ˣ := Units.map (WittVector.teichmuller p) a

variable [CharP R p] [PerfectRing R p]

def GW.evalTeich (a : Rˣ) : GW p →+* WittVector p R :=
  Weak.lift (LaurentPolynomial.eval₂ (Int.castRingHom _) (teichU p a))
    (WeaklyComplete.of_adicComplete p _)

lemma GW.evalTeich_of (a : Rˣ) (x : LaurentPolynomial ℤ) :
    GW.evalTeich p a (GW.of p x) =
    LaurentPolynomial.eval₂ (Int.castRingHom _) (teichU p a) x :=
  Weak.lift_inWeak ..

end OAI.AlgebraicGeometry.FunctionFieldBSD.La

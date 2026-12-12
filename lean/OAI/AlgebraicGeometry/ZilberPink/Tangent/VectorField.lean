module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
Vector fields and their Taylor expansion.

Taylor construction adapted (modifications) from OAI.NumberTheory.Transcendence.PeriodRelations.Rounds.Key
(expansion) for lighter imports. As elsewhere also adapting styles
and code of ring geometry (Geo.Smooth etc.).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open RingHom

abbrev TaylorField (R : Type) [CommRing R] :=
  (algebraMap ℤ R).Tangent (.id R)

variable {R A B K : Type} [CommRing R] [CommRing A] [CommRing B] [Field K]

namespace TaylorField

def along (d : TaylorField R) (f : R →+* A) : (algebraMap ℤ R).Tangent f :=
  Tangent.map f d

lemma along_apply (d : TaylorField R) (f : R →+* A) (r) :
    d.along f r = f (d r) := rfl

def pull (d : TaylorField A) (f : R →+* A) : (algebraMap ℤ R).Tangent f :=
  Tangent.push (.id _) f (Subsingleton.elim ..) rfl d

lemma extend {f : R →+* A} (d : TaylorField R) (h : f.FormallySmooth) :
    ∃ e : TaylorField A, ∀ r, e (f r) = f (d r) := by
  let v := Tangent.map f d
  obtain ⟨b,hb,hv⟩ := h.lift (p := DualNumber.red A) DualNumber.red_surjective DualNumber.red_nilpotent
    (a := .id A) v.red_comp_dualHom
  obtain ⟨e,rfl⟩ := Tangent.exists_dualHom (f := algebraMap ℤ A) b hb (Subsingleton.elim ..)
  exact ⟨e,fun r => congrArg TrivSqZeroExt.snd (RingHom.congr_fun hv r)⟩

lemma all_of_unram {f : R →+* A} (h : f.FormallyUnramified) (x : A →+* B)
    (d e : (algebraMap ℤ A).Tangent x) (agree : ∀ r, d (f r) = e (f r)) :
    ∀ a, d a = e a := by
  suffices d = e by rw [this]; exact fun _ => rfl
  refine Tangent.dualHom_injective (h.ext (p := DualNumber.red B) DualNumber.red_nilpotent
    (d.red_comp_dualHom.trans e.red_comp_dualHom.symm) ?_)
  ext <;> simp [agree]

open Polynomial in
def poly : TaylorField R[X] :=
  (Tangent.derivationEquiv ..).symm (Polynomial.derivative'.restrictScalars ℤ)

open Polynomial in
lemma poly_X : poly (X : R[X]) = 1 := derivative_X

open Function
open PowerSeries

variable (D : TaylorField R) (u : R →+* K)

/-- Taylor transform for an operator and additive evaluation. -/
private def series : R →+ K⟦X⟧ where
  toFun m := PowerSeries.mk fun n => u (D^[n] m) / n.factorial
  map_zero' := by
    ext n
    simp
  map_add' := by
    intro x y
    ext n
    simp [add_div]

private lemma coeff_series (n : ℕ) (m) :
    coeff n (series D u m) = u (D^[n] m) / n.factorial :=
  by simp [series]

private lemma const_series (m) :
    constantCoeff (series D u m) = u m := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_series]
  simp

variable [CharZero K]

private lemma deriv_series (m) :
    derivative (series D u m) = series D u (D m) := by
  ext n
  rw [coeff_derivative, coeff_series, coeff_series, iterate_succ_apply, Nat.factorial_succ]
  push_cast
  have h : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_comm (_ + _) (n.factorial : K), ← div_div, div_mul_cancel₀ _ h]

private lemma step {x y : PowerSeries K} {n : ℕ}
    (h : coeff n (derivative x) = coeff n (derivative y)) :
    coeff (n+1) x = coeff (n+1) y :=
  mul_right_cancel₀ (show (n : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    (by rw [coeff_derivative, coeff_derivative] at h; exact h)

private lemma mul_series (a b : R) :
    series D u (a * b) = series D u a * series D u b := by
  ext n
  induction n generalizing a b with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul constantCoeff,
      const_series, const_series, const_series, map_mul]
  | succ n ih =>
    apply step
    rw [deriv_series, Derivation.leibniz, deriv_series, deriv_series, D.leibniz]
    simp only [map_add, ih, smul_eq_mul, RingHom.id_apply]

lemma trajectory : ∃ f : R →+* PowerSeries K,
    (∀ r, constantCoeff (f r) = u r) ∧ ∀ r, derivative (f r) = f (D r) := by
  refine ⟨{ series D u with map_mul' := mul_series D u, map_one' := ?_ },
    const_series D u, deriv_series D u⟩
  change series D u 1 = 1
  apply derivative.ext
  · rw [deriv_series, D.one, map_zero, Derivation.map_one_eq_zero]
  · rw [map_one constantCoeff, const_series, map_one]

end TaylorField
end OAI.AlgebraicGeometry.ZilberPink.Tangent

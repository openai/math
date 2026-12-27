module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Flat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato

/-!
# Framing comparisons

`Rig` aligns the classical frame to the arithmetic EC. This abstracts
out the geometric and analytic comparisons (`MakeRig`) for further use.

-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
open Common BSDSpec.Kato
open Nat (Primes)

variable (E : EC ℚ) (W : WeierstrassCurve ℤ) (p : Primes)

lemma zeta_positive (n : ℕ) : ∃ x,
    placesQ.ιInf x = Complex.exp (2 * Real.pi * Complex.I / (p.val : ℂ)^n) ∧
    Hodge.zeta p n = placesQ.ι p x := by
  refine ⟨bettiRoot (p.val^n), ?_, Hodge.zeta_def ..⟩
  simpa only [Nat.cast_pow] using! bettiRoot_complex (p.val^n)

structure Rig where
  model : Frame W p placesQ E.cofShape
  matrix : model.J = E.luff
  action : model.ρ = E.cof.act p
  periods (y) : model.period y = E.readingPeriod y
  vanes (e : ℤ) : (e = 1 ∨ e = -1) → E.Vane e (model.y e)
  x : E.boundedOver ℚ_[p]
  z : (E.cof.over p (ratPlace p).prolong.toRingHom).toCRep.Z1
  kummer : CRep.H1.mk z = E.kummerCofZ p (ratPlace p).prolong.toRingHom x
  velocity : model.s = E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x)
  cocycle : model.v = z
  support (S) : Support W p S ↔ E.Eligible p S
  euler (q) : euler W q = E.eulerPoly q
  values (n χ) : model.L n χ =
    E.twS {p} (fun q => χ (reduce p n (κ p (ratPlace q).arithFrob)))

open scoped _root_.Matrix ComplexConjugate

lemma readingPeriod_conj (y) :
    E.readingPeriod (E.cof.conj *ᵥ y) = conj (E.readingPeriod y) := by
  let s := Complex.conjAe.restrictScalars ℚ
  have t : E.perZ (E.cof.conj *ᵥ y) = s • E.perZ y := E.emptyMotive.perZ_conj y
  rw [EC.readingPeriod,t]
  exact E.lieBasisOver_repr_smul E.readingBasis s _ 0

namespace Rig

variable {E W p} (R : Rig E W p)

/-- Aligned frame, definitionally using the arithmetic matrix and
action, the reading log of x and the cocycle z. -/
@[expose] def F : Frame W p placesQ E.cofShape :=
  { R.model with
    ζ := Hodge.zeta p
    positive := zeta_positive p
    J := E.luff
    ρ := E.cof.act p
    s := E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] R.x)
    v := R.z
    alternating := by rw [← R.matrix]; exact R.model.alternating
    unimodular := by rw [← R.matrix]; exact R.model.unimodular
    continuous := by rw [← R.action]; exact R.model.continuous
    action := by rw [← R.action]; exact R.model.action
    pairing := by rw [← R.action, ← R.matrix]; exact R.model.pairing
    signs := by rw [← R.matrix]; exact R.model.signs
    division := by rw [← R.cocycle]; exact R.model.division
    nonzero := by rw [← R.velocity]; exact R.model.nonzero
    limit := by rw [← R.velocity]; exact R.model.limit }

lemma period (y) : R.F.period y = E.readingPeriod y := R.periods y

lemma vane (e : ℤ) (he : e = 1 ∨ e = -1) : E.Vane e (R.F.y e) := R.vanes e he

lemma X_sign (e : ℤ) (he : e = 1 ∨ e = -1) :
    E.cof.conj *ᵥ R.F.X e = (-e) • R.F.X e := by
  apply R.F.injective
  rw [R.period,readingPeriod_conj,← R.period,(R.F.signs _ he).2.1,map_zsmul,
    zsmul_eq_mul,Int.cast_neg]

lemma L (n χ) : R.F.L n χ =
    E.twS {p} (fun q => χ (reduce p n (κ p (ratPlace q).arithFrob))) := R.values n χ

include R in
lemma correction_eq {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (η : ℤ_[p]ˣ → A) (χ : Γ →* A) (h : ∀ g, χ g = η (κ p g)) (S) :
    correction W η S = E.fare p χ S := by
  rw [EC.fare_def, correction]
  refine Finset.prod_congr rfl ?_
  intro q hq
  have ne := (Finset.mem_erase.mp hq).1
  let x := κ p (ratPlace q).arithFrob
  have hx : x.val = q.val := P6.Brand.cyc_frob p q ne
  have u := hx ▸ x.isUnit
  rw [R.euler, atPrime,_root_.dite_eq_left u,show u.unit = x from Units.ext hx.symm]
  rw [← h]
  exact (E.map_token_ring χ ne (RingHom.id A)).symm

open P6
include R in
lemma correction (τ : Brand.Branch p) (S) :
    correction W (fun x => (Brand.char τ x).val) S = E.fare p (Patch.wind τ) S :=
  R.correction_eq _ _ (fun _ => rfl) S

end Rig

open P6 PowerSeries
open P6.Brand hiding Λ Branch
open Patch (wind)
open scoped PowerSeries.WithPiTopology

variable (k : ℕ)

private lemma teich_id (x : ℤ_[p]ˣ) (hx : IsOfFinOrder x) :
    teich p (Brand.reduce p x) = x := by
  apply tors_unique p hx.orderOf_pos.ne'
  · simp
  · rw [← map_pow, ← map_pow, pow_orderOf_eq_one]
    simp

lemma branch : Branch p k
    ((Units.coeHom _).comp (Brand.char (k : Brand.Branch p))) where
  continuous := Units.continuous_val.comp (continuous_char _)
  torsion x hx := by
    change (Brand.char _ x).val = _
    rw [← teich_id p x hx, char_teich, turn_nat]
    rfl
  variable_eq := by
    refine ⟨γ p,?_,char_γ _⟩
    rw [val_γ,rad]
    split
    · rename_i e
      rw [show (p.val : ℤ_[p]) = 2 by exact_mod_cast e]
      ring
    simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

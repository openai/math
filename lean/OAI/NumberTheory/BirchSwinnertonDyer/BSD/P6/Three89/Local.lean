module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-! ### Good integral equations -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common Common.Cubic
open AlgebraicGeometry CategoryTheory WeierstrassCurve

set_option backward.isDefEq.respectTransparency false

variable (d : ℤ) (p : Nat.Primes)

public theorem good_of_change (V : WeierstrassCurve ℤ_[p]) [V.IsElliptic]
    (c : VariableChange ℚ_[p])
    (h : c • model d ℚ_[p] = V.baseChange ℚ_[p]) :
    (C d).GoodAt (ratPlace p) := by
  apply good_of_cubic (F := ℚ_[p]) V ((C d).locAV _)
  change grp (V.map (algebraMap ℤ_[p] ℚ_[p])) ≅ grp ((model d ℚ).map (algebraMap ℚ ℚ_[p]))
  exact Change.iso c (by rw [map_model]; exact h)

public theorem degree_two_of_good (h : (C d).GoodAt (ratPlace p)) : (C d).degree p = 2 := by
  obtain ⟨ℓ,hℓ⟩ := exists_ne p
  exact (EC.Factors.full_iff _ hℓ).mpr ((C d).unram_ρV _ h ℓ hℓ)

public theorem good_of_delta (h : ¬ (p.val : ℤ) ∣ (model d ℤ).Δ) :
    (C d).GoodAt (ratPlace p) := by
  have : (model d ℤ_[p]).IsElliptic := by
    constructor
    rw [← map_model d (Int.castRingHom ℤ_[p]), map_Δ]
    by_contra hx
    exact h ((PadicInt.norm_int_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hx))
  exact good_of_change d p (model d ℤ_[p]) 1 (by rw [one_smul]; exact (map_model d _).symm)

private lemma not_dvd (h : p.val ≠ 389) : ¬ p.val ∣ 389 :=
  mt (Nat.prime_dvd_prime_iff_eq p.prop (by decide +kernel)).mp h

public theorem goodE (h : p.val ≠ 389) : E.GoodAt (ratPlace p) := by
  apply good_of_delta
  rw [Δ_model, _root_.ite_eq_right (by decide), _root_.ite_eq_right (by decide)]
  exact_mod_cast not_dvd p h

public theorem good (h : p.val ≠ 389) (h' : p.val ≠ 2) : (C d).GoodAt (ratPlace p) := by
  have h2 : ¬ p.val ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq p.prop (by decide)).mp h'
  have b (n : ℕ) : ¬ p.val ∣ 389 * 2^n := fun hd =>
    h2 (p.prop.dvd_of_dvd_pow ((p.prop.dvd_mul.mp hd).resolve_left (not_dvd p h)))
  apply good_of_delta
  rw [Δ_model]
  split_ifs
  · exact_mod_cast b 6
  · exact_mod_cast b 12
  · exact_mod_cast not_dvd p h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

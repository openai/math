module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory

/-- The height-one primes of the ring of integers of `K`. -/
abbrev FinitePrime (K : Type*) [Field K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

namespace FinitePrime

variable {K : Type*} [Field K] [NumberField K] (v : FinitePrime K)

/-- The rational prime below `v`. -/
def residueCharacteristic : Nat.Primes :=
  ⟨(v.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime v.asIdeal⟩

lemma under_eq_span_residueCharacteristic :
    v.asIdeal.under ℤ = Ideal.span {(v.residueCharacteristic.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

lemma residueCharacteristic_eq_of_under_eq {p : Nat.Primes}
    (h : v.asIdeal.under ℤ = Ideal.span {(p.val : ℤ)}) :
    v.residueCharacteristic = p := by
  apply Subtype.ext
  unfold residueCharacteristic
  simp [h]

lemma natCast_mem_asIdeal_iff (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.residueCharacteristic.val ∣ n := by
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton,
    ← v.under_eq_span_residueCharacteristic]
  simp [Ideal.under]

theorem charP_quotient : CharP (𝓞 K ⧸ v.asIdeal) v.residueCharacteristic.val := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk v.asIdeal) n, Ideal.Quotient.eq_zero_iff_mem,
    natCast_mem_asIdeal_iff]

theorem absNorm_eq :
    v.asIdeal.absNorm = v.residueCharacteristic.val ^ v.asIdeal.inertiaDeg ℤ :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

/-- The local degree of K at v over ℚ. -/
def localDegree : ℕ := v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

theorem localDegree_pos : 0 < v.localDegree :=
  mul_pos (v.asIdeal.ramificationIdx_pos ℤ) (v.asIdeal.inertiaDeg_pos ℤ)

end FinitePrime

end OAI.NumberTheory

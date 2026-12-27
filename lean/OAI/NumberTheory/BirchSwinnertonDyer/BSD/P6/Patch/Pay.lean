module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
Checking proportionality after inverting a multiplicative set in a UFD:
elementary denominator clearing with tests at principal-prime centers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

variable {R S : Type} [CommRing R] [CommRing S] {U : Type*}

/-- Proportionality after clearing some denominator in T. -/
def Pay (T : Submonoid R) (x y : U → R) : Prop :=
  ∃ a ∈ T, ∃ b : R, ∀ i, a * x i = b * y i

/-- Denominators available at a center. -/
def till {k : Type} [Field k] (π : R →+* k) : Submonoid R :=
  letI := RingHom.ker_isPrime π
  (RingHom.ker π).primeCompl

theorem mem_till {k : Type} [Field k] (π : R →+* k) (a : R) :
    a ∈ till π ↔ π a ≠ 0 := Iff.rfl

theorem till_residueField (I : Ideal R) [I.IsPrime] :
    till (algebraMap R I.ResidueField) = I.primeCompl := by
  ext
  rw [mem_till, Ideal.mem_primeCompl_iff, Ne, ← RingHom.mem_ker, I.ker_algebraMap_residueField]

namespace Pay

variable {T : Submonoid R} {x y : U → R}

theorem mono {T' : Submonoid R} (h : Pay T x y) (le : T ≤ T') : Pay T' x y :=
  let ⟨a, ha, h⟩ := h
  ⟨a, le ha, h⟩

open IsLocalRing in
theorem integral [IsLocalRing R] (h : Pay (till (residue R)) x y) :
    ∃ b, ∀ i, x i = b * y i := by
  obtain ⟨a, ha, b, hb⟩ := h
  have unit : IsUnit a := by
    rwa [← residue_ne_zero_iff_isUnit]
  obtain ⟨a', e⟩ := unit.exists_left_inv
  exact ⟨a' * b, fun i => by rw [mul_assoc, ← hb, ← mul_assoc, e, one_mul]⟩

theorem descend [IsDomain S] {T' : Submonoid S} {x' y' : U → S}
    (h : Pay T x y) (f : R →+* S) (hf : ∀ a ∈ T, f a ∈ T')
    {c u : S} (nc : c ≠ 0)
    (hx : ∀ i, f (x i) = c * x' i) (hy : ∀ i, f (y i) = (u * c) * y' i) :
    Pay T' x' y' := by
  obtain ⟨a, ha, b, hb⟩ := h
  refine ⟨_, hf a ha, f b * u, fun i => mul_left_cancel₀ nc ?_⟩
  rw [mul_left_comm, ← hx, ← map_mul, hb, map_mul, hy]
  ring

variable [IsDomain R] [UniqueFactorizationMonoid R]

omit [IsDomain R] in
private theorem saturation {a : R} (ha : a ≠ 0)
    (h : ∀ p : R, Prime p → p ∣ a → ∃ b ∈ T, p ∣ b) :
    ∃ b ∈ T, a ∣ b := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a u => exact ⟨1, T.one_mem, u.dvd⟩
  | _ a p na hp ih =>
    obtain ⟨b, hb, b'⟩ := h p hp (dvd_mul_right ..)
    obtain ⟨c, hc, c'⟩ := ih na (fun q hq eq => h q hq (eq.trans (dvd_mul_left ..)))
    exact ⟨_, T.mul_mem hb hc, mul_dvd_mul b' c'⟩

theorem of_primes
    (prime : ∀ (I : Ideal R) [I.IsPrime], I.IsPrincipal → T ≤ I.primeCompl → Pay I.primeCompl x y) :
    Pay T x y := by
  by_cases tz : (0 : R) ∈ T
  · exact ⟨0, tz, 0, by simp⟩
  by_cases trivial : ∀ i, x i = 0
  · exact ⟨1, T.one_mem, 0, by simp [trivial]⟩
  obtain ⟨i, xi⟩ := not_forall.mp trivial
  obtain ⟨a', ha', b', e'⟩ := prime ⊥ inferInstance
    (fun t ht (ht0 : t = 0) => tz (ht0 ▸ ht))
  change a' ≠ 0 at ha'
  obtain ⟨a, b, c, h, ca, cb⟩ := UniqueFactorizationMonoid.exists_reduced_factors a' ha' b'
  subst a'
  subst b'
  obtain ⟨nc, na⟩ := mul_ne_zero_iff.mp ha'
  have e j : a * x j = b * y j :=
    mul_left_cancel₀ nc (by rw [← mul_assoc, e', mul_assoc])
  have yi : y i ≠ 0 := right_ne_zero_of_mul ((e i) ▸ mul_ne_zero na xi)
  suffices ∃ d ∈ T, a ∣ d by
    obtain ⟨d, hd, r, rfl⟩ := this
    exact ⟨_, hd, r * b, fun j => by rw [mul_comm a, mul_assoc, e, ← mul_assoc]⟩
  apply saturation na
  intro p hp pa
  let I := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  by_contra! bad
  obtain ⟨d, hd, u, eq⟩ := prime I ⟨⟨p, rfl⟩⟩
    (fun t ht hI => bad _ ht (Ideal.mem_span_singleton.mp hI))
  have cross : d * b = a * u := mul_right_cancel₀ yi (by
    rw [mul_assoc, ← e, mul_left_comm, eq, ← mul_assoc])
  have dv : p ∣ d * b := cross.symm ▸ dvd_mul_of_dvd_left pa _
  rcases hp.dvd_or_dvd dv with x | x
  · exact hd (Ideal.mem_span_singleton.mpr x)
  · exact hp.not_isUnit (h pa x)

theorem of_tests
    (test : ∀ (k : Type) [Field k] (π : R →+* k), (RingHom.ker π).IsPrincipal →
      T ≤ till π → Pay (till π) x y) :
    Pay T x y := by
  apply of_primes
  intro I _ h le
  rw [← till_residueField] at le ⊢
  exact test _ _ (by rwa [I.ker_algebraMap_residueField]) le

theorem at_center {k : Type} [Field k] (π : R →+* k)
    (test : ∀ (K : Type) [Field K] (f : R →+* K), (RingHom.ker f).IsPrincipal →
      RingHom.ker f ≤ RingHom.ker π → Pay (till f) x y) :
    Pay (till π) x y := by
  refine of_tests (fun K _ f h le => test K f h ?_)
  exact fun _ he => by_contra fun hb => le hb he

end Pay

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

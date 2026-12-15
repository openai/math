module
public import OAI.NumberTheory.Beal.Pair.FifthBase
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Descent over the fifth cyclotomic field

See `FifthBase.lean` for background and interface.
The UFD step uses Mathlib's `IsCyclotomicExtension.Rat.five_pid`. We
avoid tracking all conjugates at once by directly using the quartic
cofactor of `x + ζ*y`, which reduces to `5*(ζ*y)^4` modulo it.
-/

set_option autoImplicit false
open NumberField
namespace OAI.NumberTheory.Beal.Pair.Fifth

/-! ## Factorization -/

private lemma cop_add {R : Type*} [CommRing R] {x y : R}
    (h : IsCoprime x y) : IsCoprime (x+y) y := by
  simpa using h.add_mul_left_left 1

private lemma factor {R : Type*} [CommRing R] {x y a b : R}
    (h : IsCoprime x y) (hab : IsCoprime a b) (ha : IsCoprime a 5)
    (hs : x+y = b*a) : ∃ c, IsCoprime a c ∧ a*c = x^5+y^5 := by
  let t := b*a
  let w := -(10 * y^3) + t * (10 * y^2 + t * (-(5 * y) + t))
  refine ⟨b * (5 * y^4 + a * (b * w)), ?_, ?_⟩
  · have hy := cop_add h
    rw [hs] at hy
    exact hab.mul_right ((ha.mul_right hy.of_mul_left_right.pow_right).add_mul_left_right _)
  · rw [show x = b*a-y by rw [← hs, add_sub_cancel_right]]
    dsimp [t, w]
    ring

private lemma sum_descent {x y z : ℤ} (h : IsCoprime x y)
    (hz : x^5+y^5 = z^3) :
    ∃ (d : ℕ) (b : ℤ), (d = 0 ∧ IsCoprime (x+y) 5 ∨ d = 1) ∧
      x+y = 25^d * b^3 := by
  have o : Odd (3 : ℕ) := ⟨1, rfl⟩
  have p : Prime (5 : ℤ) := by decide
  by_cases hd : 5 ∣ x+y
  · -- the quartic cofactor has exactly one factor of five
    obtain ⟨k, hk⟩ := hd
    let w := -(2 * y^3) + 5*k * (2 * y^2 + 5*k * (-y + k))
    let g := y^4 + (x+y) * w
    have hg : IsCoprime (x+y) g :=
      (cop_add h).pow_right.add_mul_left_right w
    have h5g : IsCoprime (5 * (x+y)) g :=
      (hg.of_isCoprime_of_dvd_left ⟨k, hk⟩).mul_left hg
    have eqn : 5 * (x+y) * g = z^3 := by
      unfold g w
      rw [← hz, hk, show x = 5*k-y by omega]
      ring
    obtain ⟨b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_left h5g o eqn
    have : 5 ∣ b := p.dvd_of_dvd_pow (show (5:ℤ) ∣ b ^ 3 by rw [← hb]; exact dvd_mul_right ..)
    obtain ⟨b', rfl⟩ := this
    refine ⟨1, b', .inr rfl, ?_⟩
    rw [mul_pow] at hb
    rw [pow_one]
    omega
  · have hc := (p.irreducible.coprime_iff_not_dvd.mpr hd).symm
    obtain ⟨c, hc', eqn⟩ := factor h isCoprime_one_right hc (one_mul _).symm
    obtain ⟨b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hc' o (eqn.trans hz)
    exact ⟨0, b, .inl ⟨rfl, hc⟩, by rw [pow_zero, one_mul]; exact hb⟩

/-- Absorb the ramified prime so that the remaining factor is prime
to `5`, without needing any ideal factorization. -/
private lemma ramified {R : Type*} [CommRing R] {x y b r : R} {d : ℕ}
    (hr : phi r = 0) (h : IsCoprime x y)
    (hd : d = 0 ∧ IsCoprime (x+y) 5 ∨ d = 1)
    (hs : x+y = 25^d * b^3) :
    ∃ a : R, x + r*y = (r-1)^d * a ∧ IsCoprime a ((r-1)^d) ∧ IsCoprime a 5 := by
  let p := r-1
  have he : p^4 + 5 * (p * (p^2 + 2*p + 2) + 1) = 0 := by
    unfold phi at hr
    unfold p
    linear_combination hr
  have hp : p ∣ 5 := by
    refine ⟨-(p^3 + 5 * (p^2 + 2*p + 2)), ?_⟩
    linear_combination he
  have h5 : (5 : R) ∣ p^4 := by
    refine ⟨-(p * (p^2 + 2*p + 2) + 1), ?_⟩
    linear_combination he
  suffices ∃ a : R, x + r*y = p^d * a ∧ IsCoprime a p from by
    obtain ⟨a, ha, hpa⟩ := this
    exact ⟨a, ha, hpa.pow_right, hpa.pow_right.of_isCoprime_of_dvd_right h5⟩
  rw [show x + r*y = x+y + p*y by unfold p; ring]
  rcases hd with ⟨rfl, hc⟩ | rfl
  · rw [pow_zero]
    exact ⟨_, (one_mul _).symm, (hc.of_isCoprime_of_dvd_right hp).add_mul_left_left y⟩
  · rw [pow_one] at hs ⊢
    have : p^2 ∣ x+y := by
      rw [hs, show (25:R) = 5^2 by ring]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp _) _
    have hy : IsCoprime y p := by
      apply (cop_add h).symm.of_isCoprime_of_dvd_right
      exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans this
    obtain ⟨k, hk⟩ := this
    exact ⟨y + p*k, by rw [hk]; ring, hy.add_mul_left_left _⟩

private lemma twist_assoc {R : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [IsDomain R] {x y z b : ℤ} {d : ℕ} (r : R) (hr : phi r = 0)
    (h : IsCoprime x y) (hz : x^5+y^5 = z^3)
    (hd : d = 0 ∧ IsCoprime (x+y) 5 ∨ d = 1)
    (hs : x+y = 25^d * b^3) :
    ∃ (v : Rˣ) (a : R), x + r*y = (r-1)^d * v * a^3 := by
  have hr5 : r^5 = 1 := by
    unfold phi at hr
    linear_combination (r-1) * hr
  have hxy : IsCoprime (x : R) (r*y) :=
    (isCoprime_mul_unit_left_right (.of_pow_eq_one hr5 (by decide)) _ _).mpr h.intCast
  have hd' : d = 0 ∧ IsCoprime ((x : R)+y) 5 ∨ d = 1 := by
    rcases hd with ⟨hd, hc⟩ | hd
    · exact .inl ⟨hd, by simpa using hc.intCast (R := R)⟩
    · exact .inr hd
  have hs' : (x : R)+y = 25^d * (b : R)^3 := by
    simpa using congrArg (Int.cast (R := R)) hs
  obtain ⟨a, ha, hab, ha5⟩ := ramified hr h.intCast hd' hs'
  obtain ⟨c, hc, he⟩ := factor hxy hab ha5 ha
  have : a * c = (z : R)^3 := by
    rw [he, mul_pow, hr5, one_mul]
    simpa using congrArg (Int.cast (R := R)) hz
  obtain ⟨w, v, hv⟩ := exists_associated_pow_of_mul_eq_pow' hc this
  exact ⟨v, w, by rw [ha, ← hv]; ring⟩

/-! ## Cyclotomic specialization -/

open Polynomial IsCyclotomicExtension in
private lemma universal (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] :
    ∃ ρ : 𝓞 K, phi ρ = 0 ∧
      ∀ {R : Type} [CommRing R] (r : R), phi r = 0 → ∃ f : 𝓞 K →+* R, f ρ = r := by
  have hζ := zeta_spec 5 ℚ K
  let pb := hζ.integralPowerBasis
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have eqn : minpoly ℤ pb.gen = ∑ i ∈ Finset.range 5, X^i := by
    rw [hζ.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe,
      ← cyclotomic_prime]
    exact (cyclotomic_eq_minpoly hζ (by decide)).symm
  refine ⟨pb.gen, ?_, ?_⟩
  · have h := minpoly.aeval ℤ pb.gen
    rw [eqn] at h
    simpa [phi, Finset.sum_range_succ] using h
  · intro R _ r hr
    have h : aeval r (minpoly ℤ pb.gen) = 0 := by
      rw [eqn]
      simpa [phi, Finset.sum_range_succ] using hr
    exact ⟨(pb.lift r h).toRingHom, pb.lift_gen r h⟩

/-! ## Unit lemma -/

open NumberField.Units IsCyclotomicExtension.Rat in
private lemma generator (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] :
    ∃ g : (𝓞 K)ˣ, ∀ x, ∃ (m : ℤ) (w : (𝓞 K)ˣ), x = g^m * w^3 := by
  have rk : rank K = 1 := by
    rw [rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      nrRealPlaces_eq_zero K (n := 5) (by decide),
      nrComplexPlaces_eq_totient_div_two 5 K, Nat.totient_prime Nat.prime_five]
  have hto : torsionOrder K = 10 := by
    rw [torsionOrder_eq (n := 5), ite_eq_right (by decide)]
  let i : Fin (rank K) := ⟨0, by omega⟩
  refine ⟨fundSystem K i, fun x => ?_⟩
  obtain ⟨⟨t, f⟩, hx⟩ := (exist_unique_eq_mul_prod K x).exists
  have ht : (t.val : (𝓞 K)ˣ) ^ 10 = 1 := by
    have : t ^ 10 = 1 := by
      rw [← hto]
      exact pow_card_eq_one'
    exact congrArg Subtype.val this
  rw [Fintype.prod_eq_single i] at hx
  · refine ⟨f i, t.val ^ 7, ?_⟩
    rw [← pow_mul, show 7*3 = 10*2 + 1 by decide, pow_add, pow_mul, ht, one_pow,
      pow_one, one_mul, mul_comm]
    exact hx
  · intro j hj
    exfalso
    exact hj (Fin.ext (by omega))

private lemma use_noncube {G : Type*} [CommGroup G] {g : G}
    (gen : ∀ x, ∃ (m : ℤ) (w : G), x = g^m * w^3)
    {e : G} (non : ∀ v : G, v^3 ≠ e) (x : G) :
    ∃ (u : ℕ) (w : G), u < 3 ∧ x = e^u * w^3 := by
  obtain ⟨m, v, rfl⟩ := gen e
  have hm : ¬3 ∣ m := by
    rintro ⟨k, rfl⟩
    apply non (g^k * v)
    rw [mul_pow, mul_comm 3 k, zpow_mul, zpow_ofNat]
  obtain ⟨n, w, rfl⟩ := gen x
  obtain ⟨u, hu, k, hk⟩ : ∃ u : ℕ, u < 3 ∧ 3 ∣ n - m*u := by
    have h : (m : ZMod 3) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).not.mpr hm
    refine ⟨((n : ZMod 3) / m).val, ZMod.val_lt _, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_div_cancel₀ _ h,
      sub_self]
  refine ⟨u, (v^u)⁻¹ * (g^k * w), hu, ?_⟩
  rw [show n = m*u + k*3 by omega, zpow_add, zpow_mul, zpow_mul, zpow_natCast,
    mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm 3, pow_mul, inv_pow]
  simp [mul_assoc, zpow_ofNat]

/-! ## Conclusion -/

private lemma conclusion (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K]
    {x y z : ℤ} (h : IsCoprime x y) (hz : x^5+y^5 = z^3) :
    ∃ b d u, d < 2 ∧ u < 3 ∧ Conditions x y b d u := by
  have := IsCyclotomicExtension.Rat.five_pid K
  obtain ⟨d, b, hd, hs⟩ := sum_descent h hz
  obtain ⟨ρ, hρ, maps⟩ := universal K
  obtain ⟨v, a, hv⟩ := twist_assoc ρ hρ h hz hd hs

  obtain ⟨e, he⟩ : IsUnit (1+ρ) := by
    apply IsUnit.of_mul_eq_one (-(ρ + ρ^3))
    unfold phi at hρ
    linear_combination -hρ
  have noncube (w : (𝓞 K)ˣ) : w^3 ≠ e := by
    obtain ⟨f, hf⟩ := maps (2 : ZMod 31) (by decide)
    intro hw
    have : ∀ i : ZMod 31, i^3 ≠ 1+2 := by decide +kernel
    apply this (f w)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hw, he, map_add, map_one, hf]
  obtain ⟨_, gen⟩ := generator K
  obtain ⟨u, w, hu, rfl⟩ := use_noncube gen noncube v
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, he,
    mul_assoc, mul_assoc, ← mul_pow] at hv

  refine ⟨b, d, u, by omega, hu, h, hs, ?_⟩
  intro R _ r hr
  obtain ⟨f, hf⟩ := maps r hr
  refine ⟨f (w*a), ?_⟩
  simpa only [map_add, map_mul, map_intCast, map_pow, map_one, map_sub, hf, mul_assoc]
    using congrArg f hv

/-- The six possibilities indexed by the power of `ζ-1` and the unit twist. -/
public theorem descent {x y z : ℤ} (h : IsCoprime x y)
    (hz : x^5+y^5 = z^3) :
    ∃ b d u, d < 2 ∧ u < 3 ∧ Conditions x y b d u := by
  refine @conclusion (CyclotomicField 5 ℚ) _ _ ?_ x y z h hz
  -- Reconcile the rational-algebra instances.
  rw [show DivisionRing.toRatAlgebra = CyclotomicField.algebra 5 ℚ from Subsingleton.elim ..]
  exact CyclotomicField.isCyclotomicExtension 5 ℚ

end OAI.NumberTheory.Beal.Pair.Fifth

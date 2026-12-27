module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Smooth
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Cyclotomic polynomials on labels and a kernel of reduction

Divisibility by `idealPoly` at n is detected by vanishing of the masses at level n+1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common P6 Comparator.Kato
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-- The parameters varying in the supersingular calculations. -/
structure Plan (p : Primes) where
  a : ℤ
  odd : p.val ≠ 2
  dvd : (p.val : ℤ) ∣ a
  g : A p
  gen : Generator g

namespace Plan
open Finset Filter
variable (s : Plan p)

/-- Our level n is Φ order p^(n+1), over conductor p^(n+1).
This element generates the kernel to that conductor. -/
def idealPoly (p : Primes) {R : Type} [CommRing R] (t : R) (n : ℕ) : R :=
  t^(p.val^n) - 1

lemma generator_gamma (ho : p.val ≠ 2) : Generator (Brand.γ p) := by
  intro n
  rw [Nat.add_comm, ← show Brand.rad p = 1 by simp [Brand.rad, ho]]
  exact Brand.order_γ p n

def tick (n : ℕ) := s.g ^ (p.val^n)

lemma reduce_tick (n : ℕ) : reduce p (n+1) (s.tick n) = 1 := by
  rw [tick, map_pow, ← s.gen n, pow_orderOf_eq_one]

lemma card_deck (ho : p.val ≠ 2) (n : ℕ) :
    Nat.card (Deck p (n+1)) = Nat.card (Brand.Δ p) * p.val^n := by
  rw [Nat.add_comm, ← show Brand.rad p = 1 by simp [Brand.rad, ho]]
  exact Brand.card_ρ p n

lemma tick_inj (n m : ℕ) :
    Set.InjOn (fun i : ℕ => reduce p (n+m+1) (s.tick n) ^ i) (Set.Iio (p.val^m)) := by
  have hh : orderOf (reduce p (n+m+1) (s.tick n)) = p.val^m := by
    have pos : 0 < p.val^n := pow_pos p.prop.pos _
    rw [tick, map_pow, orderOf_pow_of_dvd pos.ne', s.gen, pow_add, Nat.mul_div_cancel_left _ pos]
    rw [s.gen, pow_add]
    exact dvd_mul_right ..
  rw [← hh]
  exact pow_injOn_Iio_orderOf

lemma tick_surj (n m : ℕ) (h : n+1 ≤ n+m+1) (x : Deck p (n+m+1)) (hx : down h x = 1) :
    ∃ i < p.val^m, reduce p (n+m+1) (s.tick n) ^ i = x := by
  let lift (d : Deck p (n+1)) := if d = 1 then 1 else reduce p (n+m+1) (up _ d)
  have lift_red (d) : down h (lift d) = d := by
    unfold lift
    split
    · rw [map_one]; exact (by symm; assumption)
    · rw [down_reduce, reduce_up]
  let f (z : Deck p (n+1) × Fin (p.val^m)) := lift z.1 * reduce p (n+m+1) (s.tick n) ^ z.2.val
  have red (z) : down h (f z) = z.1 := by
    rw [map_mul, lift_red, map_pow, down_reduce, reduce_tick, one_pow, mul_one]
  have surj : Function.Surjective f := by
    apply (Finite.injective_iff_surjective_of_equiv
      (Finite.card_eq.mp (by rw [Nat.card_prod, card_deck s.odd, card_deck s.odd,
        Nat.card_fin, pow_add, mul_assoc])).some).mp
    intro z z' e
    have ee : z.1 = z'.1 := by rw [← red, ← red z', e]
    refine Prod.ext ee (Fin.ext (s.tick_inj n m z.2.isLt z'.2.isLt ?_))
    unfold f at e
    rw [ee] at e
    exact mul_left_cancel e
  obtain ⟨z, rfl⟩ := surj x
  rw [red] at hx
  exact ⟨z.2, z.2.isLt, by simp only [f, lift, hx, _root_.ite_true, one_mul]⟩

/-- Φ replicates masses to the next level. -/
lemma mass_phi (n : ℕ) (b : Deck p (n+1+1)) (x : Ω p) :
    mass _ b (phi p (lab s.g) n * x) = mass (n+1) (drop (n+1) b) x := by
  let u := reduce p (n+1+1) (s.tick n)
  have du : drop (n+1) u = 1 := by rw [drop, down_reduce, reduce_tick]
  rw [phi, sum_mul, map_sum, ← mass_drop (n+1)]
  refine sum_nbij (fun i => (u^i)⁻¹ * b) ?_ ?_ ?_ ?_
  · intro i _
    simp [du]
  · intro i hi j hj eq
    have hi' : i < p.val^1 := by rw [pow_one]; exact mem_range.mp hi
    have hj' : j < p.val^1 := by rw [pow_one]; exact mem_range.mp hj
    exact s.tick_inj n 1 hi' hj' (inv_injective (mul_right_cancel eq))
  · intro d hd
    have hb := (mem_filter.mp hd).2
    have eq : drop (n+1) (b / d) = 1 := by rw [map_div, hb, div_self']
    obtain ⟨i, hi, hiu⟩ := s.tick_surj n 1 _ _ eq
    rw [pow_one] at hi
    refine ⟨i, mem_range.mpr hi, ?_⟩
    change u^i = _ at hiu
    dsimp only
    rw [hiu, inv_div, div_mul_cancel]
  · intro i _
    rw [← map_pow, ← map_pow, mass_lab_mul, map_pow]
    rfl

private lemma closed_dvd (c : Ω p) : IsClosed {z | c ∣ z} := by
  rw [show {z | c ∣ z} = Set.range (c * ·) from Set.ext fun _ =>
    exists_congr fun _ => eq_comm]
  exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

lemma lab_dvd (n : ℕ) {a b : A p} (h : reduce p (n+1) a = reduce p (n+1) b) :
    idealPoly p (lab s.g) n ∣ lab a - lab b := by
  have ex (m) : ∃ i : ℕ, reduce p (n+m+1) (s.tick n ^ i * b) = reduce p (n+m+1) a := by
    obtain ⟨i, _, eq⟩ := s.tick_surj n m (by omega) (reduce p _ (a / b))
      (by rw [down_reduce, map_div, h, div_self'])
    exact ⟨i, by rw [map_mul, map_pow, eq, map_div, div_mul_cancel]⟩
  choose i hi using ex
  have lim : Tendsto (fun m => s.tick n ^ i m * b) atTop (nhds a) := by
    rw [(Units.continuous_val.isClosedEmbedding Units.val_injective).tendsto_nhds_iff,
      (Brand.red_basis p _).tendsto_right_iff]
    intro k _
    filter_upwards [eventually_ge_atTop k] with m hm
    exact congrArg Units.val (Brand.ρ_mono p (show k ≤ n+m+1 by omega) (hi m))
  have cont : Continuous (lab (p := p)) :=
    Units.continuous_val.comp (split p).continuous_ψ
  refine (closed_dvd (idealPoly p (lab s.g) n)).mem_of_tendsto
    (((cont.tendsto a).comp lim).sub_const (lab b)) (Eventually.of_forall fun m => ?_)
  change _ ∣ lab (s.tick n ^ i m * b) - lab b
  rw [map_mul, ← sub_one_mul, tick, map_pow, map_pow]
  apply dvd_mul_of_dvd_left
  simpa only [idealPoly, one_pow] using sub_dvd_pow_sub_pow ((lab s.g)^(p.val^n)) 1 (i m)

lemma mass_ker (n : ℕ) (x : Ω p) :
    idealPoly p (lab s.g) n ∣ x ↔ ∀ b, mass (n+1) b x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ b
    have r : idealPoly p (lab s.g) n = lab (s.tick n) - 1 := by rw [tick, map_pow, idealPoly]
    rw [r, sub_mul, one_mul, map_sub, mass_lab_mul, reduce_tick, inv_one, one_mul, sub_self]
  intro hx
  let B (x : Ω p) := x - ∑ b, mass (n+1) b x • lab (up (n+1) b)
  have add (x y) : B (x+y) = B x + B y := by
    simp only [B, map_add, add_smul, sum_add_distrib]
    abel
  let L : Submodule (Z p) (Ω p) := {
    carrier := {x | idealPoly p (lab s.g) n ∣ B x}
    add_mem' {x y} hx hy := by rw [_root_.Set.mem_ofPred_eq, add]; exact dvd_add hx hy
    zero_mem' := by simp [B]
    smul_mem' c x hx := by
      have eq : B (c • x) = c • B x := by
        simp only [B, map_smul, smul_sub, smul_sum, smul_assoc]
      rw [_root_.Set.mem_ofPred_eq, eq, Algebra.smul_def]
      exact dvd_mul_of_dvd_right hx _
  }
  have all : x ∈ L := by
    refine tower_ψ_induction (split p).toTower L ?_ ?_ x
    · intro a
      change _ ∣ B (lab a)
      simp only [B, mass_lab, ite_smul, zero_smul, one_smul, sum_ite_eq', mem_univ, _root_.ite_true]
      exact s.lab_dvd n (reduce_up ..).symm
    · have hc : Continuous B :=
        continuous_id.sub (continuous_finsetSum _ fun b _ => (continuous_mass _ b).smul continuous_const)
      exact (closed_dvd _).preimage hc
  change _ ∣ B x at all
  simpa [B, hx] using all

lemma zero_mass (x : Ω p) :
    lab s.g - 1 ∣ x ↔ ∀ b, mass 1 b x = 0 := by
  simpa [idealPoly] using s.mass_ker 0 x

open PowerSeries

lemma y_associated (k : ℕ) : Associated (eta p k s.g - 1) X := by
  let t : Plan p := { s with g := Brand.γ p, gen := generator_gamma s.odd }
  have ey : eta p k t.g = 1 + X := Brand.char_γ _
  rw [show X = eta p k t.g - 1 by rw [ey, add_sub_cancel_left]]
  suffices ∀ a b : Plan p, eta p k a.g - 1 ∣ eta p k b.g - 1 from
    associated_of_dvd_dvd (this s t) (this t s)
  intro a b
  have : lab a.g - 1 ∣ lab b.g - 1 := by rw [a.zero_mass, ← b.zero_mass]
  simpa only [map_sub, map_one, cut_lab] using map_dvd (cut k) this

lemma y_dvd (k : ℕ) (x : Λ p) :
    eta p k s.g - 1 ∣ x ↔ constantCoeff x = 0 := by
  rw [(s.y_associated k).dvd_iff_dvd_left, X_dvd_iff]

lemma const_label (k : ℕ) : constantCoeff (eta p k s.g) = 1 := by
  have h := (s.y_dvd k _).mp dvd_rfl
  rwa [map_sub, map_one, sub_eq_zero] at h

lemma y_ne (k : ℕ) : eta p k s.g - 1 ≠ 0 :=
  fun h => X_ne_zero ((zero_dvd_iff.mp (h ▸ (s.y_associated k).dvd)))

lemma residue_a : (s.a : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr s.dvd

include s in
lemma residue_two : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => s.odd ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp h)

include s in
lemma unit_two : IsUnit (2 : Λ p) := by
  have h : IsUnit (2 : Z p) := by
    rw [← isUnit_map_iff PadicInt.toZMod, map_ofNat, isUnit_iff_ne_zero]
    exact s.residue_two
  simpa only [map_ofNat] using h.map (C (R := Z p))

lemma unit_sub : IsUnit ((s.a : Z p) - 2) := by
  rw [← isUnit_map_iff PadicInt.toZMod, map_sub, map_intCast, map_ofNat, residue_a, zero_sub,
    isUnit_iff_ne_zero, neg_ne_zero]
  exact s.residue_two

lemma tests_dvd (k n : ℕ) (x : Λ p)
    (h : ∀ (χ : Chars p (n+1)) (ev : Λ p →+* ℂ),
      Tests (j p) (eta p k) χ ev → ev x = 0) :
    idealPoly p (eta p k s.g) n ∣ x := by
  have d := map_dvd (cut k) ((s.mass_ker n _).mpr (tests_zero k (n+1) x h))
  have e : cut k (fold k x) = 2*x := (split p).cut_fold ..
  rw [idealPoly, map_sub, map_pow, cut_lab, map_one, e] at d
  exact s.unit_two.dvd_mul_left.mp d

lemma p_ne : (p.val : Z p) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero

lemma denom_unit : IsUnit ((p.val : Z p) - (s.a : Z p) - -1) := by
  rw [← isUnit_map_iff PadicInt.toZMod]
  simp [s.residue_a]

/-! The sum of all Teichmuller labels and its effect at conductor p. -/

def tame (p : Primes) : Ω p := ∑ d : Brand.Δ p, lab (Brand.teich p d)

def bonus (p : Primes) (k : ℕ) : Z p :=
  if (p.val - 1) ∣ k then (p.val : Z p) - 1 else 0

lemma mass_tame (ho : p.val ≠ 2) (b : Deck p 1) (x : Ω p) :
    mass 1 b (tame p * x) = ∑ c, mass 1 c x := by
  suffices ∀ b : Deck p (Brand.rad p),
      mass _ b (tame p * x) = ∑ c, mass (Brand.rad p) c x by
    rw [show Brand.rad p = 1 by simp [Brand.rad, ho]] at this
    exact this b
  intro d
  rw [tame, sum_mul, map_sum]
  refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight d)) _ _ fun c => ?_
  rw [mass_lab_mul, show reduce p _ (Brand.teich p c) = c from Brand.reduce_teich ..]
  rfl

lemma cut_tame (ho : p.val ≠ 2) (k : ℕ) :
    cut k (tame p) = C (bonus p k) := by
  let τ := (k : Brand.Branch p)
  suffices ∑ d, (Brand.turn τ d).val = bonus p k by
    rw [tame, map_sum, ← this, map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [cut_lab]
    exact Brand.char_teich τ d
  have tau : τ = 0 ↔ (p.val - 1) ∣ k := by
    rw [← Brand.period_odd p ho]
    exact ZMod.natCast_eq_zero_iff ..
  have t0 (d : Brand.Δ p) : Brand.turn 0 d = 1 := by simp [Brand.turn_apply]
  unfold bonus
  split
  · next h =>
      rw [tau.mpr h]
      simp only [t0, Units.val_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, Brand.card_Δ, Brand.period_odd p ho,
        Nat.cast_sub p.prop.one_le, Nat.cast_one]
  · next h =>
      by_contra ne
      apply h
      rw [← tau]
      refine Brand.turn_injective p (MonoidHom.ext fun d => ?_)
      rw [t0]
      refine Units.ext (mul_right_cancel₀ ne ?_)
      rw [Units.val_one, one_mul, mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft d) _ _ fun e => ?_
      change _ = (Brand.turn τ (d*e)).val
      rw [map_mul, Units.val_mul]

lemma denom_ne : (p.val : K p) - s.a - -1 ≠ 0 := by
  simpa using (s.denom_unit.map (algebraMap (Z p) (K p))).ne_zero

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

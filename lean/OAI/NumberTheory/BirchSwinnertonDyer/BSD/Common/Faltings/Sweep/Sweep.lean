module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# An integral convolution identity

For a finite field F of order q = p^m odd, consider the convolution operators

  S_i f(x) = ∑ u : Fˣ, [u⁻¹] ^ (p ^ i) f(x + u),

using Teichmüller character. Take R = product of S_i ^ (p-1) over 0 ≤ i < m.
Then R f(0) = c (q f(0) - ∑ x, f(x)), for a **unit** c.

We use symmetry in characteristic zero and a polynomial calculation in
characteristic p, where S_i acts (up to sign) like a derivative with respect
to X^(p^i).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Sweep

open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Type} [CommRing A] (χ : Fˣ →* A)

/-- One shift. -/
def step (p i : ℕ) : Module.End A (F → A) where
  toFun f x := ∑ u : Fˣ, χ u⁻¹ ^ (p ^ i) * f (x + u)
  map_add' f g := funext fun x => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun x => by simp [Finset.mul_sum, mul_left_comm]

lemma step_apply (p i : ℕ) (f : F → A) (x : F) :
    step χ p i f x = ∑ u : Fˣ, χ u⁻¹ ^ (p ^ i) * f (x + u) := rfl

def sweep (p : ℕ) : ℕ → Module.End A (F → A)
| 0 => 1
| i + 1 => step χ p i ^ (p - 1) * sweep p i

/-! ## Symmetry -/

variable {p : ℕ}

private lemma scale_step (u : Fˣ) (i : ℕ) {f g : F → A} {r : A}
    (h : ∀ x, f x = r * g (u * x)) (x : F) :
    step χ p i f x = (χ u ^ (p ^ i) * r) * step χ p i g (u * x) := by
  rw [step_apply, step_apply, ← Equiv.sum_comp (Equiv.mulLeft u)
    (fun v => χ v⁻¹ ^ (p ^ i) * g (u * x + v)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h, mul_add, show (Equiv.mulLeft u) v = u * v from rfl, Units.val_mul]
  have : v⁻¹ = u * (u * v)⁻¹ := by rw [mul_comm u v, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [this, map_mul, mul_pow]
  ring

private lemma scale_step_pow (u : Fˣ) (i n : ℕ) {f g : F → A} {r : A}
    (h : ∀ x, f x = r * g (u * x)) (x : F) :
    (step χ p i ^ n) f x = (χ u ^ (p ^ i * n) * r) * (step χ p i ^ n) g (u * x) := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [pow_succ', Nat.mul_succ, add_comm, pow_add, mul_assoc _ _ r]
    exact scale_step (p := p) χ u i ih x

private lemma scale_sweep (hp : 1 < p) (u : Fˣ) (m : ℕ) {f g : F → A}
    (h : ∀ x, f x = g (u * x)) (x : F) :
    sweep χ p m f x = χ u ^ (p ^ m - 1) * sweep χ p m g (u * x) := by
  induction m generalizing x with
  | zero => simpa [sweep] using h x
  | succ m ih =>
    have : p ^ m.succ - 1 = p ^ m * (p - 1) + (p ^ m - 1) := by
      rw [pow_succ]
      conv_lhs => rw [show p ^ m * p = p ^ m * ((p - 1) + 1) by rw [Nat.sub_add_cancel hp.le]]
      rw [mul_add, mul_one, Nat.add_sub_assoc (Nat.one_le_pow _ _ hp.le)]
    rw [this, pow_add]
    exact scale_step_pow (p := p) χ u m _ ih x

private def spike (a : F) : F → A := fun x => if x = a then 1 else 0

private def coeff (p m : ℕ) := sweep χ p m (spike 1) 0

private lemma sweep_zero (hp : 1 < p) {m : ℕ} (hm : Fintype.card F = p ^ m) {f : F → A}
    (h : f 0 = 0) : sweep χ p m f 0 = (∑ x, f x) * coeff χ p m := by
  have he : f = ∑ x, f x • spike x := by ext y; simp [spike]
  conv_lhs => rw [he, map_sum, Finset.sum_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = 0
  · rw [hx, h, zero_mul, zero_mul]
  let u := Units.mk0 x hx
  have e := scale_sweep χ hp u m (f := spike 1) (g := spike x) (fun y => by
    change spike (A := A) 1 y = spike x (x * y)
    simp [spike, mul_eq_left₀ hx]) 0
  have hu : u ^ (p ^ m - 1) = 1 := by rw [← hm, ← Fintype.card_units]; exact pow_card_eq_one
  rw [← map_pow, hu, map_one, one_mul, mul_zero] at e
  rw [← e]
  rfl

private lemma formula [IsDomain A] (hp : 1 < p) {m : ℕ} (hm : Fintype.card F = p ^ m)
    (u : Fˣ) (hu : χ u ≠ 1) (f : F → A) :
    sweep χ p m f 0 = coeff χ p m * ((∑ x, f x) - Fintype.card F * f 0) := by
  let g := fun _ : F => f 0
  have h0 : step χ p 0 g = 0 := by
    ext x
    have e := scale_step (p := p) χ u 0 (f := g) (g := g) (r := 1) (fun _ => by rw [one_mul]) x
    have e' : step χ p 0 g (u * x) = step χ p 0 g x := rfl
    rw [pow_zero, pow_one, mul_one, e'] at e
    exact (mul_eq_zero.mp (show (χ u - 1) * step χ p 0 g x = 0 by
      rw [sub_mul, one_mul, ← e, sub_self])).resolve_left (sub_ne_zero.mpr hu)
  have h1 (n : ℕ) : sweep χ p (n + 1) g = 0 := by
    induction n with
    | zero =>
      rw [sweep, sweep, mul_one, show p - 1 = p - 2 + 1 by omega, pow_succ, Module.End.mul_apply,
        h0, map_zero]
    | succ n ih => rw [sweep, Module.End.mul_apply, ih, map_zero]
  cases m with
  | zero =>
    exact absurd hm (by simpa using (Fintype.one_lt_card (α := F)).ne')
  | succ m =>
    have e := sweep_zero χ hp hm (f := f - g) (sub_self _)
    rw [map_sub, h1, sub_zero] at e
    rw [e, mul_comm]
    simp [g, Finset.sum_sub_distrib]

variable {B : Type} [CommRing B] (φ : A →+* B) (ψ : Fˣ →* B) (h : ∀ u, φ (χ u) = ψ u)

include h in
private lemma map_coeff (p m : ℕ) : φ (coeff χ p m) = coeff ψ p m := by
  have he (i n : ℕ) {f : F → A} {g : F → B} (fg : ∀ x, φ (f x) = g x) (x) :
      φ ((step χ p i ^ n) f x) = (step ψ p i ^ n) g x := by
    induction n generalizing x with
    | zero => simpa using fg x
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        step_apply, step_apply, map_sum]
      simp only [map_mul, map_pow, h, ih]
  suffices ∀ x : F, φ (sweep χ p m (spike 1) x) = sweep ψ p m (spike 1) x from this 0
  induction m with
  | zero => simp [sweep, spike]
  | succ m ih => exact he m _ ih

/-! ## In characteristic p -/

section
variable (p : ℕ) [Fact p.Prime] [CharP F p]

private def taut : Fˣ →* F := Units.coeHom _

omit [Fact p.Prime] [CharP F p] in
private lemma sum_uv (hq : 2 < Fintype.card F) (j : ℕ) (hj : j < Fintype.card F) :
    ∑ u : Fˣ, (u⁻¹ : Fˣ).val * (u : F) ^ j = if j = 1 then -1 else 0 := by
  cases j with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [← Equiv.sum_comp (Equiv.inv Fˣ)]
    have := FiniteField.sum_pow_units F 1
    rw [_root_.ite_eq_right (Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega))] at this
    simpa using this
  | succ j =>
    have e (u : Fˣ) : (u⁻¹ : Fˣ).val * (u : F) ^ j.succ = (u : F) ^ j := by
      rw [pow_succ', ← mul_assoc, Units.inv_mul, one_mul]
    simp_rw [e]
    rw [FiniteField.sum_pow_units]
    by_cases h : j = 0
    · simp [h]
    rw [_root_.ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) (by omega)), _root_.ite_eq_right (by omega)]

omit [Fact p.Prime] [CharP F p] in
private lemma deriv (hq : 2 < Fintype.card F) {n : ℕ} (hn : 1 ≤ n) (hn' : n < Fintype.card F) (x : F) :
    ∑ u : Fˣ, (u⁻¹ : Fˣ).val * (x + u) ^ n = -(n : F) * x ^ (n - 1) := by
  simp_rw [add_comm x, add_pow, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem 1 (by simpa)]
  · rw [sum_uv hq _ (by omega), _root_.ite_eq_left rfl, Nat.choose_one_right]
    ring
  · intro j hj hj'
    rw [sum_uv hq _ ((Finset.mem_range.mp hj).trans_le hn'), _root_.ite_eq_right hj', zero_mul, zero_mul]

private def mon (p i n : ℕ) : F → F := fun x => (x ^ n) ^ (p ^ i)

private lemma step_deriv (hq : 2 < Fintype.card F) (i : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hn' : n < Fintype.card F) :
    step (F := F) taut p i (mon p i n) = -(n : F) • mon p i (n - 1) := by
  ext x
  have := congrArg (iterateFrobenius F p i) (deriv hq hn hn' x)
  rw [map_sum, map_mul, map_neg, map_natCast] at this
  simp only [map_mul] at this
  exact this

private lemma step_block (hq : 2 < Fintype.card F) (i n : ℕ) (hn : p ≤ n) (hn' : n ≤ Fintype.card F)
    (hd : p ∣ n) (j : ℕ) (hj : j < p) :
    ∃ a : F, a ≠ 0 ∧ (step (F := F) taut p i ^ j) (mon p i (n - 1)) = a • mon p i (n - 1 - j) := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha, e⟩ := ih (by omega)
    rw [pow_succ', Module.End.mul_apply, e, map_smul, step_deriv p hq i (by omega) (by omega),
      smul_smul, Nat.sub_sub _ j]
    refine ⟨_, mul_ne_zero ha (neg_ne_zero.mpr ?_), rfl⟩
    rw [Ne, CharP.cast_eq_zero_iff _ p, Nat.sub_sub, Nat.dvd_sub_iff_right (by omega) hd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private lemma sweep_mon (hq : 2 < Fintype.card F) (i n : ℕ) (hn : n * p ^ i = Fintype.card F) :
    ∃ a : F, a ≠ 0 ∧ sweep (F := F) taut p i (mon p 0 (Fintype.card F - 1)) = a • mon p i (n - 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction i generalizing n with
  | zero =>
    rw [pow_zero, mul_one] at hn
    exact ⟨1, one_ne_zero, by rw [hn, sweep, one_smul]; rfl⟩
  | succ i ih =>
    rw [pow_succ', ← mul_assoc] at hn
    obtain ⟨a, ha, e⟩ := ih _ hn
    have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp only [zero_mul] at hn; omega)
    obtain ⟨b, hb, e'⟩ := step_block p hq i (n * p) (Nat.le_mul_of_pos_left p hn')
      ((Nat.le_mul_of_pos_right _ (pow_pos hp _)).trans_eq hn) (dvd_mul_left _ _) (p - 1) (by omega)
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [sweep, Module.End.mul_apply, e, map_smul, e', smul_smul,
      Nat.sub_sub, Nat.add_sub_of_le hp, show n * p - p = (n - 1) * p by rw [Nat.sub_mul, one_mul]]
    congr 1
    ext x
    simp [mon, pow_succ', pow_mul]

private lemma coeff_taut (hq : 2 < Fintype.card F) {m : ℕ} (hm : Fintype.card F = p ^ m) :
    coeff (F := F) taut p m ≠ 0 := by
  intro h0
  obtain ⟨a, ha, e⟩ := sweep_mon p hq m 1 (by rw [one_mul, hm])
  have ee := sweep_zero taut (Fact.out : p.Prime).one_lt hm (f := mon p 0 (Fintype.card F - 1))
    (by simp [mon, zero_pow (show Fintype.card F - 1 ≠ 0 by omega)])
  rw [e, h0, mul_zero] at ee
  simp [mon, ha] at ee

end

/-- Convolution identity over B with unit detected by reduction A→k. -/
theorem sweep_formula {k : Type} [Field k] [IsDomain B] (ρ : A →+* k) (ι : F →+* k)
    (hρ : ∀ u, ρ (χ u) = ι u.val) (hφ : Function.Injective φ) (hψ : ∀ u, φ (χ u) = ψ u)
    (hq : 2 < Fintype.card F) [Fact p.Prime] [CharP F p] {m : ℕ}
    (hm : Fintype.card F = p ^ m) :
    ∃ c : A, ρ c ≠ 0 ∧ ∀ f : F → B,
      sweep ψ p m f 0 = φ c * ((∑ x, f x) - Fintype.card F * f 0) := by
  refine ⟨coeff χ p m, ?_, ?_⟩
  · let θ := ι.toMonoidHom.comp taut
    rw [map_coeff χ ρ θ hρ, ← map_coeff taut ι θ (fun _ => rfl)]
    exact ((map_ne_zero _).mpr (coeff_taut p hq hm))
  · rw [map_coeff χ φ ψ hψ]
    have : Nontrivial Fˣ := ⟨Fintype.one_lt_card_iff.mp (by rw [Fintype.card_units]; omega)⟩
    obtain ⟨u, hu⟩ := exists_ne (1 : Fˣ)
    refine formula ψ (Fact.out : p.Prime).one_lt hm u (fun e => hu (Units.ext ?_))
    have e' : χ u = 1 := hφ (by rw [hψ, e, map_one])
    exact ι.injective (by rw [← hρ, e', map_one, Units.val_one, map_one])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Sweep

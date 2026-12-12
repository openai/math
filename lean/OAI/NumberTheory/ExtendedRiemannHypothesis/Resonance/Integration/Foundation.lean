module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue

/-!
# Initial labels and scales of a pulse

Encoding of the labels as algebraic integers, initial view with variants
for pricing, and choice of scales satisfying numerical bounds.
-/

@[expose] public section
noncomputable section

open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-!
## Arithmetic of the initial labels

We run a pulse on three independent labels (subsequently the label
set will be extended many times). Two labels are vectors of independent
digits, the third is a permutation of lanes. We encode the digit
vectors by one vector of pairs (lead, full) of algebraic integers
using fixed representatives.

See "Input and assigned degree" in the pulse construction. In particular:

* Low and high pulses are built the same way. In the high case we won't
  use the second digit label or the second component.
* We don't store all coefficients of the paper's polynomial, just the
  leading signal and full value at `α`.
-/

/-- Initial label set (`Y`, permutation, `A`). -/
abbrev Labels (q n : ℕ) :=
  ((Fin n → ZMod q) × Equiv.Perm (Fin n)) × (Fin n → ZMod q)

namespace Initial

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {q n : ℕ}

/-- The controller label. -/
def ctrl (e : Labels q n) : Equiv.Perm (Fin n) :=
  e.1.2

/-- Paired input (lead, full), encoding `Y` and `A`. -/
def input : Sig n (Labels Q.q n) (𝓞 K × 𝓞 K) :=
  fun l e ↦ (Q.repOne (e.1.1 l), Q.repOne (e.2 l) + Q.α * Q.repOne (e.1.1 l))

/-- Log-width bound for the input, constant in asymptotics. -/
def height : ℝ :=
  2 * (Q.c + Q.C) + Real.log 2

lemma height_ge : Q.c + Q.C ≤ height Q := by
  unfold height
  linarith [Q.c_pos, Q.C_pos, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

lemma height_pos : 0 < height Q :=
  (add_pos Q.c_pos Q.C_pos).trans_le (height_ge Q)

variable (l : Fin n) (e : Labels Q.q n)

lemma width_fst : WidthLE (input Q l e).1 (height Q) :=
  (Q.width_repOne _).mono (height_ge Q)

lemma width_snd : WidthLE (input Q l e).2 (height Q) := by
  rw [height, two_mul]
  refine .add_same ((Q.width_repOne _).mono ?_) (Q.width_α.mul (Q.width_repOne _))
  exact le_add_of_nonneg_right (add_pos Q.c_pos Q.C_pos).le

lemma res_fst : Q.res (input Q l e).1 = e.1.1 l :=
  Q.res_repOne _

lemma res_snd : Q.res (input Q l e).2 = e.2 l := by
  simp [input]

lemma residual :
    (input Q l e).2 - Q.α * (input Q l e).1 = Q.repOne (Q.res (input Q l e).2) := by
  rw [res_snd]
  exact add_sub_cancel_right _ _

end Initial

namespace Initial

/-!
## The initial tensor before constructing a pulse

Independent labels as in the mirror bound, times one more independent
vector. When applying the birth cost estimates we'll keep track of the
price in three variants:

* the tensor itself;
* with copies of the added vector (`extra`);
* with the reveal from the mirror bound as well.

We also define the toll for such extra copies, a difference of widths.
-/

open Reflection.Mirror

variable {q : ℕ} (p : Params q) (n : ℕ)

/-- Initial state before extensions. -/
abbrev start [Fact q.Prime] : Birth.State where
  E := Labels q n
  view := (baseView q n p.Ssites p.Kinsites).prod (View.copies p.Kinsites id)

variable {n}

/-- Variant with extra copies of `A`. -/
def extra (D : Finset Plane) : View Plane (Labels q n) :=
  View.copies D Prod.snd

/-- Toll per lane for extra copies of `A`. -/
def toll (D : Finset Plane) : ℝ :=
  Real.log q * ((p.Kin ⊔ Cell.hull D).width - p.Kin.width)

/-- Revealing the mirror vector at (-1,1). -/
def reveal : View Plane (Labels q n) :=
  View.copy !₂[-1, 1] (permuted ∘ Prod.fst)

lemma extra_empty : extra (q := q) (n := n) ∅ = ⊥ := by
  ext
  simp [extra]

lemma toll_empty : toll p ∅ = 0 := by
  rw [toll, Cell.hull_empty, show (0 : Cell) = ⊥ from rfl, sup_bot_eq, sub_self, mul_zero]

variable (n)

lemma holds_ctrl [Fact q.Prime] : (start p n).center.HoldsOn p.S ctrl := by
  rw [Params.S, Cell.coe_hull]
  exact .convexHull (.insert_zero fun _ hx ↦ .actual fun _ _ h ↦ h.1.1.2 hx)

lemma held_input {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (p : Params Q.q) : Held (start p n).view p.Kin (input Q) := by
  intro i
  rw [Params.Kin, Cell.coe_hull]
  refine .convexHull (.insert_zero fun _ hx ↦ .actual ?_)
  intro e e' h
  have hy : e.1.1 = e'.1.1 := h.1.1.1 hx
  have ha : e.2 = e'.2 := h.1.2 hx
  simp only [input, hy, ha]

variable [Fact q.Prime]
open scoped Classical

lemma start_extra (D : Finset Plane) :
    ((start p n).view ⊔ extra D : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites).prod (View.copies (p.Kinsites ∪ D) id) := by
  ext
  simp only [extra, View.rel_sup, View.rel_prod, View.rel_copies, Finset.mem_union,
    or_imp, and_assoc, id_eq]

lemma start_extra_reveal (D : Finset Plane) :
    ((start p n).view ⊔ extra D ⊔ reveal : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted).prod
        (View.copies (p.Kinsites ∪ D) id) := by
  rw [start_extra]
  ext
  simp only [reveal, View.rel_sup, View.rel_prod, View.rel_copy, Function.comp_apply]
  exact and_right_comm

end Initial

/-!
## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions.
-/

open Primes

/-- Bound constant in low digits and raw seeds. -/
def exponent : ℕ := 200000

lemma exponent_pos : 0 < exponent := by decide

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}

/-- Parameters tuned to a digit. -/
structure Tuned (p : Params Q.q) (d : Digit s) : Prop where
  prime_large : 10 ^ 6 ≤ Q.q
  B : p.B = d.R
  k : p.k = if d.low then s.m else Q.q
  input : Initial.height Q ≤ Real.log p.B
  input_le : Initial.height Q ≤ s.b
  prime_le : (Q.q : ℝ) ≤ Real.log p.B
  secant : 1000 * (Q.q : ℝ) ^ 2 ≤ p.B

/-- Eventually every digit admits tuned parameters with `B` arbitrarily large. -/
lemma exists_tuned (sa : ScaleParams) (hq : 10 ^ 6 ≤ Q.q) (x : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s, ∃ p : Params Q.q, Tuned Q p d ∧ x ≤ p.B := by
  filter_upwards [Digit.eventually_R_ge (1000 * (Q.q : ℝ) ^ 2),
    Digit.eventually_R_ge (Real.exp Q.q),
    Digit.eventually_R_ge (Real.exp (Initial.height Q)), Digit.eventually_R_ge x,
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Initial.height Q))]
    with s h₁ h₂ h₃ h₄ h₅ d
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [h₁ d]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R
      q_ge := Q.q_one_lt
      k_ge := by split; exact s.m_ge; exact Q.q_one_lt
      k_pow := by
        split
        · exact ⟨_, s.m_pow⟩
        · exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split
        · next h =>
            rw [d.R_low h]
            exact le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      q_bound := hR
      B_ge := by linarith }
  exact ⟨p,
    { prime_large := hq
      B := rfl
      k := rfl
      input := (Real.le_log_iff_exp_le p.B_pos).mpr (h₃ d)
      input_le := h₅
      prime_le := (Real.le_log_iff_exp_le p.B_pos).mpr (h₂ d)
      secant := h₁ d },
    h₄ d⟩

variable {Q} {p : Params Q.q} {d : Digit s}

namespace Tuned

lemma k_low (h : Tuned Q p d) (hl : d.low) : p.k = s.m :=
  h.k.trans (ite_eq_left hl)

lemma k_high (h : Tuned Q p d) (hl : ¬ d.low) : p.k = Q.q :=
  h.k.trans (ite_eq_right hl)

lemma B_low (h : Tuned Q p d) (hl : d.low) : p.B = (s.m : ℝ) ^ 100 :=
  h.B.trans (d.R_low hl)

lemma τ (h : Tuned Q p d) : p.B⁻¹ ≤ d.τ := by
  rw [h.B, ← d.τ_sq]
  exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)

lemma accuracy (h : Tuned Q p d) : p.B⁻¹ ≤ exponent / d.R := by
  rw [h.B, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast exponent_pos) d.R_pos.le

lemma raw_size (h : Tuned Q p d) :
    p.B ^ 2000 ≤ (s.m : ℝ) ^ exponent := by
  rw [h.B, show exponent = 100 * 2000 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.R_pos.le d.R_upper _

private lemma raw_width_aux (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ 5 := by
  rw [h.k_high hl]
  calc
    _ ≤ Real.log p.B * Real.log p.B ^ 4 :=
      mul_le_mul_of_nonneg_right h.prime_le (by positivity)
    _ = _ := by rw [← pow_succ', h.B]

lemma raw_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ exponent :=
  (h.raw_width_aux hl).trans (pow_le_pow_right₀ d.one_le_log_R (by decide))

lemma raw_bank_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log s.m ^ exponent := by
  have hlower : 10 ^ 6 ≤ Real.log d.R :=
    le_trans (by exact_mod_cast h.prime_large) (h.B ▸ h.prime_le)
  have hupper : Real.log d.R ≤ 100 * Real.log s.m := by
    convert Real.log_le_log d.R_pos d.R_upper using 1
    rw [Real.log_pow]
    norm_num
  have hm : 100 ≤ Real.log s.m := by linarith
  calc
    _ ≤ Real.log d.R ^ 5 := h.raw_width_aux hl
    _ ≤ (Real.log s.m ^ 2) ^ 5 := by
      refine pow_le_pow_left₀ (by linarith) (hupper.trans ?_) _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hm (by linarith)
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)

/-- Clearing the leading multiplier by dividing `β` by `k` copies of `α`:
the excess width linear in `k` fits the low-digit allowance. -/
lemma low_width (h : Tuned Q p d) (hl : d.low) {x : 𝓞 K}
    (hx : WidthLE x (p.k * Real.log p.B ^ 4)) :
    WidthLE (Q.quotPow d.j 1 p.k * x)
      (d.j * Q.c + s.m * Real.log d.R ^ exponent) := by
  refine ((Q.width_quotPow _ _ _).mul hx).mono ?_
  rw [← h.k_low hl, Nat.cast_one, one_mul]
  rw [add_assoc]
  refine add_le_add (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)) ?_
  -- (k+1)C + k ℓ⁴ ≤ k ℓ^exponent
  have hC := (Initial.height_ge Q).trans h.input
  have hC' : Q.C ≤ Real.log p.B := by linarith [Q.c_pos]
  have hl3 : 3 ≤ Real.log p.B :=
    le_trans (by exact_mod_cast (show 3 ≤ Q.q from le_trans (by decide) h.prime_large)) h.prime_le
  have hl1 : 1 ≤ Real.log p.B := by linarith
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  calc
    _ ≤ (2 * p.k) * Real.log p.B ^ 4 + p.k * Real.log p.B ^ 4 := by
      have := Q.C_pos
      gcongr
      · linarith
      · exact hC'.trans (le_self_pow₀ hl1 (by decide))
    _ = p.k * (Real.log p.B ^ 4 * 3) := by ring
    _ ≤ p.k * (Real.log p.B ^ 4 * Real.log p.B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ, ← h.B]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (Nat.cast_nonneg _)

end Tuned

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

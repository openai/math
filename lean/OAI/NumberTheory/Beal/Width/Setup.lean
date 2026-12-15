module
public import OAI.NumberTheory.Beal.Width.Low
public import OAI.NumberTheory.Beal.Width.Laws

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter Matrix
open scoped BigOperators

@[expose] public section

structure Setup (K : Type) [Field K] [NumberField K] (D : ℕ) where
  angle : Angle
  q : ℕ
  pos : 0 < q
  aux : FinPlace K
  L : Low K D
  S : Shape aux D q

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
local notation "eK" => finrank ℚ K

namespace Setup
variable (P : Setup K D)

instance : NeZero P.q := ⟨P.pos.ne'⟩

def stage : Stage K P.q := ⟨P.L.δ, P.S.M⟩

def packet {A : Type} (l : A → Leaf K P.q) : Packet K P.q A :=
  ⟨P.angle, P.stage, l⟩

def mix (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) (j : Fin P.q) : 𝓞 K :=
  D * x j + P.L.signal z j

open scoped Classical in
def expand (l : Leaf K P.q) : Leaf K P.q :=
  ⟨l.α × P.L.Digits P.q, fun x => P.mix (l.sig x.1) x.2⟩

def leaf (n : ℕ) : Leaf K P.q :=
  Nat.rec P.S.leaf (fun _ => P.expand) n

def family : Family K := ⟨P.q, P.angle, P.stage, P.leaf⟩

theorem leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem leaf_succ (n) : P.leaf (n+1) = P.expand (P.leaf n) := rfl

include P in
theorem D_two : (2 : ℝ) ≤ D := by exact_mod_cast P.L.gt
include P in
theorem D_pos : (0 : ℝ) < D := two_pos.trans_le P.D_two

theorem width_expand (l) : (P.expand l).width = l.width + log D := by
  have hc : Fintype.card (P.expand l).α = Fintype.card l.α * (D ^ eK) ^ P.q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, P.L.card_digits, Nat.card_eq_fintype_card]
  have hD := P.D_pos
  have he : 0 < eK := Module.finrank_pos
  rw [Leaf.width, Leaf.width, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr P.pos.ne')
      (Nat.cast_ne_zero.mpr he.ne'))]

theorem width (n) : (P.leaf n).width = start P.aux + n * log D := by
  induction n with
  | zero => rw [leaf_zero, Shape.width _ P.pos, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [leaf_succ, width_expand, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

/-- Static constraints. No price statements. -/
structure Static (g : Rate) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le (i : P.L.ι) : P.L.m i ≤ g.n 1
  step_log : eK * log D ≤ g.r 1
  launch_log : log (Nat.card (Res P.aux)) ≤ g.r 1
  width_zero : (P.leaf 0).width ≤ g.r 10
  shaped (n : ℕ) : (P.leaf n).Shaped ε
  tame (n : ℕ) : P.stage.Tame (P.leaf n) (g.r 10)

end Setup

end

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

/-! ### Preserving margins -/

section
variable {B : ℝ} (hB : 0 ≤ B) (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
include hB hlo

private theorem margin_mix (x z j σ) :
    ‖embO σ (P.mix x z j)‖ + B ≤ D * (‖embO σ (x j)‖ + B) := by
  rw [mix, map_add, map_mul, map_natCast]
  refine (add_le_add_left (norm_add_le ..) _).trans ?_
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    ((add_le_add_left (hlo z j σ) _).trans (by rw [← two_mul]; gcongr; exact P.D_two)) _

private theorem power_mix (x z) :
    power B (P.mix x z) ≤ (D : ℝ) ^ 2 * power B x := by
  simp only [power, Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ => Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add, mul_one, ← mul_pow]
  exact add_le_add (one_le_pow₀ (one_le_two.trans P.D_two))
    (pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo x z j σ) _)

open scoped Classical in
private theorem power_expand (l : Leaf K P.q) :
    𝔼 y, power B ((P.expand l).sig y) ≤ (D : ℝ) ^ 2 * 𝔼 x, power B (l.sig x) := by
  change 𝔼 y : l.α × P.L.Digits P.q, power B (P.mix (l.sig y.1) y.2) ≤ _
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ =>
    Finset.expect_le Finset.univ_nonempty (fun z _ => P.power_mix hB hlo (l.sig x) z)

variable {C ε : ℝ} (hs : P.S.Bounds B ε C)
include hs

private theorem power_le (n) :
    𝔼 x, power B ((P.leaf n).sig x) ≤ exp ((P.leaf n).width + sphereTerm K + ε) ^ 2 := by
  induction n with
  | zero =>
    rw [leaf_zero, P.S.width P.pos]
    exact hs.power_le
  | succ n ih =>
    rw [leaf_succ, width_expand]
    refine (P.power_expand hB hlo _).trans <|
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_
    rw [add_comm _ (log D), add_assoc (log D), add_assoc (log D), exp_add (log D),
      exp_log P.D_pos, mul_pow]

private theorem shaped (n) : (P.leaf n).Shaped ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, log_le_iff_le_exp (by positivity),
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  refine le_trans ?_ (P.power_le hB hlo hs n)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ : K →+* ℂ, (1 + ‖embO σ ((P.leaf n).sig x i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      refine Eq.trans ?_ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB

private theorem signal_le {R : ℝ} (hR : 0 ≤ R) (hR' : C + B ≤ R) (n x) :
    Small (R * exp (P.leaf n).width) ((P.leaf n).sig x) := by
  intro j σ
  refine (le_add_of_nonneg_right hB).trans ?_
  induction n with
  | zero =>
    have e : 1 ≤ exp (start P.aux) := one_le_exp_iff.mpr (by
      unfold start
      exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity))
    refine (add_le_add_left (hs.signal x j σ) _).trans (hR'.trans ?_)
    rw [leaf_zero, P.S.width P.pos]
    exact le_mul_of_one_le_right hR e
  | succ n ih =>
    refine (P.margin_mix hB hlo ((P.leaf n).sig x.1) x.2 j σ).trans <|
      (mul_le_mul_of_nonneg_left (ih x.1) P.D_pos.le).trans_eq ?_
    rw [leaf_succ, width_expand, exp_add, exp_log P.D_pos, mul_comm (D : ℝ), mul_assoc]

end

/-! ### Gate size -/

section
variable {R : ℝ} (hR : 1 ≤ R) (hq : (P.q : ℝ) ≤ R)
include hR hq

omit hR in
private theorem sum_le {f : Fin P.q → 𝓞 K} {σ : K →+* ℂ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, ‖embO σ (f i)‖ ≤ u) :
    ‖embO σ (∑ i, f i)‖ ≤ R * u := by
  rw [map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hq hu

private theorem gate_le (hM : ∀ i, Small R (P.S.M i)) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R)
    {x y : Fin P.q → 𝓞 K} {u : ℝ} (hu : 0 ≤ u)
    (hx : Small (R * u) x) (hy : Small (R * u) y) :
    Small (R ^ 9 * u ^ 2) (P.stage.gate x y) := by
  have hR₀ := zero_le_one.trans hR
  let V := R * (R * (R * u))
  have hV : 0 ≤ V := by positivity
  intro k σ
  have hv (z : Fin P.q → 𝓞 K) (hz : Small (R * u) z) (i) :
      ‖embO σ ((P.stage.M *ᵥ z) i)‖ ≤ V := by
    rw [mulVec, dotProduct]
    refine P.sum_le hq (by positivity) (fun j => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul (hM i j σ) (hz j σ) (norm_nonneg _) hR₀
  rw [Stage.gate, Stage.mul, show R ^ 9 * u ^ 2 = R * (R * (R * (V * V))) by unfold V; ring]
  refine P.sum_le hq (by positivity) (fun i =>
    P.sum_le hq (by positivity) (fun j => ?_))
  have h := mul_le_mul (hv x hx i) (hv y hy j) (norm_nonneg _) hV
  split_ifs
  · rw [map_mul, norm_mul]
    exact h.trans (le_mul_of_one_le_left (by positivity) hR)
  · rw [map_mul, norm_mul, map_mul, norm_mul]
    exact mul_le_mul (hd σ) h (by positivity) hR₀
  · rw [map_zero, norm_zero]
    positivity

private theorem tame {B ε C c : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
    (hs : P.S.Bounds B ε C)
    (hR' : C + B ≤ R) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R) (hc : R ^ 9 ≤ exp c)
    (n : ℕ) : P.stage.Tame (P.leaf n) c := by
  have hx := P.signal_le hB hlo hs (zero_le_one.trans hR) hR' n
  constructor
  · intro σ x i
    rw [exp_add, mul_comm]
    exact (hx x i σ).trans (mul_le_mul_of_nonneg_right
      ((le_self_pow₀ hR (by decide)).trans hc) (exp_pos _).le)
  · intro σ x y i
    rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
    have hM : ∀ i, Small R (P.S.M i) := fun i j τ =>
      (hs.mat i j τ).trans ((le_add_of_nonneg_right hB).trans hR')
    exact (P.gate_le hR hq hM hd (exp_pos _).le (hx x) (hx y) i σ).trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end

end Setup

private theorem rate_pow (g : Rate) :
    g.r 100000000 ^ 9 ≤ exp (g.r 10) := by
  rw [g.r_pow, ← log_le_iff_le_exp (by positivity), g.log_r]
  have h1 : ((100000000 * (9 : ℤ) : ℤ) : ℝ) ≤ g.r 1 :=
    le_trans (by norm_num) g.big.le
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by
      rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)))

/-- Static constraints are achievable, independently of angle. -/
public theorem exists_setup (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∀ a : Angle, ∃ P : Setup K D, P.angle = a ∧ P.Static g ε := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨v, C, _hC, b, hb, hs⟩ := exists_shapes (K := K) (one_pos.trans hD) hB hε
  obtain ⟨M, hM⟩ := Finite.exists_le L.m
  obtain ⟨E, hE⟩ := Finite.exists_le fun σ => ‖embO σ L.δ‖
  filter_upwards [Rate.big_n b, Rate.big_n M, Rate.big_r E,
    Rate.big_r (C + B), Rate.big_r (start v), Rate.big_r (log (Nat.card (Res v))),
    Rate.big_r (finrank ℚ K * log D)] with g hb' hm he hc hw hl hd a
  obtain ⟨S, hS⟩ := hs _ (g.n_pos 10000000)
  let P : Setup K D := ⟨a, _, Nat.mul_pos (g.n_pos _) hb, v, L, S⟩
  have hq : P.q ≤ g.n 100000000 := (Nat.mul_le_mul_left _ hb').trans (by
    rw [← g.n_add]; exact g.n_strictMono.monotone (by decide))
  have hr : g.r 1 ≤ g.r 100000000 := g.r_strictMono.monotone (by decide)
  refine ⟨P, rfl, {
    q_lo := Nat.le_mul_of_pos_right _ hb
    q_hi := hq
    m_le := fun i => (hM i).trans hm
    step_log := hd
    launch_log := hl
    width_zero := ?_
    shaped := P.shaped hB hlo hS
    tame := P.tame ?_ ?_ hB hlo hS (hc.trans hr)
      (fun σ => (hE σ).trans (he.trans hr)) (rate_pow g)
  }⟩
  · rw [P.leaf_zero, P.S.width P.pos]
    exact hw.trans (g.r_strictMono.monotone (by decide))
  · rw [← g.r_zero]
    exact g.r_strictMono.monotone (by decide)
  · exact (Nat.cast_le (α := ℝ)).mpr hq |>.trans_eq (g.cast_n _)

end OAI.NumberTheory.Beal.Width

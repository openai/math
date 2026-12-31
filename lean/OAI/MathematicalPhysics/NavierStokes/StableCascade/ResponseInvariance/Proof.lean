module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvarianceStatement
import OAI.Analysis.AsymptoticField.Entropy.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# GS programming: proof

* A seed string on which every short experiment has a large fiber.
* A cube concentration inequality (proved by a one-bit averaging step).
* Two dense sets of strings can be correlated as desired.
* Greedy approximation by dial digits in spite of observational constraints.
* Asymptotic bookkeeping via low entropy. This proves the programming
  lemma against any sufficiently low entropy family of tests.
-/

open OAI.Analysis.AsymptoticField.Entropy
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.ResponseInvariance

open Real (exp cosh)
open Finset

/-- Density at least `exp(-h)`. -/
def Large {X : Type*} [Fintype X] (s : Finset X) (h : ℝ) : Prop :=
  exp (-h) * Fintype.card X ≤ #s

/-! ## Seed string -/

/-- Any family of tests has a seed whose every positive test has substantial density. -/
theorem seed_of_few {X J : Type*} [Fintype X] [Nonempty X] [Fintype J]
    (s : J → Finset X) {h : ℝ} (bound : (Fintype.card J : ℝ) < exp h) :
    ∃ x : X, ∀ j, x ∈ s j → Large (s j) h := by
  classical
  by_contra! bad
  let rare j := if Large (s j) h then ∅ else s j
  have small (j : J) : (#(rare j) : ℝ) ≤ exp (-h) * Fintype.card X := by
    unfold rare
    split
    · simp only [card_empty, Nat.cast_zero]
      positivity
    · exact le_of_not_ge ‹_›
  have cover : univ ⊆ univ.biUnion rare := by
    intro x _
    obtain ⟨j, hx, hj⟩ := bad x
    exact mem_biUnion.mpr ⟨j, mem_univ _, by simpa only [rare, ite_eq_right hj] using hx⟩
  apply lt_irrefl (Fintype.card X : ℝ)
  calc
    _ ≤ ∑ j, (#(rare j) : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le, ← card_univ]
      exact (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _j : J, exp (-h) * Fintype.card X := sum_le_sum (fun j _ => small j)
    _ < exp h * (exp (-h) * Fintype.card X) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right bound (by positivity)
    _ = Fintype.card X := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Seed for all short lists from a pool of labels. -/
theorem seed_of_pool {X T Label : Type*} [Fintype X] [Nonempty X]
    [Fintype Label] [Nonempty Label]
    (pool : Finset T) (lab : T → X → Label) {L : ℕ} {h : ℝ}
    (bound : ((1 + (#pool : ℝ)) * Fintype.card Label) ^ L < exp h) :
    ∃ seed : X, ∀ q : Finset T, q ⊆ pool → #q ≤ L →
      ∃ s : Finset X, Large s h ∧ ∀ x ∈ s, ∀ t ∈ q, lab t x = lab t seed := by
  classical
  let labels (ts : Fin L → Option pool) (x : X) (k : Fin L) :=
    (ts k).elim Classical.ofNonempty (fun t => lab t x)
  let sets (j : (Fin L → Option pool) × (Fin L → Label)) :=
    univ.filter (fun x => labels j.1 x = j.2)
  obtain ⟨seed, good⟩ := seed_of_few sets (h := h) (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, Fintype.card_coe, ← mul_pow, add_comm]
    push_cast
    exact bound)
  refine ⟨seed, fun q sub short => ?_⟩
  obtain ⟨e⟩ : Nonempty (q ↪ Fin L) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let ts : Fin L → Option pool :=
    Function.extend e (fun t => some ⟨t, sub t.prop⟩) (fun _ => none)
  refine ⟨_, good (ts, labels ts seed) (mem_filter.mpr ⟨mem_univ _, rfl⟩), fun x hx t ht => ?_⟩
  have eq : labels ts x = labels ts seed := (mem_filter.mp hx).2
  have := congrFun eq (e ⟨t, ht⟩)
  dsimp only [labels, ts] at this
  rw [e.injective.extend_apply] at this
  exact this

/-! ## Cube concentration -/

namespace Cube

private theorem step_cross {x y k c : ℝ} (hx : x ≤ exp (k + c)) (hy : y ≤ exp (k + c))
    (h : x * y ≤ exp k * exp k) :
    x + y ≤ 2 * exp (k + c ^ 2 / 2) := by
  calc
    _ ≤ exp (k + c) + exp (k - c) := by
      apply le_of_mul_le_mul_left _ (Real.exp_pos (k + c))
      rw [mul_add (exp _) (exp _), show exp (k + c) * exp (k - c) = exp k * exp k by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
      have := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
      linarith only [this, h]
    _ = 2 * exp k * cosh c := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    _ ≤ _ := by
      rw [Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq c) (by positivity)

/-- If diagonal products are bounded by `exp k` and off-diagonal products
by `exp (k+c)`, averaging costs only the quadratic `c²/2`. -/
private theorem step {x₀ x₁ y₀ y₁ k c : ℝ}
    (hn : 0 ≤ x₁ * y₁)
    (h₀ : x₀ * y₀ ≤ exp k) (h₁ : x₁ * y₁ ≤ exp k)
    (h₀₁ : x₀ * y₁ ≤ exp (k + c)) (h₁₀ : x₁ * y₀ ≤ exp (k + c)) :
    ((x₀ + x₁) / 2) * ((y₀ + y₁) / 2) ≤ exp (k + c ^ 2 / 2) := by
  have h := step_cross h₀₁ h₁₀ (by
    rw [show x₀ * y₁ * (x₁ * y₀) = x₀ * y₀ * (x₁ * y₁) by ring]
    exact mul_le_mul h₀ h₁ hn (Real.exp_pos _).le)
  have h' : exp k ≤ exp (k + c ^ 2 / 2) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  linarith only [h, h₀, h₁, h']

variable {ι : Type*} [DecidableEq ι]

open Function (update)

private def avg (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (update x i false) + f (update x i true)) / 2

private theorem avg_eq (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    avg i f x = (f (update x i b) + f (update x i (!b))) / 2 := by
  unfold avg
  cases b
  · rfl
  · rw [add_comm]; rfl

/-- Indicator that the signed product of x and y misses the prescribed sign z. -/
def miss (z x y : Bool) : ℝ := if (x == y) = z then 0 else 1

private theorem avg_step {f g : (ι → Bool) → ℝ} {k c : ℝ} (z : ι → Bool)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    {s : Finset ι} {i : ι} (hi : i ∉ s)
    (h : ∀ x y, f x * g y ≤ exp (k + c * ∑ j ∈ insert i s, miss (z j) (x j) (y j)))
    (x y : ι → Bool) :
    avg i f x * avg i g y ≤ exp (k + c ^ 2 / 2 + c * ∑ j ∈ s, miss (z j) (x j) (y j)) := by
  have hh (a b : Bool) : f (update x i a) * g (update y i b) ≤
      exp (k + c * (∑ j ∈ s, miss (z j) (x j) (y j)) + c * miss (z i) a b) := by
    apply (h _ _).trans_eq
    rw [sum_insert hi, Function.update_self, Function.update_self, mul_add, ← add_assoc,
      add_right_comm]
    -- All the other coordinates still have the original mismatch cost.
    have he : ∀ j ∈ s,
        miss (z j) (update x i a j) (update y i b j) = miss (z j) (x j) (y j) := by
      intro j hj
      have hj' : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [Function.update_of_ne hj', Function.update_of_ne hj']
    rw [sum_congr rfl he]
  rw [add_right_comm, avg_eq i g y (!(z i))]
  apply step (mul_nonneg (hf _) (hg _))
  · simpa [miss] using hh false (!(z i))
  · simpa [miss] using hh true (z i)
  · simpa [miss] using hh false (z i)
  · simpa [miss] using hh true (!(z i))

private theorem avg_nonneg {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (i : ι) (x : ι → Bool) :
    0 ≤ avg i f x :=
  div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)

variable [Fintype ι]

open scoped BigOperators

private theorem expect_avg (i : ι) (f : (ι → Bool) → ℝ) :
    𝔼 x, avg i f x = 𝔼 x, f x := by
  let swap (x : ι → Bool) := update x i (!(x i))
  have hi : Function.Involutive swap := by
    intro x
    dsimp only [swap]
    rw [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
  have he : 𝔼 x, f (swap x) = 𝔼 x, f x :=
    Fintype.expect_equiv (hi.toPerm _) _ _ (fun _ => rfl)
  have hav (x) : avg i f x = (f x + f (swap x)) / 2 := by
    rw [avg_eq _ _ _ (x i), Function.update_eq_self]
  simp only [hav, ← expect_div, expect_add_distrib, he, add_self_div_two]

/-- Tensorize the averaging step, paying `c²/2` in the exponent per coordinate;
the `s`-induction is just over the coordinates remaining to be averaged. Applied
to indicators, this limits the possible Hamming separation of two large sets. -/
private theorem tensor {f g : (ι → Bool) → ℝ} {s : Finset ι} {k c : ℝ} (z : ι → Bool)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (h : ∀ x y, f x * g y ≤ exp (k + c * ∑ j ∈ s, miss (z j) (x j) (y j))) :
    (𝔼 x, f x) * (𝔼 y, g y) ≤ exp (k + #s * (c ^ 2 / 2)) := by
  induction s using Finset.induction generalizing f g k with
  | empty =>
    simp only [sum_empty, mul_zero, card_empty, Nat.cast_zero, zero_mul, add_zero] at h ⊢
    rw [expect_mul]
    refine expect_le univ_nonempty fun x _ => ?_
    rw [mul_expect]
    exact expect_le univ_nonempty fun y _ => h x y
  | insert i s hi ih =>
    rw [← expect_avg i f, ← expect_avg i g, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ← add_assoc, add_right_comm]
    exact ih (avg_nonneg hf i) (avg_nonneg hg i) (avg_step z hf hg hi h)

private theorem indicator {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    {s : Finset X} {h : ℝ} (hs : Large s h) :
    exp (-h) ≤ 𝔼 x, if x ∈ s then (1 : ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity), ← sum_filter]
  simpa [Large] using hs

/-- Two dense sets of strings can meet a target correlation string with few mistakes. -/
theorem near {A B : Finset (ι → Bool)} {h D c : ℝ} (ha : Large A h) (hb : Large B h)
    (hc : 0 ≤ c) (bound : 2 * h + Fintype.card ι * (c ^ 2 / 2) < c * D) (z : ι → Bool) :
    ∃ x ∈ A, ∃ y ∈ B, (∑ j, miss (z j) (x j) (y j)) ≤ D := by
  by_contra! bad
  have hineq : exp (-h + -h) ≤ exp (-(c * D) + Fintype.card ι * (c ^ 2 / 2)) := by
    rw [Real.exp_add, ← card_univ]
    apply (mul_le_mul (indicator ha) (indicator hb) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans (indicator ha))).trans
    apply tensor z (by intro; split <;> norm_num) (by intro; split <;> norm_num)
    intro x y
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · rw [ite_eq_left hx, ite_eq_left hy, mul_one, add_comm, ← sub_eq_add_neg]
        exact Real.one_le_exp (sub_nonneg.mpr
          (mul_le_mul_of_nonneg_left (bad x hx y hy).le hc))
      · rw [ite_eq_right hy, mul_zero]
        exact (Real.exp_pos _).le
    · rw [ite_eq_right hx, zero_mul]
      exact (Real.exp_pos _).le
  rw [Real.exp_le_exp] at hineq
  linarith only [hineq, bound]

end Cube

/-! ## Correlating two sheets -/

open ResponseSwitch (sign corr)

private theorem payoff (b x y : Bool) :
    |sign x * sign y - sign b| ≤ 2 * Cube.miss b x y := by
  cases b <;> cases x <;> cases y <;> norm_num [sign, Cube.miss]

namespace Bank

variable {B : Bank} {i : ℕ}

private theorem corr_close {z : B.Row i → Bool} {x y : B.Bits i}
    (h : (∑ j, Cube.miss (z j.1) (x j) (y j)) ≤ B.reps i / (10 : ℝ)) (r : B.Row i) :
    |corr x y r - sign (z r)| ≤ 1 / 5 := by
  have hpos : (0 : ℝ) < B.reps i := Nat.cast_pos.mpr (NeZero.pos _)
  have hr : (∑ j, Cube.miss (z r) (x (r, j)) (y (r, j))) ≤ B.reps i / (10 : ℝ) := by
    rw [Fintype.sum_prod_type] at h
    apply le_trans _ h
    refine single_le_sum (f := fun a => ∑ j, Cube.miss (z a) (x (a, j)) (y (a, j)))
      ?_ (mem_univ r)
    intro _ _
    apply sum_nonneg
    intro _ _
    unfold Cube.miss; split <;> norm_num
  have e : (B.reps i : ℝ) * sign (z r) = ∑ _j : Fin (B.reps i), sign (z r) := by simp
  rw [corr, div_sub' hpos.ne', e, ← sum_sub_distrib, abs_div,
    abs_of_pos hpos, div_le_iff₀ hpos]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun j _ => payoff (z r) (x (r, j)) (y (r, j)))).trans
  rw [← mul_sum]
  linarith only [hr]

private theorem corr_bound {m R h : ℝ} (hm : 0 < m) (hR : 400 * m * h < R) :
    2 * h + (m * R) * ((1 / (10 * m)) ^ 2 / 2) < 1 / (10 * m) * (R / 10) := by
  field_simp
  linarith only [hR]

theorem correlate {s t : Finset (B.Bits i)} {h : ℝ}
    (hs : Large s h) (ht : Large t h)
    (bound : (400 : ℝ) * Fintype.card (B.Row i) * h < B.reps i)
    (z : B.Row i → Bool) :
    ∃ x ∈ s, ∃ y ∈ t, ∀ r, |corr x y r - sign (z r)| ≤ 1 / 5 := by
  have hm : (0 : ℝ) < Fintype.card (B.Row i) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨x, hx, y, hy, hxy⟩ := Cube.near (D := B.reps i / (10 : ℝ))
    (c := 1 / (10 * Fintype.card (B.Row i))) hs ht (by positivity) (by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact corr_bound hm bound) (fun j => z j.1)
  exact ⟨x, hx, y, hy, corr_close hxy⟩

end Bank

/-! ## Greedy programming -/

private theorem greedy_step {d x : ℝ} (hx : |x| ≤ 21 / 10)
    (hd : |d - sign (decide (0 ≤ x))| ≤ 1 / 4) : |(x - d) / (7 / 10)| ≤ 21 / 10 := by
  rw [abs_le] at hx hd ⊢
  unfold sign at hd
  grind

/-- Simultaneous approximation by noisy digits, with slack in the radius. -/
theorem greedy {Row Choice : Type*} {n : ℕ}
    (good : Fin n → Choice → Prop) (digit : Fin n → Choice → Row → ℝ)
    (h : ∀ k (z : Row → Bool), ∃ c, good k c ∧ ∀ r, |digit k c r - sign (z r)| ≤ 1 / 4)
    {x : Row → ℝ} (hx : ∀ r, |x r| ≤ 21 / 10) :
    ∃ choice : Fin n → Choice, (∀ k, good k (choice k)) ∧
      ∀ r, |(∑ k : Fin n, (7 / 10) ^ (k : ℕ) * digit k (choice k) r) - x r| ≤
        (7 / 10) ^ n * (21 / 10) := by
  induction n generalizing x with
  | zero =>
    refine ⟨Fin.elim0, fun k => k.elim0, fun r => ?_⟩
    simpa using hx r
  | succ n ih =>
    obtain ⟨a, ha, ha'⟩ := h 0 (fun r => decide (0 ≤ x r))
    let y := fun r => (x r - digit 0 a r) / (7 / 10)
    obtain ⟨tail, ht, ht'⟩ := ih (fun k => good k.succ) (fun k => digit k.succ)
      (fun k => h k.succ) (x := y) (fun r => greedy_step (hx r) (ha' r))
    refine ⟨Fin.cons a tail, Fin.cases ha ht, fun r => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Fin.cons_succ, Fin.val_succ,
      pow_succ', mul_assoc, ← mul_sum]
    have e (s : ℝ) : digit 0 a r + 7 / 10 * s - x r = 7 / 10 * (s - y r) := by
      dsimp only [y]
      ring
    rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 7 / 10 by norm_num)]
    exact mul_le_mul_of_nonneg_left (ht' r) (by norm_num)

theorem Bank.Dials.approx {B : Bank} (D : B.Dials) {i : ℕ}
    (close : ∀ k s t r, |D.digit i k s t r - corr s t r| ≤ 1 / 20)
    {h : ℝ} (bound : (400 : ℝ) * Fintype.card (B.Row i) * h < B.reps i)
    (p : B.Sheet i → Finset (B.Bits i)) (hp : ∀ s, Large (p s) h)
    {x : B.Row i → ℝ} (hx : ∀ r, |x r| ≤ 21 / 10) :
    ∃ σ : B.Setting i, (∀ s, σ s ∈ p s) ∧ ∀ r,
      |D.raw i σ r - x r| ≤ (7 / 10) ^ B.depth i * (21 / 10) := by
  obtain ⟨f, hf, hf'⟩ := greedy (fun k (c : Bool → B.Bits i) => ∀ b, c b ∈ p (k, b))
    (fun k c => D.digit i k (c false) (c true)) (by
      intro k z
      obtain ⟨s, hs, t, ht, hcorr⟩ := correlate (hp (k, false)) (hp (k, true)) bound z
      refine ⟨fun b => bif b then t else s, Bool.forall_bool.mpr ⟨hs, ht⟩, fun r => ?_⟩
      exact (abs_sub_le _ _ _).trans ((add_le_add (close k s t r) (hcorr r)).trans (by norm_num)))
    hx
  exact ⟨fun s => f s.1 s.2, fun s => hf _ _, hf'⟩

/-! ## Asymptotic bookkeeping -/

open Analysis.AsymptoticField

namespace Bank

variable [Scale]

/-- Label by accuracy threshold. -/
private def tag (i : ℕ) (x : ℝ) : Fin (Scale.grain i + 1) :=
  ⟨Nat.findGreatest (fun k => ‖x‖ ≤ scalePower (-(k : ℝ)) i) _,
    Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩

private theorem rapid_of_tag {x y : RepresentativeSequence ℝ} (hy : Rapid y)
    (he : Ev i, tag i (x i) = tag i (y i)) : Rapid x := by
  refine rapid_iff_le_scalePower.mpr fun a => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (-a))
  have hk0 : 0 < k := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hk)
  have hk1 : -(k : ℝ) ≤ a := neg_le.mp (((le_max_right _ _).trans_lt hk).le)
  have hn := Scale.grain_huge k
  have h := rapid_iff_le_scalePower.mp hy (-(k : ℝ))
  internal i
  have hj : k ≤ (tag i (y i)).val := Nat.le_findGreatest hn h
  -- Positive matching tag witnesses this threshold.
  have ht : ‖x i‖ ≤ scalePower (-((tag i (y i)).val : ℝ)) i :=
    Nat.findGreatest_of_ne_zero (congrArg Fin.val he) (hk0.trans_le hj).ne'
  exact ht.trans (scalePower_mono ((neg_le_neg (Nat.cast_le.mpr hj)).trans hk1) i)

variable {B : Bank} {d b : ℝ}

private abbrev Tests (B : Bank) (i : ℕ) := B.Sheet i × B.Bits i → ℝ

private theorem label_budget {pool : (i : ℕ) → Finset (Tests B i)}
    (hp : FewBits d pool) (hd : 0 ≤ d) {a c : ℝ} (hc : a + d < c) :
    Ev i, ((1 + (#(pool i) : ℝ)) * Fintype.card (Fin (Scale.grain i + 1))) ^
      ⌊scalePower a i⌋₊ < exp (scalePower c i) := by
  have hL : (fun i => (⌊scalePower a i⌋₊ : ℝ)) ≼ scalePower a :=
    Growth.of_le_scalePower (holds_of_all fun i =>
      (Real.norm_natCast _).trans_le (Nat.floor_le (scalePower_pos _ _).le))
  have hn : PolyGrowth (fun i => (Scale.grain i : ℝ)) :=
    (polyGrowth_scalePower 1e100).congr (holds_of_all fun i => (Scale.cast_grain i).symm)
  have hlog : (fun i => Real.log (Scale.grain i + 1)) ≼ scalePower d :=
    (PolyGrowth.log (hn.add (PolyGrowth.const 1))
      (holds_of_all fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _))).mono_scalePower hd
  have h := (hL.mul_scalePower (Growth.add hp hlog)).lt_scalePower hc
  internal i
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← Real.log_lt_iff_lt_exp (by positivity),
    Real.log_pow, Real.log_mul (by positivity) (by positivity)]
  exact lt_of_le_of_lt (le_abs_self _) h

/-- Finite robustness condition for one scale. -/
private def Ready (i : ℕ) (pool : Finset (Tests B i)) (a c : ℝ) (seed : B.Setting i) : Prop :=
  ∀ (s : B.Sheet i) (q : Finset (Tests B i)), q ⊆ pool → (#q : ℝ) ≤ scalePower a i →
    ∃ p : Finset (B.Bits i), Large p (scalePower c i) ∧
      ∀ x ∈ p, ∀ t ∈ q, tag i (t (s, x)) = tag i (t (s, seed s))

private theorem exists_ready {pool : (i : ℕ) → Finset (Tests B i)}
    (hp : FewBits d pool) (hd : 0 ≤ d) {a c : ℝ} (hc : a + d < c) :
    Ev i, ∃ seed, Ready i (pool i) a c seed := by
  have bound := label_budget hp hd hc
  internal i
  choose seed h using fun s : B.Sheet i =>
    seed_of_pool (pool i) (fun t x => tag i (t (s, x))) bound
  exact ⟨seed, fun s q hq hcard => h s q hq (Nat.le_floor hcard)⟩

private theorem Fits.bound {x : B.Target} (hx : B.Fits x) :
    Ev i, ∀ r, |reprSeq x i r| ≤ 21 / 10 := by
  refine holds_all_dep.mpr fun r => ?_
  exact (((represents_reprSeq x).cget (Ultra.represents_mk r)).abs.lt (represents_fixed _)
    ((hx _).trans_lt (by norm_num [fixed_div, fixed_ofNat]))).mono fun _ h => h.le

private theorem pass_iff {σ : B.Settings} {v : ∀ i, B.Setting i} (hv : Represents v σ)
    {t : B.Test} {u : ∀ i, Tests B i} (hu : Represents u t) :
    B.Pass σ t ↔ ∀ s : ∀ i, B.Sheet i, Rapid (fun i => u i (s i, v i (s i))) := by
  unfold Pass
  refine forall_congr' fun s => (hu.cget ?_).zero_iff
  rw [Ultra.represents_iff, Ultra.mk_eq_mk]
  have h := Ultra.ev_eq hv (represents_reprSeq σ)
  internal i
  rw [h]

/-- Use the low-entropy quantizer to require the pool witnessing a short list
to be a subpool of the fixed one. -/
private theorem subpool {T : Set B.Test} (hT : LowBits b T .count) {a : ℝ} (ha : b < a)
    {pool : (i : ℕ) → Finset (Tests B i)}
    (f : (i : ℕ) → Tests B i → Tests B i)
    (hf : ∀ ⦃u t⦄, t ∈ T → Represents u t →
      (Ev i, f i (u i) ∈ pool i) ∧ Represents (fun i => f i (u i)) t) :
    ∃ q : (i : ℕ) → Finset (Tests B i),
      (Ev i, q i ⊆ pool i ∧ (#(q i) : ℝ) ≤ scalePower a i) ∧
      ∀ t ∈ T, ∃ u, (Ev i, u i ∈ q i) ∧ Represents u t := by
  classical
  obtain ⟨p, hp, h⟩ := hT
  refine ⟨fun i => pool i ∩ (p i).image (f i), ?_, fun t ht => ?_⟩
  · have hlt := Growth.lt_scalePower (show (fun i => (#(p i) : ℝ)) ≼ scalePower b from hp) ha
    internal i
    rw [Real.norm_natCast] at hlt
    exact ⟨inter_subset_left, (Nat.cast_le.mpr
      ((card_le_card inter_subset_right).trans card_image_le)).trans hlt.le⟩
  · obtain ⟨u, hu, hut⟩ := h t ht
    obtain ⟨hm, hr⟩ := hf ht hut
    refine ⟨_, ?_, hr⟩
    internal i
    exact mem_inter.mpr ⟨hm, mem_image_of_mem _ hu⟩

private theorem reserve {S : Set B.Test} (hf : B.Feasible d b) (hS : LowBits d S) :
    ∃ seed, B.Reserve b S seed := by
  -- Budget the requested list at exponent `a` and that count times bit cost per item at `c`.
  obtain ⟨c, hc, hspace⟩ := hf.space
  obtain ⟨a, ha, had⟩ := exists_between (lt_sub_iff_add_lt'.mpr hc)
  obtain ⟨pool, hp, f, hqz⟩ := hS.quantizer
  obtain ⟨seed, hseed⟩ := holds_exists_dep.mp
    (exists_ready hp hf.d_nonneg (lt_sub_iff_add_lt.mp had))
  -- Crucially, the seed needs only the pool and the two budgets.
  refine ⟨Ultra.mk seed, ?_⟩
  intro D x hx T hT hsub pass
  obtain ⟨q, hq, cover⟩ := subpool hT ha (pool := pool) f (fun _ _ ht => hqz (hsub ht))
  -- Each sheet has a large set of alternate strings preserving the tags
  -- for the requested tests' subpool, so we can program the dials.
  have h : Ev i, ∃ σ : B.Setting i,
      (∀ r, |D.raw i σ r - reprSeq x i r| ≤ (7 / 10) ^ B.depth i * (21 / 10)) ∧
      (∀ s, ∀ t ∈ q i, tag i (t (s, σ s)) = tag i (t (s, seed i s))) := by
    have hb := hx.bound
    have hd := D.close
    internal i
    choose p hp' hkeep using fun s => hseed s _ hq.1 hq.2
    obtain ⟨σ, hmem, herr⟩ := D.approx hd hspace p hp' hb
    exact ⟨σ, herr, fun s => hkeep s _ (hmem s)⟩
  obtain ⟨σ, hσ⟩ := holds_exists_dep.mp h
  refine ⟨Ultra.mk σ, ?_, fun t ht => ?_⟩
  · -- Programming error is rapid.
    apply (represents_reprSeq x).congr_rapid
    refine (hf.decay.mul (PolyGrowth.const (21 / 10 : ℝ))).mono ?_
    have he := Ultra.ev_eq (represents_reprSeq _) (Ultra.represents_mk σ)
    internal i [he, hσ]
    rw [Pi.sub_apply, he]
    exact (pi_norm_le_iff_of_nonempty _).mpr fun r => (hσ.1 r).trans (le_abs_self _)
  · -- Same tag preserves rapidity.
    obtain ⟨u, hu, hut⟩ := cover t ht
    refine (pass_iff (Ultra.represents_mk σ) hut).mpr fun s =>
      rapid_of_tag ((pass_iff (Ultra.represents_mk seed) hut).mp (pass t ht) s) ?_
    internal i [hu, hσ]
    exact hσ.2 _ _ hu

end Bank

theorem theory : Theory where
  exists_reserve := Bank.reserve

end StableCascade.ResponseInvariance

end

end OAI.MathematicalPhysics.NavierStokes

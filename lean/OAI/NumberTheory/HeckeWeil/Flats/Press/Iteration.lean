module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Step

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Tune

variable {rates : Market → ℕ}

/-- Number of full cycles. -/
@[oom_hint] def cycles (c : Scale) := ⌜501⌝ * c.S

/-- Number of layers. -/
@[oom_hint] def steps (s : Strategy rates) (c : Scale) := cycles c * (s.last + 1)

/-- Remaining cycles j. -/
@[oom_hint] def base (c : Scale) (j : ℕ) := target c * 2 ^ j

/-- Allowed potential drift per nonfinal step. -/
@[oom_hint] def drift (c : Scale) (x : ℕ) := x / c.r ^ 3

/-- Potential limit at phase `i` for cycle starting at `x`. -/
@[oom_hint] def bar (c : Scale) (x i : ℕ) := x + i * drift c x

variable {c : Scale} {τ : ℕ}

/-- Reached phase `i` with potential limit `x` after `l` steps, tracking progress and lane
bits. -/
def At (s : Strategy rates) (τ : ℕ) (g : c.Prepared)
    (l : ℕ) (i : Fin (s.last + 1)) (x : ℕ) : Prop :=
  ∃ (f : Format c) (k : Stock f), f.D = s.D i ∧
    f.progress = (τ ^ ⌜100⌝) ^ l ∧ f.n + l * s.k = hi c ∧
    Run (Seed.origin g) (k.stage (s.weight i) x) (1 + 3 * l)

variable {s : Strategy rates} (h : Tuned s c τ)
include h

lemma Tuned.τ_le : τ ≤ c.M := by oom [h.huge]

lemma Tuned.bounds :
    ⌜1000000⌝ ≤ τ ∧ 2 ^ s.k ≤ τ ∧ s.last + 1 ≤ τ ∧
    (∀ i, size (s.sound i) ≤ τ) ∧
    Nat.card (s.D 0).ty ≤ c.M ∧ (s.weight 0).a ≤ c.M ∧ (s.weight 0).b ≤ c.M := by
  have b := h.bounded
  simp only [complexity, max_le_iff] at b
  obtain ⟨v, ⟨d, l⟩, ⟨a, w⟩, p, k⟩ := b
  exact ⟨p, k, l, fun i => (le_peak _ i).trans v, d.trans h.τ_le,
    Nat.ceil_le.mp (a.trans h.τ_le), Nat.ceil_le.mp (w.trans h.τ_le)⟩

lemma Tuned.last : s.last + 1 ≤ c.M := h.bounds.2.2.1.trans h.τ_le

/-- Growth factors stay in budget. -/
lemma Tuned.room (l : ℕ) (le : l ≤ steps s c) : (τ ^ ⌜100⌝) ^ l ≤ c.p := by
  obtain ⟨big, _, count, _⟩ := h.bounds
  have lt : τ * (⌜100⌝ * l) ≤ c.dp := by oom [h.huge]
  calc
    _ ≤ ((2 ^ τ) ^ ⌜100⌝) ^ l := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ ≤ _ := by rw [← pow_mul, ← pow_mul]; oom

variable (g : c.Prepared)

lemma first : At s τ g 0 0 (base c (cycles c)) := by
  obtain ⟨_, _, _, _, dirs, ha, hb⟩ := h.bounds
  obtain ⟨e⟩ : Nonempty (Scale.Dir ↪ s.D 0) :=
    Function.Embedding.nonempty_of_card_le (by simpa using s.size)
  obtain ⟨k, run⟩ := Seed.start g (s.D 0) dirs (s.weight 0) ha hb
    (base c (cycles c)) (by oom) e
  exact ⟨_, k, rfl, by rw [pow_zero], by rw [zero_mul, add_zero], run.run (by decide)⟩

/-- Thus can always take next step within schedule. -/
lemma advance (l i j) (lt : l < steps s c) (hj : j ≤ cycles c)
    (y : ℕ) (here : At s τ g l i (bar c (base c j) i.val))
    (le : ratio i * bar c (base c j) i.val + slack c (bar c (base c j) i.val) ≤ (y : ℝ)) :
    At s τ g (l + 1) (nextPhase i) y := by
  obtain ⟨f, k, d, p, n, r⟩ := here
  obtain ⟨big, pack, count, m, _⟩ := h.bounds
  have room : τ ^ ⌜100⌝ * f.progress ≤ c.p := by
    rw [p, ← pow_succ']
    exact h.room _ lt
  have hi : s.k ≤ f.n := by
    have bk : s.k ≤ τ := Nat.lt_two_pow_self.le.trans pack
    have : s.k + l * s.k ≤ hi c := by oom [h.huge]
    omega
  have time : 1 + 3 * l + 3 ≤ c.p := by oom [h.τ_le]
  obtain ⟨f', k', d', p', n', adv⟩ := step (s.sound i) d (by unfold ratio; split <;> norm_num)
    τ big h.τ_le (m i) pack (h.fits i) room hi k (1 + 3 * l) time
    (bar c (base c j) i.val) y (by oom) (by oom [h.τ_le]) le
  exact ⟨_, k', d', by rw [p', p, ← pow_succ'], by rw [add_mul]; omega,
    by rw [mul_add, mul_one, ← add_assoc]; exact r.trans adv (by decide) time⟩

lemma cycle (l j) (bounds : l + (s.last + 1) ≤ steps s c) (hj : j + 1 ≤ cycles c)
    (start : At s τ g l 0 (base c (j + 1))) :
    At s τ g (l + (s.last + 1)) 0 (base c j) := by
  let x := base c (j + 1)
  have phase (i : ℕ) (hi : i < s.last + 1) : At s τ g (l + i) ⟨i, hi⟩ (bar c x i) := by
    induction i with
    | zero => rw [bar, zero_mul, add_zero]; exact start
    | succ i ih =>
      let a : Fin (s.last + 1) := ⟨i, by omega⟩
      have ne : a.val ≠ s.last := by dsimp [a]; omega
      have eq : nextPhase a = ⟨i + 1, hi⟩ := by simp [nextPhase, ne]; rfl
      rw [← eq, ← add_assoc]
      apply advance h g (l + i) a _ (by omega) hj _ (ih (by omega))
      rw [ratio, ite_eq_right ne, one_mul]
      norm_cast
      have le : slack c (bar c (base c (j + 1)) i) ≤ drift c (base c (j + 1)) := by
        oom [h.last]
      apply (Nat.add_le_add le_rfl le).trans
      rw [bar, bar, add_mul, one_mul, ← add_assoc]
  let z : Fin (s.last + 1) := ⟨s.last, Nat.lt_succ_self _⟩
  have eq : nextPhase z = 0 := by simp [nextPhase, z]
  rw [← eq, ← add_assoc]
  apply advance h g _ z _ (by omega) hj _ (phase _ _)
  rw [ratio, ite_eq_left (show z.val = s.last from rfl)]
  have a : bar c x z.val + 4 * slack c (bar c x z.val) ≤ 4 * base c j := by
    have drop : x ≤ 2 * base c j := by oom
    have extra : z.val * drift c x + 4 * slack c (bar c x z.val) ≤ base c j := by oom [h.last]
    unfold bar at *
    omega
  have b : (bar c x z.val : ℝ) + 4 * slack c (bar c x z.val) ≤ 4 * (base c j : ℝ) := by
    exact_mod_cast a
  dsimp only [x] at b
  linarith only [b]

lemma finish : At s τ g (steps s c) 0 (target c) := by
  have loop (j) (hj : j ≤ cycles c) :
      At s τ g (j * (s.last + 1)) 0 (base c (cycles c - j)) := by
    induction j with
    | zero => rw [zero_mul, Nat.sub_zero]; exact first h g
    | succ j ih =>
      rw [add_mul, one_mul]
      apply cycle h g
      · simpa only [add_mul, one_mul, steps] using Nat.mul_le_mul_right (s.last + 1) hj
      · omega
      · rw [show cycles c - (j + 1) + 1 = cycles c - j by omega]
        exact ih (by omega)
  simpa only [steps, Nat.sub_self, base, pow_zero, mul_one] using loop _ le_rfl

omit h in
/-- Expansions achieving target potential. -/
theorem compressed [Technique] [Stamp.API] (k : ℕ) (fail : ¬ Euc.Flat (k + 1)) :
    Scale.Large k Compressed := by
  refine (armed k fail).mono ?_
  rintro c _ ⟨_, s, _, h⟩ g
  obtain ⟨f, p, _, _, _, r⟩ := finish h g
  exact ⟨_, p, _, 1 + 3 * steps s c, by oom [h.last], r⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Tune

module

public import OAI.NumberTheory.HeckeWeil.Flats.Goal
public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Dispatch

/-!
# Diagonal closure

Assuming feedback and acceleration. One universal test graph suffices;
after feedback plant a description of the resulting plan, subtract
the universal fast part, and the cheap part makes a near-return on the rails.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable {c : Scale}

lemma echo_plant (u : c.Unlane) (a : Software c) (r : Tip c.k → Rail c) :
    echoAll u (plant u a r) = returnRail r := by
  simp only [echoAll, echo, rails_plant, returnRail]
  congr 1
  exact propext ⟨fun h i => funext fun l => h l i, fun h l i => congrFun (h i) l⟩

lemma rail_radius (v : Point c.k) (hv : v ∈ (railView c.k (Rail c)).supp) :
    dist v 0 ≤ 1 := by
  rcases hv with ⟨r, s, h⟩
  change ¬ (∀ t, v = pole t → r t = s t) at h
  push Not at h
  obtain ⟨⟨b, i⟩, rfl, _⟩ := h
  cases b <;> simp [pole]

lemma reads (u : c.Unlane) (a : Software c) (m : c.Cmd) (z : c.Scratch) :
    (c.socketView c.partition).comap (fun r => m.socket (plant u a r) z) ≤
      railView c.k (Rail c) := by
  intro v r s h t i eq
  change fetch (plant u a r) z i.1 (m.addr t i) = fetch (plant u a s) z i.1 (m.addr t i)
  induction (m.addr t i) using Fin.addCases with
  | left j =>
    simp only [fetch, Fin.addCases_left]
    exact plant_local _ _ _ (h _ eq)
  | right => simp [fetch]

variable (p : c.Plan)

/-- Whole tick evaluator. -/
abbrev Sensor (c : Scale) := (c.Tick → c.Input) → ℚ

/-- Samples in the short shell. -/
abbrev Test := Bits p.bits × c.Scratch

/-- Weighted evaluation on a sample. -/
def piece (d : Sensor c) (x : c.Exterior) (i : Test p) : ℚ :=
  (p.cmd i.1).elim 0 (fun m => 2 ^ m.exponent.val * d (input m x i.2))

/-- Short shell value. -/
def observe (d : Sensor c) (x : c.Exterior) : ℚ :=
  ∑ i, piece p d x i

lemma observe_eq (d : Sensor c) (x : c.Exterior) :
    observe p d x = ∑ b, (p.cmd b).elim 0 (weight d x) := by
  unfold observe Test
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  cases h : p.cmd b <;> simp [piece, h, weight, Finset.mul_sum]

@[local oom_hint] lemma samples :
    Nat.clog 2 (Nat.card (Test p)) ≤ c.E / c.r ^ ⌜1000⌝ := by
  unfold Test Scratch
  rw [Nat.card_prod, card_bits, Nat.card_fun, card_bits, ← pow_mul, ← pow_add]
  oom

variable {d : Sensor c}

lemma observe_price
    (cheap : ∀ s : c.Tick → c.Setting,
      Paid (c.socketView c.partition) (fun x => d (fun t => (s t, x t)))
        ((c.fullPrice : ℝ) - c.speedSave))
    (u : c.Unlane) (a : Software c) :
    Paid (railView c.k (Rail c)) (fun r => observe p d (plant u a r))
      ((c.fullPrice : ℝ) - c.tripSave) := by
  have h (i : Test p) : Paid (railView c.k (Rail c))
      (fun r => piece p d (plant u a r) i) ((c.fullPrice : ℝ) - c.speedSave) := by
    unfold piece
    cases p.cmd i.1 with
    | none => exact Paid.zero
    | some m => exact ((cheap m.setting).pull _ (reads u a m i.2)).mul_left _
  apply Paid.mono (Paid.mix _ h 0 1 zero_le_one rail_radius)
  rw [mul_one]
  have le : c.tripSave + 8 * c.k * Nat.clog 2 (Nat.card (Test p)) ≤ c.speedSave := by oom
  have le' := (Nat.cast_le (α := ℝ)).mpr le
  push_cast at le'
  linarith

lemma observe_bound
    (bound : ∀ v, |d v| ≤ 2 ^ (c.E * c.s ^ ⌜400⌝)) (x : c.Exterior) :
    |observe p d x| ≤ 2 ^ (c.E * c.s ^ ⌜500⌝) := by
  unfold observe
  apply abs_sum_bits (m := c.shellExp + c.E * c.s ^ ⌜400⌝) _ (by oom)
  intro i
  unfold piece
  cases p.cmd i.1 with
  | none => simp
  | some m =>
    rw [Option.elim_some, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ m.exponent.val), pow_add]
    refine mul_le_mul ?_ (bound _) (by positivity) (by positivity)
    rw [← zpow_natCast]
    apply zpow_right_mono₀ (by norm_num)
    have := m.exponent.bound
    omega

lemma observe_two {w : c.Worker} {f : c.Fast}
    (near : ∀ v, Near (c.r ^ 5 * c.E) (∏ t, w (v t)) (f.eval v + d v)) (x : c.Exterior) :
    Near (10 * c.r * c.E) (p.eval w x) (observe p f.eval x + observe p d x) := by
  let product (v : c.Tick → c.Input) := ∏ t, w (v t)
  have ev : p.eval w x = observe p product x := (observe_eq p product x).symm
  rw [ev]
  unfold observe
  rw [← Finset.sum_add_distrib]
  apply Near.sum (m := c.r ^ 2 * c.E) _ (by oom)
  intro i
  unfold piece
  cases p.cmd i.1 with
  | none => simp only [Option.elim_none, add_zero]; exact Near.refl _
  | some m =>
    simp only [Option.elim_some]
    rw [← mul_add]
    exact (near _).shift _ (by oom)

/-- Diagonal implication at fixed Scale. -/
theorem diagonal (c : Scale) (fb : c.Feedback) (speed : c.Speed) : c.Trip := by
  obtain ⟨w, tag, u, response⟩ := fb
  obtain ⟨f, d, near, bound, cheap⟩ := speed c.partition w tag
  -- The test has two summands: rail echoes plus a programmable
  -- contraction using f on the whole payload.
  obtain ⟨g, hg⟩ := test_graph u f
  -- Feedback runs the test (to small and divisible errors) by a Plan
  -- with the original worker.
  obtain ⟨p, hp⟩ := response g
  -- Self-description for cancellation.
  obtain ⟨a, ha⟩ := load_plan p
  refine ⟨length c, (length_bound c).1, (length_bound c).2, Rail c, inferInstance, rail_card c,
    fun r => observe p d (plant u a r), fun r => ?_,
    fun _ => observe_bound p bound _, observe_price p cheap u a⟩
  specialize hp (plant u a r)
  rw [hg, echo_plant, software_plant, ha, ← observe_eq] at hp
  rw [add_comm (returnRail r)] at hp
  let v := observe p f.eval (plant u a r)
  have h : Near (c.r * c.E) (v + returnRail r) (v + observe p d (plant u a r)) :=
    hp.trans (observe_two p near _) (by oom)
  simpa using h.add_left (-v)

instance diagonalAPI : DiagonalAPI where
  diagonal _ _ := Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ c _ _ _ _ _ => diagonal c

end OAI.NumberTheory.HeckeWeil.Flats.Diag

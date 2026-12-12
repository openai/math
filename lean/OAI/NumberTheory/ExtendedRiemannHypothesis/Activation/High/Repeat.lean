module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Batch

/-!
# Scheduling a stage by adding batches one at a time

Near zero (i.e. as the log center tends to minus infinity), we will be able to add
a single batch cheaply, conditional on the batches installed thus far. Here we just
record the combinatorics of repeating such a step:
* hit specified log centers modulo any period one at a time;
* retain separation, so this stage itself can serve as a source of gain;
* by hitting the classes of a regular grid we cover the dilation classes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter

variable {r : Radius}

/-- A family of centers with controlled mutual separation and upper bound.
We always have room for one more on the left, in the logarithmic coordinate. -/
structure Pool (r : Radius) (cap : ℝ) (stage : Stage) (hist : Hist) (centers : Finset ℝ) :
    Prop where
  apart : (centers : Set ℝ).Pairwise (fun z y => 2 * r.inner ≤ |z - y|)
  bound : ∀ z ∈ centers, z + r.inner ≤ cap
  used : ∀ z ∈ centers, Batch.mk stage z ∈ hist.flatten

variable {cap : ℝ} {stage : Stage} {hist : Hist} {centers : Finset ℝ}

private lemma Pool.enlarge (hp : Pool r cap stage hist centers) :
    ∀ᶠ z : ℝ in atBot, z ∉ centers ∧
      Pool r cap stage ([⟨stage, z⟩] :: hist) (insert z centers) := by
  have ev : ∀ᶠ z : ℝ in atBot, ∀ y ∈ centers, z ≤ y - 2 * r.inner :=
    (eventually_all_finset centers).mpr fun _ _ => eventually_le_atBot _
  filter_upwards [eventually_le_atBot (cap - r.inner), ev] with z hzcap hz
  constructor
  · intro h
    linarith [hz z h, r.inner_pos]
  constructor
  · rw [Finset.coe_insert]
    intro x hx y hy hne
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · contradiction
      · exact le_abs.mpr (Or.inr (by linarith [hz y hy]))
    · rcases hy with rfl | hy
      · exact le_abs.mpr (Or.inl (by linarith [hz x hx]))
      · exact hp.apart hx hy hne
  · simpa only [Finset.forall_mem_insert] using And.intro (show z + r.inner ≤ cap by linarith)
      hp.bound
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp only [List.flatten_cons, List.mem_append]
      exact Or.inr (hp.used x hx)

private lemma hit (target : ℝ) {period : ℝ} (hperiod : 0 < period)
    {P : ℝ → Prop} (hp : ∀ᶠ z in atBot, P z) : ∃ a : ℕ, P (target - a * period) := by
  obtain ⟨B, hB⟩ := eventually_atBot.1 hp
  obtain ⟨a, ha⟩ := exists_nat_gt ((target - B) / period)
  exact ⟨a, hB _ (by linarith [(div_lt_iff₀ hperiod).mp ha])⟩

/-- Rate function (cost on histories) admits this stage expansion, with a certain
upper bound on the per-batch incremental cost, at any sufficiently small scale
depending on the history. -/
def Grow (cost : Hist → ℝ) (base : Hist) (stage : Stage) (step : ℝ) : Prop :=
  ∀ hist : Hist, base.flatten ⊆ hist.flatten →
    ∀ᶠ z : ℝ in atBot, cost ([⟨stage, z⟩] :: hist) ≤ cost hist + step

variable {cost : Hist → ℝ} {base : Hist} {step : ℝ}

private lemma assemble (grow : Grow cost base stage step) (r : Radius) (cap : ℝ)
    {period : ℝ} (hperiod : 0 < period) (target : ℕ → ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧
      cost hist ≤ cost base + n * step ∧
      base.flatten ⊆ hist.flatten ∧
      ∀ i < n, ∃ a : ℕ, target i - a * period ∈ centers := by
  induction n with
  | zero =>
    refine ⟨base, ∅, ⟨?_, ?_, ?_⟩, ?_, ?_, List.Subset.refl _, ?_⟩ <;> simp
  | succ n ih =>
    obtain ⟨hist, centers, hp, hn, hc, hbase, ht⟩ := ih
    obtain ⟨a, hcost, hnew, hp'⟩ := hit (target n) hperiod
      ((grow hist hbase).and hp.enlarge)
    refine ⟨_, _, hp', by rw [Finset.card_insert_of_notMem hnew, hn], hcost.trans ?_, ?_, ?_⟩
    · rw [Nat.cast_succ]
      linarith
    · rw [List.flatten_cons]
      exact fun _ h => List.mem_append_right _ (hbase h)
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
      · exact ⟨a, Finset.mem_insert_self ..⟩
      · obtain ⟨j, hj⟩ := ht i h
        exact ⟨j, Finset.mem_insert_of_mem hj⟩

/-- Assemble separated centers, to act as a pool for the next stage. -/
lemma Grow.pool (grow : Grow cost base stage step) (r : Radius) (cap : ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧ cost hist ≤ cost base + n * step := by
  obtain ⟨_, _, hp, hn, hc, _⟩ := assemble grow r cap one_pos (fun _ => 0) n
  exact ⟨_, _, hp, hn, hc⟩

/-- Assemble a schedule covering every class modulo a given period. -/
lemma Grow.covers (grow : Grow cost base stage step) (r : Radius)
    {ell : ℝ} (hell : 1 < ell) {n : ℕ} (hn : 0 < n) (hmesh : log ell / n ≤ r.inner) :
    ∃ hist, Covers r hist ell ∧ cost hist ≤ cost base + n * step := by
  let mesh := log ell / n
  have hell' : 0 < log ell := log_pos hell
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < mesh := div_pos hell' hn'
  obtain ⟨hist, _, hp, _, hc, _, ht⟩ :=
    assemble grow r 0 hell' (fun i => i * mesh) n
  refine ⟨hist, ?_, hc⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : 0 < s := one_pos.trans_le hs
  let k : ℕ := ⌊log s / mesh⌋₊
  have hk₁ : (k : ℝ) * mesh ≤ log s :=
    (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (log_nonneg hs) hm.le))
  have hk₂ : log s < (k + 1 : ℝ) * mesh :=
    (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  -- Reduce the grid index modulo n.
  let i := k % n
  let j := k / n
  have hdiv : (i : ℝ) + n * (j : ℝ) = k := by exact_mod_cast Nat.mod_add_div k n
  obtain ⟨a, ha⟩ := ht i (Nat.mod_lt k hn)
  have hpow : 0 < ell ^ (j + a) := pow_pos (one_pos.trans hell) _
  refine ⟨j + a, _, hp.used _ ha, Batch.mem_core.mpr ⟨div_pos hs' hpow, ?_⟩⟩
  simp only [log_div hs'.ne' hpow.ne', log_pow, Nat.cast_add]
  have hsub :
      log s - (j + a : ℝ) * log ell - (i * mesh - a * log ell) = log s - k * mesh := by
    rw [← hdiv, show log ell = mesh * n from (div_mul_cancel₀ _ hn'.ne').symm]
    ring
  rw [hsub, abs_of_nonneg (sub_nonneg.mpr hk₁)]
  exact le_trans (by linarith : log s - k * mesh ≤ mesh) hmesh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

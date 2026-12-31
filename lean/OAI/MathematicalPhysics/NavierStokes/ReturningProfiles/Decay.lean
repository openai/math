module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential rates

Used in passing from exponential locking to convergence of profiles.
-/

@[expose] public section

open Filter Set Topology

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

/-- Parameter for exponential decay; here simply ℕ or ℝ. -/
class ExponentialParameter (α : Type*) [Preorder α] where
  value : α → ℝ
  tendsto : Tendsto value atTop atTop

instance : ExponentialParameter ℝ := ⟨id, tendsto_id⟩
instance : ExponentialParameter ℕ := ⟨Nat.cast, tendsto_natCast_atTop_atTop⟩

open ExponentialParameter (value)

variable {α β : Type*} [Preorder α] [ExponentialParameter α]
  [Preorder β] [ExponentialParameter β]

/-- `f` (typically a norm or distance) is bounded above by an exponentially
decaying function, at sufficiently large values of its argument. -/
def Decays (f : α → ℝ) : Prop :=
  ∃ a > 0, ∃ C > 0, ∀ᶠ t in atTop, f t ≤ C * Real.exp (-a * ExponentialParameter.value t)

@[simp] theorem value_real (t : ℝ) : ExponentialParameter.value t = t := rfl
@[simp] theorem value_nat (n : ℕ) : ExponentialParameter.value n = n := rfl

namespace Decays

variable {f g : α → ℝ}

theorem mono (hf : Decays f) (h : ∀ᶠ t in atTop, g t ≤ f t) : Decays g := by
  obtain ⟨a, ha, C, hC, h'⟩ := hf
  exact ⟨a, ha, C, hC, h.mp (h'.mono fun _ h₁ h₂ => h₂.trans h₁)⟩

theorem zero : Decays (fun _ : α => (0 : ℝ)) :=
  ⟨1, one_pos, 1, one_pos, Eventually.of_forall fun _ => by positivity⟩

theorem const_mul (hf : Decays f) {k : ℝ} (hk : 0 ≤ k) : Decays fun t => k * f t := by
  rcases hk.eq_or_lt with rfl|hk'
  · simpa using (zero (α := α))
  obtain ⟨a, ha, C, hC, h⟩ := hf
  refine ⟨a, ha, k*C, by positivity, ?_⟩
  filter_upwards [h] with t ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht hk

theorem add (hf : Decays f) (hg : Decays g) : Decays fun t => f t + g t := by
  obtain ⟨a, ha, C, hC, h⟩ := hf
  obtain ⟨b, hb, D, hD, h'⟩ := hg
  refine ⟨min a b, lt_min ha hb, C + D, by positivity, ?_⟩
  have ht : Tendsto (ExponentialParameter.value : α → ℝ) atTop atTop := ExponentialParameter.tendsto
  filter_upwards [h, h', ht.eventually (eventually_ge_atTop 0)] with t ha' hb' ht'
  rw [add_mul]
  refine (add_le_add ha' hb').trans ?_
  gcongr
  · exact min_le_left ..
  · exact min_le_right ..

theorem rpow (hf : Decays f) (hf0 : ∀ᶠ t in atTop, 0 ≤ f t) {p : ℝ} (hp : 0 < p) :
    Decays fun t => f t ^ p := by
  obtain ⟨a, ha, C, hC, h⟩ := hf
  refine ⟨p*a, by positivity, C^p, by positivity, ?_⟩
  filter_upwards [hf0, h] with t ht0 ht
  refine (Real.rpow_le_rpow ht0 ht hp.le).trans ?_
  rw [Real.mul_rpow hC.le (by positivity), ← Real.exp_mul]
  exact le_of_eq (by ring_nf)

theorem tendsto (hf : Decays f) (hf0 : ∀ᶠ t in atTop, 0 ≤ f t) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨a, ha, C, _, h⟩ := hf
  have ht : Tendsto (ExponentialParameter.value : α → ℝ) atTop atTop := ExponentialParameter.tendsto
  have hl := (Real.tendsto_exp_atBot.comp
    (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul C
  rw [mul_zero] at hl
  exact squeeze_zero' hf0 h hl

/-- Reindexing. -/
theorem comp (hf : Decays f) {g : β → α} (hg : Tendsto g atTop atTop)
    {k : ℝ} (hk : 0 < k) (h : ∀ᶠ t in atTop, k * ExponentialParameter.value t ≤ ExponentialParameter.value (g t)) :
    Decays fun t => f (g t) := by
  obtain ⟨a, ha, C, hC, h'⟩ := hf
  refine ⟨a*k, by positivity, C, hC, ?_⟩
  filter_upwards [h, hg.eventually h'] with t ht ht'
  refine ht'.trans ?_
  rw [← neg_mul, mul_assoc]
  rw [neg_mul, neg_mul]
  gcongr

theorem shift {f : ℝ → ℝ} (hf : Decays f) (s : ℝ) : Decays fun t => f (t + s) := by
  refine hf.comp (tendsto_atTop_add_const_right _ s tendsto_id) (half_pos one_pos) ?_
  filter_upwards [eventually_ge_atTop (-2*s)] with t ht
  simp only [value_real]
  linarith

theorem shift_nat {f : ℕ → ℝ} (hf : Decays f) (k : ℕ) : Decays fun n => f (n + k) := by
  refine hf.comp (tendsto_add_atTop_nat _) one_pos (Eventually.of_forall fun _ => ?_)
  simp

theorem geometric_iff {f : ℕ → ℝ} :
    Decays f ↔ ∃ r ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ n, f n ≤ C * r ^ n := by
  constructor
  · rintro ⟨a, ha, C, _, h⟩
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => f n / Real.exp (-a)^n) := by
      refine ⟨C, eventually_map.mpr ?_⟩
      filter_upwards [h] with n hn
      rw [div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_comm _ (-a)]
      exact hn
    obtain ⟨D, hd⟩ := hb.bddAbove_range
    refine ⟨_, ⟨Real.exp_pos (-a), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)⟩,
      max 1 D, by positivity, fun n => ?_⟩
    exact (div_le_iff₀ (by positivity)).mp ((hd (mem_range_self n)).trans (le_max_right ..))
  · rintro ⟨r, hr, C, hC, h⟩
    refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr.1 hr.2), C, hC,
      Eventually.of_forall fun n => ?_⟩
    rw [neg_neg, value_nat, mul_comm _ (n:ℝ), Real.exp_nat_mul, Real.exp_log hr.1]
    exact h n

variable {X : Type*} [PseudoMetricSpace X]

theorem dist_trans {x y z : α → X} (hxy : Decays fun t => dist (x t) (y t))
    (hyz : Decays fun t => dist (y t) (z t)) : Decays fun t => dist (x t) (z t) :=
  (hxy.add hyz).mono (Eventually.of_forall fun _ => dist_triangle ..)

theorem limit {x : α → X} {a : X} (h : Decays fun t => dist (x t) a) : Tendsto x atTop (𝓝 a) :=
  tendsto_iff_dist_tendsto_zero.mpr (h.tendsto (Eventually.of_forall fun _ => dist_nonneg))

theorem converges [CompleteSpace X] {x : ℕ → X}
    (h : Decays fun n => dist (x n) (x (n + 1))) : ∃ y, Decays fun n => dist (x n) y := by
  obtain ⟨r, hr, C, hC, h⟩ := geometric_iff.mp h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr.2 h)
  refine ⟨y, geometric_iff.mpr ⟨r, hr, C / (1-r), div_pos hC (sub_pos.mpr hr.2), fun n => ?_⟩⟩
  rw [div_mul_eq_mul_div]
  exact dist_le_of_le_geometric_of_tendsto r C hr.2 h hy n

end Decays

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

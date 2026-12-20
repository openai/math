module

public import OAI.NumberTheory.BSD.C04.G.A.Reverse


@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Real MeasureTheory Filter

open scoped Topology

/-- Finite right-hand sum with mesh `h`. -/
def steps (n : ℕ) (z h : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, h * f (z + (j+1 : ℝ) * h)

theorem tendsto_steps {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ι}
    (hn : ∀ r, Tendsto (fun i => f i r) l (𝓝 (g r))) (n : ℕ) (z h : ℝ) :
    Tendsto (fun i => steps n z h (f i)) l (𝓝 (steps n z h g)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.mul (hn _)

/-- Lower bound and error for finite right-hand sums. -/
lemma steps_est {f : ℝ → ℝ} (ha : Antitone f) (z : ℝ)
    {h : ℝ} (hp : 0 ≤ h) (n : ℕ) :
    let r := z + n * h
    let I := ∫ x in z..r, f x
    steps n z h f ≤ I ∧ I ≤ steps n z h f + h * (f z - f r) := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    dsimp only at *
    let a := z + n * h
    let b := z + ((n + 1 : ℕ) : ℝ) * h
    have bh : b - a = h := by dsimp [a, b]; push_cast; ring
    have ab : a ≤ b := sub_nonneg.mp (bh.symm ▸ hp)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := a) ha.intervalIntegrable ha.intervalIntegrable]
    have ss : steps (n+1) z h f = steps n z h f + h * f b := by
      simp [steps, Finset.sum_range_succ, b]
    rw [ss]
    constructor
    · apply add_le_add ih.1
      rw [show h * f b = ∫ _ in a..b, f b by
        rw [intervalIntegral.integral_const, bh]; rfl]
      exact intervalIntegral.integral_mono_on ab intervalIntegrable_const ha.intervalIntegrable
        (fun _ hx => ha hx.2)
    · have last : (∫ x in a..b, f x) ≤ h * f a := by
        rw [show h * f a = ∫ _ in a..b, f a by
          rw [intervalIntegral.integral_const, bh]; rfl]
        exact intervalIntegral.integral_mono_on ab ha.intervalIntegrable intervalIntegrable_const
          (fun _ hx => ha hx.1)
      exact (add_le_add ih.2 last).trans (le_of_eq (by dsimp [a, b]; ring))

lemma interval_le_of_steps {f : ℝ → ℝ} (ha : Antitone f) {z b c : ℝ} (hb : z < b)
    (h : ∀ n : ℕ, 0 < n → steps n z ((b-z) / n) f ≤ c) :
    (∫ x in z..b, f x) ≤ c := by
  have t : Tendsto (fun n : ℕ => c + (b-z)/n * (f z - f b)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const (f z - f b))
  apply ge_of_tendsto t
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (b-z) / n := div_pos (sub_pos.mpr hb) (by positivity)
  have e := steps_est ha z pos.le n
  rw [show z + n * ((b-z)/n) = b by field_simp; ring] at e
  exact e.2.trans (add_le_add (h n hn) le_rfl)

lemma tail_le_of_steps {f : ℝ → ℝ} (ha : Antitone f) (hf : ∀ x, 0 ≤ f x) {z c : ℝ}
    (h : ∀ (n : ℕ) (d : ℝ), 0 < n → 0 < d → steps n z d f ≤ c) :
    IntegrableOn f (Set.Ioi z) ∧ (∫ x in Set.Ioi z, f x) ≤ c := by
  have hI : ∀ᶠ b in atTop, (∫ x in z..b, f x) ≤ c := by
    filter_upwards [eventually_gt_atTop z] with b hb
    exact interval_le_of_steps ha hb (fun n hn =>
      h n _ hn (div_pos (sub_pos.mpr hb) (by positivity)))
  have hi : IntegrableOn f (Set.Ioi z) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded c z
      (fun _ => ha.intervalIntegrable.1) tendsto_id
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf _)] using hI
  exact ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi z hi tendsto_id) hI⟩

lemma le_exp_neg_of_tail {f : ℝ → ℝ} (ha : Antitone f)
    (hi : ∀ z, IntegrableOn f (Set.Ioi z))
    (hf : ∀ z, (∫ x in Set.Ioi z, f x) = exp (-z)) (b : ℝ) :
    f b ≤ exp (-b) := by
  have ct : Continuous (fun z => exp (-z)) := continuous_exp.comp continuous_id.neg
  apply ge_of_tendsto
    (show Tendsto (fun z => exp (-z)) (𝓝[<] b) (𝓝 (exp (-b))) from
      ct.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with a ha'
  change a < b at ha'
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha')
  calc (b - a) * f b
    _ = ∫ _ in a..b, f b := by simp
    _ ≤ ∫ x in a..b, f x :=
      intervalIntegral.integral_mono_on ha'.le intervalIntegrable_const ha.intervalIntegrable
        (fun _ hx => ha hx.2)
    _ = ∫ x in a..b, exp (-x) := by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi (hi a) ha'.le, hf, hf,
        ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_Ioi a) ha'.le,
        integral_exp_neg_Ioi, integral_exp_neg_Ioi]
    _ ≤ ∫ _ in a..b, exp (-a) :=
      intervalIntegral.integral_mono_on ha'.le (ct.intervalIntegrable _ _)
        intervalIntegrable_const (fun _ hx => exp_le_exp.mpr (neg_le_neg hx.1))
    _ = (b-a) * exp (-a) := by simp

end OAI.NumberTheory.BSD.C04.G.Move

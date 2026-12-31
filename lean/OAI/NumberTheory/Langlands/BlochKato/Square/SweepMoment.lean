module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The numerical consequence of a sweep

The count estimate of S8 yields a comparison of distributions. Work directly
on the CDFs, for the laws supported to the left of zero.
For the proof fix the strike splits and move them slightly into right-continuity,
then pass to arbitrarily fine uniform splits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Filter MeasureTheory Set

open scoped Topology

/-- The CDF of the negatives. -/
def cdfNeg (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.real (Ici (-t))

/-- A function between left and right limits of the CDF. The values at jump
points won't matter. -/
def CdfBetween (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃t s⦄, t < s → cdfNeg μ t ≤ f s ∧ f t ≤ cdfNeg μ s

/-- Numerical inequality obtained from counting sections on a list of splits. -/
def SweepLe (f g h : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : ℝ) (u : ℕ → ℝ), Monotone u →
    ∑ i ∈ Finset.range n, (f (u (i+1)) - f (u i)) * g (t - u (i+1)) ≤ h t

variable {μ ν ρ : Measure ℝ} {f g h : ℝ → ℝ}

section Finite
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

private theorem tendsto_cdf {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (hea : Antitone e)
    (hel : Tendsto e atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => cdfNeg μ (t + e n)) atTop (𝓝 (cdfNeg μ t)) := by
  let s (n : ℕ) := Ici (-(t + e n))
  have eq : (⋂ n, s n) = Ici (-t) := by
    ext x
    rw [mem_iInter]
    simp only [s, mem_Ici]
    constructor
    · intro h
      simpa using le_of_tendsto (hel.const_add t).neg (Eventually.of_forall h)
    · intro h n
      exact (neg_le_neg (le_add_of_nonneg_right (he n))).trans h
  have hanti : Antitone s := fun i j hij =>
    Ici_subset_Ici.mpr (neg_le_neg (by gcongr; exact hea hij))
  have hl := tendsto_measure_iInter_atTop (μ := μ)
    (fun _ => measurableSet_Ici.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [eq] at hl
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl

private theorem CdfBetween.tendsto (hf : CdfBetween μ f)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hea : Antitone e)
    (hel : Tendsto e atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => f (t + e n)) atTop (𝓝 (cdfNeg μ t)) := by
  have h : Tendsto (fun n => e n + e n) atTop (𝓝 0) := by simpa using hel.add hel
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_cdf (fun n => add_nonneg (he n).le (he n).le) (hea.add hea) h t)
    (fun n => (hf (lt_add_of_pos_right _ (he n))).1) fun n => (hf ?_).2
  linarith only [he n]

theorem SweepLe.cdf (H : SweepLe f g h)
    (hf : CdfBetween μ f) (hg : CdfBetween ν g) (hh : CdfBetween ρ h) :
    SweepLe (cdfNeg μ) (cdfNeg ν) (cdfNeg ρ) := by
  obtain ⟨e, hea, he, hel⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  intro n t u hu
  have hh' : Tendsto (fun k => e k + e k) atTop (𝓝 0) := by simpa using hel.add hel
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ =>
    ((hf.tendsto he hea.antitone hel _).sub (hf.tendsto he hea.antitone hel _)).mul
      (hg.tendsto he hea.antitone hel _))
    (hh.tendsto (fun k => add_pos (he k) (he k)) (hea.antitone.add hea.antitone) hh' t) ?_
  refine Eventually.of_forall fun k => ?_
  refine Eq.trans_le ?_ (H n (t + (e k + e k)) (fun i => u i + e k) (hu.add_const _))
  apply Finset.sum_congr rfl
  intro i _
  rw [show t - u (i+1) + e k = t + (e k + e k) - (u (i+1) + e k) by ring]

private theorem cells {x : ℝ} {u : ℕ → ℝ} (h0 : u 0 < x)
    {n : ℕ} (hn : x ≤ u n) :
    ∃ i < n, u i < x ∧ x ≤ u (i+1) := by
  induction n with
  | zero => exact False.elim (h0.not_ge hn)
  | succ n ih =>
    rcases lt_or_ge (u n) x with h|h
    · exact ⟨n, n.lt_succ_self, h, hn⟩
    · obtain ⟨i, hi, hi'⟩ := ih h
      exact ⟨i, hi.trans n.lt_succ_self, hi'⟩

omit [IsFiniteMeasure ρ] in
private theorem partition (hμ : ∀ᵐ x ∂μ, x ≤ 0) (hν : ∀ᵐ y ∂ν, y ≤ 0)
    (H : SweepLe (cdfNeg μ) (cdfNeg ν) (cdfNeg ρ))
    (t : ℝ) {d : ℝ} (hd : 0 < d) :
    (μ.prod ν).real {z | -t ≤ z.1 + z.2} ≤ cdfNeg ρ (t+d) := by
  let u (k : ℕ) : ℝ := (k : ℝ)*d - 1
  obtain ⟨n, hn⟩ : ∃ n, t ≤ u n := by
    simpa only [u, le_sub_iff_add_le, nsmul_eq_mul] using
      (Archimedean.arch (t+1) hd)
  have hu : Monotone u := by intro i j hij; unfold u; gcongr
  let s (k : ℕ) :=
    (Ici (-u (k+1)) \ Ici (-u k)) ×ˢ Ici (-(t+d-u (k+1)))
  calc
    _ ≤ (μ.prod ν).real (⋃ k ∈ Finset.range n, s k) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
        Measure.quasiMeasurePreserving_snd.ae hν] with z hx hy
      intro (hz : -t ≤ z.1 + z.2)
      have hz1 : u 0 < -z.1 := by simp only [u, Nat.cast_zero]; linarith only [hx]
      obtain ⟨k, hk, hx1, hx2⟩ := cells hz1 (n := n) (by linarith only [hz, hy, hn])
      apply mem_iUnion₂.mpr
      refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
      have step : u (k+1) = u k + d := by dsimp [u]; push_cast; ring
      simp only [s, mem_prod, Set.mem_sdiff, mem_Ici, not_le]
      exact ⟨⟨by linarith only [hx2], by linarith only [hx1]⟩, by linarith only [hx1, hz, step]⟩
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ _ := by
      refine Eq.trans_le ?_ (H n (t+d) u hu)
      apply Finset.sum_congr rfl
      intro k _
      unfold s cdfNeg
      rw [measureReal_prod_prod,
        measureReal_sdiff (Ici_subset_Ici.mpr (neg_le_neg (hu k.le_succ)))
          measurableSet_Ici]

theorem SweepLe.cdf_prod_le (H : SweepLe (cdfNeg μ) (cdfNeg ν) (cdfNeg ρ))
    (hμ : ∀ᵐ x ∂μ, x ≤ 0) (hν : ∀ᵐ y ∂ν, y ≤ 0) (t : ℝ) :
    (μ.prod ν).real {z | -t ≤ z.1 + z.2} ≤ cdfNeg ρ t := by
  obtain ⟨e, hea, he, hel⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ge_of_tendsto (tendsto_cdf (fun n => (he n).le) hea.antitone hel t) ?_
  exact Eventually.of_forall fun n => partition hμ hν H t (he n)

end Finite

end OAI.NumberTheory.Langlands.BlochKato.Square

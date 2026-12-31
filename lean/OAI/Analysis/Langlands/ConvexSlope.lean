module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The right slope of a convex function on the line as a Stieltjes function
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace OAI.Analysis.Langlands

/-- Right derivative. -/
def rightSlope (f : ℝ → ℝ) (x : ℝ) := derivWithin f (Ioi x) x

namespace rightSlope

variable {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {x y : ℝ}
include hf

lemma hasDeriv (x : ℝ) : HasDerivWithinAt f (rightSlope f x) (Ioi x) x :=
  hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

lemma mono : Monotone (rightSlope f) :=
  fun _ _ h ↦ hf.monotoneOn_rightDeriv (by simp) (by simp) h

lemma le_slope (h : x < y) : rightSlope f x ≤ slope f x y :=
  hf.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) h

lemma slope_le (h : x < y) : slope f x y ≤ rightSlope f y :=
  (hf.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) h).trans
    (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp))

lemma support (x y : ℝ) : rightSlope f x * (y - x) ≤ f y - f x := by
  rcases lt_trichotomy x y with h|rfl|h
  · simpa only [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] using le_slope hf h
  · simp
  · simpa only [slope_comm _ y x, slope_def_field, div_le_iff_of_neg (sub_neg.mpr h)]
      using slope_le hf h

lemma continuousWithin (x : ℝ) : ContinuousWithinAt (rightSlope f) (Ici x) x := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    exact ha.trans_le (mono hf hy.le)
  · intro b hb
    have d := hasDeriv hf x
    have sl := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp d
    obtain ⟨z, (hz : x < z), hz'⟩ :=
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (sl.eventually (gt_mem_nhds hb))).exists
    have hl : Tendsto (fun y ↦ slope f y z) (𝓝[>] x) (𝓝 (slope f x z)) := by
      simp only [slope_def_field]
      exact ((d.continuousWithinAt.tendsto).const_sub _).div
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_sub _))
        (sub_pos.mpr hz).ne'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz),
      hl.eventually (gt_mem_nhds hz')] with y hy hy'
    exact (le_slope hf hy).trans_lt hy'

/-- The slope as a Stieltjes function. -/
def stieltjes (hf : ConvexOn ℝ univ f) : StieltjesFunction ℝ :=
  ⟨rightSlope f, mono hf, continuousWithin hf⟩

lemma tendsto_of_asymptote {L : Filter ℝ} (hL : ∀ a, Tendsto (· + a) L L)
    {m d : ℝ} (h : Tendsto (fun x ↦ f x + m*x) L (𝓝 d)) :
    Tendsto (rightSlope f) L (𝓝 (-m)) := by
  let g x := f x + m*x
  change Tendsto g L (𝓝 d) at h
  rw [show -m = d - d - m by ring]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((h.sub (h.comp (hL (-1)))).sub_const m)
    (((h.comp (hL 1)).sub h).sub_const m)
  · intro x
    dsimp [g]
    linarith [support hf x (x + -1)]
  · intro x
    dsimp [g]
    linarith [support hf x (x + 1)]

end rightSlope

end OAI.Analysis.Langlands

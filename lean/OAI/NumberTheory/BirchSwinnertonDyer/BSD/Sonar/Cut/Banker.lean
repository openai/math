module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Crest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Strip

/-!
# Local series convergence and representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {d : ℝ} {m : ℂ → ℝ} {h : Shoal m d} {F : ℝ → ℝ} {a b : ℝ}

/-- A choice of representative on the positive ray. -/
def Render (h : Shoal m d) (F : ℝ → ℝ) : Prop :=
  ∀ᵐ y ∂volume, 0 < y → h.ocean y = F y

lemma render_ocean (h : Shoal m d) : Render h h.ocean := .of_forall fun _ _ => rfl

lemma Render.tile_cast (hf : Render h F) (ha : 0 ≤ a) :
    ∀ᵐ y ∂tile a, h.swell (fun z => slice m z y) = (F y : ℂ) := by
  filter_upwards [tile_mem a, ae_restrict_of_ae hf] with y hy he
  rw [← h.ocean_cast, he (ha.trans_lt hy.1)]

lemma Render.tail (hf : Render h F) {p : ℕ} {C : ℝ} (g : Current h a C) (hp : p ≠ 0)
    (ha : 0 ≤ a) {Y : ℝ} (hY : a ≤ Y) (n : ℕ) (s : Finset ℂ) (hs : h.through n ⊆ s) :
    Pays (tile Y) p (fun y => F y - ∑ z ∈ s, slice m z y) (wallet d C p n) :=
  ((g.day hY).tail hp n s hs).congr ((hf.tile_cast (ha.trans hY)).mono
    (fun _ e => congrArg (· - _) e))

lemma Render.eval (hf : Render h F) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable F volume a b ∧
    Tendsto (fun s : Finset ℂ => ∫ y in a..b, ‖(F y : ℂ) - ∑ z ∈ s, slice m z y‖)
      atTop (𝓝 0) := by
  obtain ⟨C,g⟩ := h.current ha
  have k n s hs := pays_tiles hab (fun Y hY => hf.tail g one_ne_zero ha.le hY n s hs)
  constructor
  · rw [strip_integrable hab]
    simpa using (k 0 ∅ (by simp [Shoal.through])).re.int
  · simp_rw [strip_integral hab]
    refine tendsto_order.mpr
      ⟨fun _ e => .of_forall (fun _ => e.trans_le (integral_nonneg (fun _ => norm_nonneg _))), ?_⟩
    intro ε hε
    obtain ⟨n,hn⟩ := (((wallet_tends d C 1).const_mul (b-a+1)).eventually
      (gt_mem_nhds (by simpa))).exists
    filter_upwards [eventually_ge_atTop (h.through n)] with s hs using (k n s hs).cost.trans_lt hn

lemma Render.integral (hf : Render h F) (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Set.uIcc a b)) :
    HasSum (fun z => ∫ y in a..b, slice m z y * g y)
      (∫ y in a..b, F y * g y) := by
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg
  obtain ⟨i,t⟩ := hf.eval ha hab
  have ic : IntervalIntegrable (fun y => (F y : ℂ)) volume a b :=
    ⟨i.1.ofReal, i.2.ofReal⟩
  have l := t.mul_const C
  rw [zero_mul] at l
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) l
  have j : IntervalIntegrable (fun y => ∑ z ∈ s, slice m z y) volume a b :=
    (continuous_finsetSum s (fun z _ => continuous_slice m z)).intervalIntegrable _ _
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_finsetSum
    (fun z _ => ((continuous_slice m z).intervalIntegrable ..).mul_continuousOn hg)]
  simp_rw [← Finset.sum_mul]
  rw [← intervalIntegral.integral_sub (ic.mul_continuousOn hg) (j.mul_continuousOn hg),
      ← intervalIntegral.integral_mul_const]
  simp_rw [← sub_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab ((ic.sub j).mul_continuousOn hg).norm
      ((ic.sub j).norm.mul_const C) ?_)
  intro y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC y (Set.Icc_subset_uIcc hy)) (norm_nonneg _)

/-- A tame representative. -/
structure Banker (h : Shoal m d) (F : ℝ → ℝ) : Prop where
  render : Render h F
  meas : Measurable F
  bdd (b : ℝ) : ∃ C, ∀ y ∈ Set.Icc 0 b, ‖F y‖ ≤ C

/-- Uniform unit interval moments with exact exponent d+1. -/
lemma Render.bulk (hf : Render h F) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : ℕ), p ≠ 0 → ∀ Y : ℝ, 1 ≤ Y →
    Pays (tile Y) p F (C * ((max p 2 : ℕ) : ℝ) ^ (d+1)) := by
  obtain ⟨C,g⟩ := h.current zero_lt_one
  refine ⟨C,g.nonneg,fun p hp Y hY => ?_⟩
  simpa only [Complex.ofReal_re, wallet_zero] using
    (((g.day hY).total hp).congr (hf.tile_cast (zero_le_one.trans hY))).re

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

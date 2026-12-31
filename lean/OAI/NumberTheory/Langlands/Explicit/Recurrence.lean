module

public import OAI.NumberTheory.Langlands.Explicit.RecurrenceAPI
import Mathlib.Analysis.Normed.Group.Tannery
import OAI.NumberTheory.Langlands.Explicit.Atomic
import OAI.NumberTheory.Langlands.Explicit.Returns
import OAI.NumberTheory.Langlands.Explicit.Diffuse
import OAI.NumberTheory.Langlands.Explicit.PrimeBump
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniqueness by recurrence

We finish the comparison by detecting atoms. P1 `uni:recurrence`.
-/

noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology ContDiff

namespace OAI.NumberTheory.Langlands.Explicit

variable {R : (ℝ → ℂ) → ℂ} {α f : ℝ → ℂ}

lemma Diffuse.tendsto_zero (h : Diffuse R) (hf : Test f) :
    Tendsto (fun y ↦ R (slide f y)) atTop (𝓝 0) := by
  obtain ⟨ν,_,ht,hb⟩ := h
  obtain ⟨C,hC⟩ := hf.bounded
  have hlim : Tendsto (fun y ↦ ∫ x, ‖slide f y x‖ ∂ν) atTop (𝓝 (∫ _x : ℝ, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence ((Ici 1).indicator fun _ ↦ C)
      (.of_forall fun y ↦ (hf.slide y).continuous.norm.aestronglyMeasurable) ?_
      ((integrableOn_const (ht 1 zero_lt_one).ne).integrable_indicator measurableSet_Ici)
      (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [hf.eventually_slide 1] with y hy
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ Ici (1:ℝ)
      · rw [norm_norm,indicator_of_mem hx]; exact hC _
      · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (mt (@hy x) hx)]
        simp
    · obtain ⟨a,ha⟩ := exists_gt x
      refine tendsto_const_nhds.congr' ((hf.eventually_slide a).mono fun y hy ↦ ?_)
      simp only [image_eq_zero_of_notMem_tsupport (mt (@hy x) ha.not_ge),norm_zero]
  rw [integral_zero] at hlim
  exact squeeze_zero_norm' ((hf.eventually_slide 1).mono fun y hy ↦
    hb _ (hf.slide y).smooth (hf.slide y).compact
      (hy.trans (Ici_subset_Ioi.mpr zero_lt_one))) hlim

lemma tail_mk {X Y : ℝ → ℂ}
    (he : Tendsto (fun y ↦ Y y - X y) atTop (𝓝 0))
    (hx : (∃ C : ℝ, ∀ᶠ y in atTop, ‖X y‖ ≤ C) ∧ TailUC X) :
    (∃ C : ℝ, ∀ᶠ y in atTop, ‖Y y‖ ≤ C) ∧ TailUC Y := by
  obtain ⟨⟨C,hC⟩,hx⟩ := hx
  constructor
  · refine ⟨1+C,?_⟩
    filter_upwards [Metric.tendsto_nhds.mp he 1 one_pos,hC] with y hy hc
    rw [dist_zero_right] at hy
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hy.le hc)
  · have ht : Tendsto (fun v : ℝ × ℝ ↦ v.1 + v.2) (atTop ×ˢ 𝓝 0) atTop :=
      tendsto_fst.atTop_add tendsto_snd
    unfold TailUC at *
    have h := ((he.comp ht).sub (he.comp tendsto_fst)).add hx
    rw [sub_self,add_zero] at h
    refine h.congr fun v ↦ ?_
    simp only [Function.comp]
    ring

namespace HasDiscrepancy

variable (h : HasDiscrepancy R α)
include h

lemma diffuse' : Diffuse (fun f ↦ R f - atomic α f) := h.diffuse

lemma atomicLocal : AtomicLocal α := h.locally

lemma rightTame : RightTame R := by
  intro f hf
  refine tail_mk (X := fun y ↦ atomic α (slide f y)) (h.diffuse'.tendsto_zero hf) ?_
  obtain ⟨r,hr,hs⟩ := hf.radius
  obtain ⟨A,hA⟩ := hf.bounded
  have hs' (y z : ℝ) (hzy : dist z y ≤ 1) :
      Function.support (slide f z) ⊆ Metric.closedBall y (r+1) := by
    intro x hx
    have hx' := Metric.mem_closedBall.mp (hs z (subset_tsupport _ hx))
    exact Metric.mem_closedBall.mpr ((dist_triangle x z y).trans (add_le_add hx' hzy))
  have hs0 (y : ℝ) := hs' y y (by simp)
  obtain ⟨C,hC⟩ := h.tail (r+1) (by positivity)
  change ∀ᶠ y in atTop, atomicMass α _ ≤ C at hC
  have hi := AtomicLocal.closedBall h.atomicLocal (r+1)
  constructor
  · refine ⟨C*A, ?_⟩
    filter_upwards [hC,hi] with y hy hj
    exact (norm_atomic hj (hs0 y) (fun _ ↦ hA _)).trans (mul_le_mul_of_nonneg_right hy
      ((norm_nonneg _).trans (hA 0)))
  · rw [TailUC, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, 0 < a ∧ C*a < ε := by
      have ht := (continuous_const.mul continuous_id).tendsto (0:ℝ) (f := fun a ↦ C*a)
      rw [mul_zero] at ht
      exact ((eventually_mem_nhdsWithin (s := Ioi 0)).and
        ((ht.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
      (hf.compact.uniformContinuous_of_continuous hf.continuous) a ha
    filter_upwards [tendsto_fst.eventually hC,tendsto_fst.eventually hi,
      tendsto_snd.eventually (Metric.ball_mem_nhds _ (lt_min hδ one_pos))]
    rintro ⟨y,t⟩ hy hj (ht : dist t 0 < min δ 1)
    have hdist : dist (y+t) y ≤ 1 := by simpa using (lt_min_iff.mp ht).2.le
    rw [dist_zero_right, atomic_sub
      (summable_atomic hj (hs' y (y+t) hdist) fun _ ↦ hA _)
      (summable_atomic hj (hs0 y) fun _ ↦ hA _)]
    refine lt_of_le_of_lt ((norm_atomic hj ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hy ha.le)) ha'
    · exact (Function.support_sub ..).trans (union_subset (hs' y (y+t) hdist) (hs0 y))
    · intro x
      rw [slide,slide,← dist_eq_norm]
      refine (hd ?_).le
      rw [sub_add_eq_sub_sub, dist_eq_norm, sub_right_comm, sub_self]
      simpa using (lt_min_iff.mp ht).1

lemma zero (hr : Returns R) :
    (∀ f, Test f → R f = 0) ∧ ∀ x, 0 < x → α x = 0 := by
  obtain ⟨u,hu,hr⟩ := hr
  have ht (f) (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      Tendsto (fun n ↦ atomic α (slide f (u n))) atTop (𝓝 (R f)) := by
    have hf : Test f := ⟨hd,hc⟩
    simpa [Function.comp] using (hr f hf).sub ((h.diffuse'.tendsto_zero hf).comp hu)
  have hz (x : ℝ) (hx : 0 < x) : α x = 0 := by
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioi_mem_nhds hx)
    have hi := h.locally (isCompact_closedBall _ _) hsub
    obtain ⟨δ,-,hδ,htδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose f hd hc hs he hb using fun n ↦ exists_bump
      (inter_mem (Metric.closedBall_mem_nhds x hr) (Metric.ball_mem_nhds x (hδ n)))
    have hf {s} (hs' : s ∈ 𝓝 x) : ∀ᶠ n in atTop, tsupport (f n) ⊆ s := by
      obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp hs'
      exact (htδ.eventually (gt_mem_nhds ha)).mono fun n hn ↦
        (hs n).trans (inter_subset_right.trans ((Metric.ball_subset_ball hn.le).trans ha'))
    have hRf := h.limits u hu R ht x f hd hb
      (fun a ha ↦ hf (Metric.ball_mem_nhds x ha))
    have hDf : Tendsto (fun n ↦ R (f n) - atomic α (f n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨s,hs,-,small⟩ := h.diffuse'.small hx hε
      exact (hf hs).mono fun n hn ↦ by simpa using small _ (hd n) hn (hb n)
    have hAf : Tendsto (fun n ↦ atomic α (f n)) atTop (𝓝 (α x)) := by
      classical
      unfold atomic
      rw [show α x = ∑' t, if t=x then α t else 0 by simp]
      refine tendsto_tsum_of_dominated_convergence hi.norm (fun t ↦ ?_)
        (.of_forall fun n t ↦ ?_)
      · split
        next e => subst t; simp [he]
        next e =>
          refine tendsto_const_nhds.congr' ((hf (compl_singleton_mem_nhds (Ne.symm e))).mono
            fun n hn ↦ ?_)
          simp [image_eq_zero_of_notMem_tsupport
            (show t ∉ tsupport (f n) from fun h ↦ hn h rfl)]
      · simpa using norm_atomic_term (α := α)
          ((subset_tsupport _).trans ((hs n).trans inter_subset_left)) (hb n) t
    exact tendsto_nhds_unique hAf (by simpa using hRf.sub hDf)
  refine ⟨fun f hf ↦ tendsto_nhds_unique (ht f hf.smooth hf.compact)
    (tendsto_const_nhds.congr' ?_), hz⟩
  filter_upwards [hu.eventually (hf.eventually_slide 1)] with n hn
  symm
  unfold atomic
  refine (tsum_congr (g := fun _ ↦ 0) fun x ↦ ?_).trans tsum_zero
  by_cases hx : x ∈ tsupport (slide f (u n))
  · rw [hz x (zero_lt_one.trans_le (hn hx)),zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

end HasDiscrepancy

/-- P1 `uni:recurrence`. -/
public theorem recurrence : Recurrence where
  eq hs ha hd := by
    obtain ⟨he,hz⟩ := hd.zero (returns ha hs hd.rightTame)
    exact ⟨fun f h c ↦ sub_eq_zero.mp (he _ ⟨h,c⟩),hz⟩

end OAI.NumberTheory.Langlands.Explicit

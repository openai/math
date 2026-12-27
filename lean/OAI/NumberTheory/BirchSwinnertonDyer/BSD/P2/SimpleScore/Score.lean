module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Metric

/-!
# Compatibility with scores
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat MeasureTheory
open scoped Classical


namespace FiniteLaw

variable {X : Type*} [MeasurableSpace X]

structure Realizes (E : FiniteLaw X) (μ : Measure X) : Prop where
  integrable (φ : X → ℝ) : Integrable φ μ
  integral (φ : X → ℝ) : (∫ x, φ x ∂μ) = E φ

lemma Realizes.isFiniteMeasure {E : FiniteLaw X} {μ} (h : Realizes E μ) :
    IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp (h.integrable _)

lemma Realizes.real {E : FiniteLaw X} {μ} (h : Realizes E μ) {s} (hs : MeasurableSet s) :
    μ.real s = E (s.indicator 1) := by
  rw [← h.integral,integral_indicator_one hs]

lemma exists_realizes [MeasurableSingletonClass X] (E : FiniteLaw X)
    (h : ∀ φ : X → ℝ, (∀ x, 0 ≤ φ x) → 0 ≤ E φ) :
    ∃ μ, Realizes E μ := by
  obtain ⟨s,hs⟩ := E.finite
  let ν x := ENNReal.ofReal (E.weight x) • Measure.dirac x
  have hi (φ : X → ℝ) (x) : Integrable φ (ν x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨∑ x ∈ s, ν x,
    fun φ => integrable_finsetSum_measure.mpr fun _ _ => hi φ _, fun φ => ?_⟩
  rw [integral_finsetSum_measure (fun _ _ => hi φ _),hs.eval]
  refine Finset.sum_congr rfl ?_
  intro x _
  have hw : 0 ≤ E.weight x := h _ (fun _ => by split <;> norm_num)
  simp [ν,integral_smul_measure,hw]

end FiniteLaw

section Gap

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

lemma size_isVol : IsVol (size : L → ℝ) := LengthLattice.isSize.vol

lemma gap_size (f g : SimpleScore L) :
    f.gap g size = f.d₁ g := by
  rw [gap_lovasz _ _ size_isVol.modular,d₁_trace]
  rfl

lemma call_trace (f g : SimpleScore L) (a) :
    f.call g size a = (f ⊔ g.shift a).trace - (g.shift a).trace :=
  call_lovasz _ _ size_isVol.modular a

end Gap

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable (f g : SimpleScore L)

lemma realizes_law : (f.law size).Realizes f.toScore.law := by
  obtain ⟨μ,h⟩ := (f.law size).exists_realizes
    (fun _ hp => f.law_nonneg size_isVol.mono (fun _ _ => hp _))
  have := h.isFiniteMeasure
  have he : f.toScore.law = μ := by
    apply Score.ext_real_Ici
    intro a
    rw [Score.law_Ici,h.real measurableSet_Ici]
    have h' := f.law_tail size a
    rw [size_bot,sub_zero] at h'
    exact h'.symm.trans (FiniteLaw.eval_congr _ fun _ => by simp [Set.indicator])
  exact he.symm ▸ h

lemma realizes_pair : (f.pair g size).Realizes (f.toScore.pair g.toScore) := by
  obtain ⟨μ,h⟩ := (f.pair g size).exists_realizes
    (fun _ hp => f.pair_nonneg g size_isVol (fun _ _ _ _ => hp _))
  have := h.isFiniteMeasure
  have he : f.toScore.pair g.toScore = μ := by
    apply Score.ext_real_rect
    intro x y
    rw [Score.pair_rect,h.real (measurableSet_Ici.prod measurableSet_Ici)]
    have h' := f.pair_rect g size x y
    rw [size_bot,sub_zero] at h'
    exact h'.symm.trans (FiniteLaw.eval_congr _ fun _ => by simp [Set.indicator,Prod.le_def])
  exact he.symm ▸ h

lemma inner_toScore :
    f.toScore.inner g.toScore = f.inner g size :=
  (f.realizes_pair g).integral _

lemma d₂_toScore :
    f.toScore.d₂ g.toScore = Real.sqrt (f.dsq g size) := by
  rw [Score.d₂,(f.realizes_pair g).integral]
  rfl

lemma d₂_toScore_sq :
    f.toScore.d₂ g.toScore ^ 2 = f.dsq g size := by
  rw [d₂_toScore,Real.sq_sqrt (f.dsq_nonneg g size_isVol)]

lemma call_toScore_trace (a) :
    f.call g size a = (f.toScore ⊔ g.toScore.shift a).trace - (g.toScore.shift a).trace := by
  rw [← toScore_shift,← toScore_sup,trace_toScore,trace_toScore,call_trace]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

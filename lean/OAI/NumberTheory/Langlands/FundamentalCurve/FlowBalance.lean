module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! A probability law on a compact packet of open periodic flow orbits
is determined by invariance and equality of orbit masses. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FlowBalance

open Set MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

public section

@[expose] def orbit (r : ℝ → X → X) (x : X) := range (r · x)

/-- Compact locus, every orbit through it periodic and open. -/
structure Packet (r : ℝ → X → X) (S : Set X) : Prop where
  compact : IsCompact S
  zero (x) : r 0 x = x
  add (t u x) : r (t+u) x = r t (r u x)
  cont : Continuous (Function.uncurry r)
  periods {x} : x ∈ S → ∃ L, 0 < L ∧ r L x = x
  opens {x} : x ∈ S → IsOpen (orbit r x)

/-- Uniquely specifies a probability on a packet. -/
structure Law (r : ℝ → X → X) (S : Set X) (μ : Measure X) : Prop where
  probability : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ S
  invariance (t) : MeasurePreserving (r t) μ μ
  balance {x y} : x ∈ S → y ∈ S → μ (orbit r x) = μ (orbit r y)

end

variable {r : ℝ → X → X} {S : Set X} {μ ν : Measure X}
    (h : Packet r S) (P : Law r S μ) (Q : Law r S ν)

include h P

theorem quota {x : X} (hx : x ∈ S) {L} (hL : 0 < L) (hLx : r L x = x)
    {A : Set X} (hA : MeasurableSet A) (ha : A ⊆ orbit r x) :
    L * μ.real A =
      μ.real (orbit r x) * ∫ t in Ioc 0 L, A.indicator (fun _ => (1:ℝ)) (r t x) := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have := P.probability
  have hi : Integrable (Function.uncurry (fun t y => f (r t y)))
      ((volume.restrict (Ioc 0 L)).prod μ) := by
    refine Integrable.of_bound ((hf.comp h.cont.measurable).aestronglyMeasurable) 1
      (ae_of_all _ fun z => ?_)
    change ‖f (r z.1 z.2)‖ ≤ 1
    simp only [f, indicator]
    split <;> simp
  have single t : ∫ y, f (r t y) ∂μ = μ.real A := by
    rw [← integral_map (P.invariance t).measurable.aemeasurable hf.aestronglyMeasurable,
      (P.invariance t).map_eq]
    simp [f, integral_indicator hA]
  calc
    _ = ∫ t in Ioc 0 L, ∫ y, f (r t y) ∂μ := by simp [single, hL.le]
    _ = ∫ y, ∫ t in Ioc 0 L, f (r t y) ∂volume ∂μ := integral_integral_swap hi
    _ = _ := ?_
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator (h.opens hx).measurableSet]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ orbit r x
  · rw [indicator_of_mem hy]
    obtain ⟨s,rfl⟩ := hy
    let g := fun t => f (r t x)
    have hp : Function.Periodic g L := by intro; simp [g, h.add, hLx]
    simp_rw [← h.add, ← intervalIntegral.integral_of_le hL.le]
    change ∫ t in 0..L, g (t+s) = ∫ t in 0..L, g t
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm L, hp.intervalIntegral_add_eq s 0,
      zero_add]
  · rw [indicator_of_notMem hy]
    have hz (t) : f (r t y) = 0 := by
      apply indicator_of_notMem
      intro hty
      obtain ⟨u,hu⟩ := ha hty
      exact hy ⟨-t+u, by dsimp only at hu ⊢; rw [h.add, hu, ← h.add, neg_add_cancel, h.zero]⟩
    simp [hz]

include Q

theorem match_of_le {x} (hx : x ∈ S) (hm : μ (orbit r x) ≤ ν (orbit r x)) :
    μ = ν := by
  have := P.probability
  have := Q.probability
  have local_bound {y} (hy : y ∈ S) {A} (hA : MeasurableSet A) (ha : A ⊆ orbit r y) :
      μ A ≤ ν A := by
    obtain ⟨L,hL,he⟩ := h.periods hy
    have h' : μ.real (orbit r y) ≤ ν.real (orbit r y) := by
      rw [Measure.real, Measure.real, P.balance hy hx, Q.balance hy hx]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hm
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    change μ.real A ≤ ν.real A
    rw [← mul_le_mul_iff_right₀ hL, quota h P hy hL he hA ha, quota h Q hy hL he hA ha]
    exact mul_le_mul_of_nonneg_right h' (integral_nonneg fun _ =>
      indicator_nonneg (fun _ _ => zero_le_one) _)
  let F (s : Finset S) := ⋃ y ∈ (s : Set S), orbit r y.val
  have bound (s : Finset S) {A} (hA : MeasurableSet A) (ha : A ⊆ F s) : μ A ≤ ν A := by
    classical
    induction s using Finset.induction_on generalizing A with
    | empty =>
      simp [F] at ha
      simp [ha]
    | @insert y s _ ih =>
      let U := orbit r y.val
      have hU : MeasurableSet U := (h.opens y.prop).measurableSet
      rw [← measure_inter_add_sdiff A hU, ← measure_inter_add_sdiff (μ := ν) A hU]
      refine add_le_add (local_bound y.prop (hA.inter hU) inter_subset_right)
        (ih (hA.diff hU) ?_)
      have hsub : A ⊆ U ∪ F s := by simpa only [U,F,Finset.coe_insert,biUnion_insert] using ha
      exact fun _ hz => (hsub hz.1).resolve_left hz.2
  obtain ⟨s,hs⟩ := h.compact.elim_finite_subcover (fun y : S => orbit r y.val)
    (fun y => h.opens y.prop) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,0,h.zero y⟩)
  have hf : MeasurableSet (F s) := (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    h.opens (Subtype.prop _)).measurableSet
  refine Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun A hA => ?_)
  have h1 : μ A = μ (A ∩ F s) := measure_congr (P.support.mono fun z hz =>
    propext ⟨fun ha => ⟨ha,hs hz⟩, And.left⟩)
  rw [h1]
  exact (bound s (hA.inter hf) inter_subset_right).trans (measure_mono inter_subset_left)

public theorem uniqueness : μ = ν := by
  have := P.probability
  obtain ⟨x,hx⟩ := P.support.exists
  rcases le_total (μ (orbit r x)) (ν (orbit r x)) with hm|hm
  · exact match_of_le h P Q hx hm
  · exact (match_of_le h Q P hx hm).symm

omit h P Q

public theorem Law.map {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {q : ℝ → Y → Y} {K : Set Y}
    (P : Law r S μ) (e : X ≃ₜ Y) (hk : Packet q K)
    (hf : ∀ t x, e (r t x) = q t (e x)) (hs : ∀ x, e x ∈ K ↔ x ∈ S) :
    Law q K (μ.map e) where
  probability := by
    have := P.probability
    exact (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  support := e.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mpr
    (P.support.mono fun x hx => (hs x).mpr hx)
  invariance t := by
    have ht : Measurable (q t) :=
      (hk.cont.comp (continuous_const.prodMk continuous_id)).measurable
    refine ⟨ht, ?_⟩
    rw [Measure.map_map ht e.measurable,
        ← show e ∘ r t = q t ∘ e from funext (hf t),
        ← Measure.map_map e.measurable (P.invariance t).measurable, (P.invariance t).map_eq]
  balance {x y} hx hy := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    have pre (a) : e ⁻¹' orbit q (e a) = orbit r a := by
      ext z
      change (∃ t, q t (e a) = e z) ↔ ∃ t, r t a = z
      simp_rw [← hf, e.injective.eq_iff]
    rw [Measure.map_apply e.measurable (hk.opens hx).measurableSet,
        Measure.map_apply e.measurable (hk.opens hy).measurableSet, pre, pre]
    exact P.balance ((hs _).mp hx) ((hs _).mp hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.FlowBalance

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sigma
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGerm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-!
# Evaluation measure on finite prime windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

variable {α : Type*} [HasPrimeEvals α] {P : α} {G : Type*}

variable (s : Sample P G)

/-- Selected part of `pBeta` on a finite prime window, unscaled. -/
def weight (W : Finset Nat.Primes) : Measure (PPoint P) :=
  ∑ p ∈ W, ENNReal.ofReal (deltaPrime p) •
    Measure.map (Sigma.mk p) ((pLaw P p).restrict (s.sel p))

/-- Event on the window. -/
def win (W : Finset Nat.Primes) : Set (PPoint P) :=
  {q | q ∈ s.event ∧ q.1 ∈ W}

instance [ProbEvals P] (W : Finset Nat.Primes) : IsFiniteMeasure (s.weight W) := by
  unfold weight
  constructor
  rw [Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.mpr fun _ _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integral_weight {W : Finset Nat.Primes} {f : PPoint P → ℝ}
    (h : Integrable f (s.weight W)) :
    (∫ q, f q ∂s.weight W) =
      ∑ p ∈ W, deltaPrime p * ∫ e in s.sel p, f ⟨p,e⟩ ∂pLaw P p := by
  unfold weight at *
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_smul_measure, (embedding_sigmaMk p).integral_map,
      ENNReal.toReal_ofReal (deltaPrime_positive p).le, smul_eq_mul]
  · exact fun _ hp => h.mono_measure (Finset.single_le_sum
      (f := fun p => ENNReal.ofReal (deltaPrime p) • Measure.map (Sigma.mk p) ((pLaw P p).restrict (s.sel p)))
      (fun _ _ => bot_le) hp)

namespace IsMeasurable

variable {s} [MeasurableSpace G]

theorem measurableSet_event (hs : s.IsMeasurable) : MeasurableSet s.event :=
  measurableSet_sigma.mpr hs.measurable_sel

theorem measurableSet_win (hs : s.IsMeasurable) (W : Finset Nat.Primes) :
    MeasurableSet (s.win W) := by
  refine hs.measurableSet_event.inter (show MeasurableSet {q : PPoint P | q.1 ∈ W} from ?_)
  refine measurableSet_sigma.mpr fun p => ?_
  change MeasurableSet { _e : PEval P p | p ∈ W }
  by_cases h : p ∈ W <;> simp [h]

theorem weight_eq (hs : s.IsMeasurable) (W : Finset Nat.Primes) :
    s.weight W = (pBeta P).restrict (s.win W) := by
  ext A hA
  have hwin := hs.measurableSet_win W
  unfold weight pBeta
  rw [Measure.restrict_apply hA, Measure.sum_apply _ (hA.inter hwin),
    Measure.finsetSum_apply, tsum_eq_sum (s := W)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Measure.smul_apply, Measure.smul_apply, (embedding_sigmaMk p).map_apply,
      (embedding_sigmaMk p).map_apply, Measure.restrict_apply (measurable_sigmaMk p hA),
      Set.preimage_inter]
    have e : Sigma.mk p ⁻¹' s.win W = s.sel p := Set.ext fun _ => and_iff_left hp
    rw [e]
  · intro p hp
    have e : Sigma.mk p ⁻¹' s.win W = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => hp h.2
    rw [Measure.smul_apply, (embedding_sigmaMk p).map_apply, Set.preimage_inter, e,
      Set.inter_empty, measure_empty, smul_zero]

theorem ae_mem_win (hs : s.IsMeasurable) (W : Finset Nat.Primes) :
    ∀ᵐ q ∂s.weight W, q ∈ s.win W := by
  rw [hs.weight_eq]
  exact ae_restrict_mem (hs.measurableSet_win W)

theorem measurable_theta (hs : s.IsMeasurable) (n : ℝ) :
    Measurable (fun q => s.theta (n,q)) :=
  measurable_sigma.mpr fun p => (measurable_const (a := Multiplicative.ofAdd (logPrime p - n))).prodMk (hs.measurable_h p)

theorem weight_apply (hs : s.IsMeasurable) (W : Finset Nat.Primes) (A : Set (PPoint P)) :
    (s.weight W) A = pBeta P (A ∩ s.win W) := by
  rw [hs.weight_eq]
  exact Measure.restrict_apply' (hs.measurableSet_win W)

end IsMeasurable

end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections

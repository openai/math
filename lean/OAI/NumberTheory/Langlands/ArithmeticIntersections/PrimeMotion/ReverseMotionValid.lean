module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReversePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.Horizon

/-! Validity and horizon across reversal -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open MeasureTheory.Langlands

open Arith _root_.MeasureTheory Set

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {G : Type}
  {r : Reversal R S} {m : PrimeMotion P G} {m' : PrimeMotion Q G}

lemma reverse_reverseOf (m : PrimeMotion P G) (Q : PrimePlaces S) (r : Reversal R S)
    (hr : ∀ p ∈ m.retained, r.Reflects (P.place p) (Q.place p)) :
    (m.reverse Q r hr).ReverseOf m r where
  subset := subset_rfl
  reflects := hr
  eq_h p hp e f hef := by rw [reverse_h m _ _ _ hp, Function.comp_apply, hef.symm.eval_eq]

lemma ReverseOf.symm (h : m'.ReverseOf m r) (hs : m.retained ⊆ m'.retained) :
    m.ReverseOf m' r.symm where
  subset := hs
  reflects p hp := (h.reflects p (hs hp)).symm
  eq_h p hp e f hef := (h.eq_h p (hs hp) f e hef.symm).symm

variable [EvalSimplex]

lemma ReverseOf.eq_h_eval (h : m'.ReverseOf m r) {p} (hp : p ∈ m'.retained) (e) :
    m'.h p ((h.reflects p hp).eval e) = m.h p e :=
  h.eq_h p hp e _ ((h.reflects p hp).matches_eval e)

lemma ReverseOf.h_eq (h : m'.ReverseOf m r) {p} (hp : p ∈ m'.retained) :
    m'.h p = m.h p ∘ (h.reflects p hp).symm.eval := by
  ext f
  exact h.eq_h p hp _ f ((h.reflects p hp).symm.matches_eval f).symm

variable [MeasurableSpace G] [TopologicalSpace G]

lemma ReverseOf.law (h : m'.ReverseOf m r) (hm : m.Valid) {p} (hp : p ∈ m'.retained) :
    m'.law p = m.law p := by
  have k := (h.reflects p hp).symm.measurePreserving_eval
  rw [m.law_eq_map p (hm.measurable p).aemeasurable, PrimeMotion.law, h.h_eq hp,
    mapOrZero_eq_map ((hm.measurable p).comp k.measurable).aemeasurable,
    ← Measure.map_map (hm.measurable p) k.measurable, k.map_eq]

lemma Valid.reverse (hm : m.Valid) (hQ : Q.ValidOn m.retained) (r : Reversal R S)
    (hr : ∀ p ∈ m.retained, r.Reflects (P.place p) (Q.place p)) :
    (m.reverse Q r hr).Valid where
  places := hQ
  sparse := hm.sparse
  continuous {p} hp := by
    rw [reverse_h m _ _ _ hp]
    exact (hm.continuous hp).comp (hr p hp).symm.continuous_eval
  measurable p := by
    by_cases hp : p ∈ m.retained
    · rw [reverse_h m _ _ _ hp]
      exact (hm.measurable p).comp (hr p hp).symm.measurePreserving_eval.measurable
    · rw [reverse_h_notMem _ _ _ _ hp]
      exact measurable_const

lemma Valid.exists_reverse [HaveReversePlaces] (hm : m.Valid) (r : Reversal R S) :
    ∃ (Q : PrimePlaces S) (m' : PrimeMotion Q G),
      m'.ReverseOf m r ∧ m'.Valid ∧ m'.retained = m.retained := by
  obtain ⟨Q,f,g⟩ := P.exists_reverse r
  exact ⟨Q,m.reverse Q r (fun p _ ↦ f p), m.reverse_reverseOf ..,
    hm.reverse (g hm.places) r _, rfl⟩

omit [EvalSimplex] in
private lemma massBound (hm : m.Valid) (p) : (m.measure p).real univ ≤ 1 := by
  by_cases hp : p ∈ m.retained
  · rw [m.measure_of_mem hp, m.law_eq_map p (hm.measurable p).aemeasurable, Measure.real, Measure.map_apply (hm.measurable p)
      MeasurableSet.univ, preimage_univ, measure_univ, ENNReal.toReal_one]
  · simp [m.measure_of_notMem hp]

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma ReverseOf.horizon (h : m'.ReverseOf m r) (hm : m.Valid) (hm' : m'.Valid)
    (H : m.Horizon) : m'.Horizon := by
  refine HorizonLaw.congr_sparse H (massBound hm) (massBound hm') hm'.sparse fun p hp ↦ ?_
  rw [notMem_compl_iff] at hp
  rw [m.measure_of_mem (h.subset hp), m'.measure_of_mem hp, h.law hm hp]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

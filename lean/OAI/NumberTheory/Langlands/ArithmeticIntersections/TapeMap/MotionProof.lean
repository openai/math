module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMapSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates

/-!
# Motion transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open MeasureTheory.Langlands

open _root_.MeasureTheory Arith

/-- Interface for arithmetic evaluation transport at matched places. -/
structure Evaluates {R S : Arith} (m : Map R S) (v : R.Place) (w : S.Place) : Prop where
  mp : MeasurePreserving (m.eval v w) w.law v.law
  reads (e) : Reads m.toAddMap 1 (m.eval v w e) e

def EvalAssumption : Prop :=
  ∀ {R S : Arith} [Ambient R] [Ambient S] (m : Map R S), m.Strong →
    ∀ {v w}, m.place v = w → Evaluates m v w

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}

theorem Evaluates.surjective {v : R.Place} {w : S.Place} (e : Evaluates m v w) :
    Function.Surjective (m.eval v w) := by
  intro x
  by_contra hn
  have ho := (isCompact_range (m.continuous_eval v w)).isClosed.isOpen_compl
  have hp := ho.measure_pos v.law ⟨x, hn⟩
  rw [← e.mp.measure_preimage ho.measurableSet.nullMeasurableSet] at hp
  simp at hp

theorem motionProof (e : EvalAssumption) : MotionAPI where
  valid {R S} _ _ {P Q m G} _ _ {d} hm hd :=
    { places := hm.target
      sparse := hd.sparse
      continuous := fun hp => (hd.continuous hp).comp (m.continuous_eval ..)
      measurable := fun p => (hd.measurable p).comp (m.continuous_eval ..).measurable }
  measure {R S} _ _ {P Q m G} _ _ {d} hm hd := by
    classical
    funext p
    unfold PrimeMotion.measure
    change (if p ∈ d.retained then _ else _) = _
    split_ifs with hp
    · have mp := (e _ hm.strong (hm.eq hp)).mp
      change mapOrZero (d.h p ∘ m.eval (P.place p) (Q.place p)) (Q.place p).law = _
      rw [mapOrZero_eq_map ((hd.measurable p).comp mp.measurable).aemeasurable,
        d.law_eq_map p (hd.measurable p).aemeasurable]
      calc
        _ = Measure.map (d.h p)
            (Measure.map (m.eval _ _) (Q.place p).law) :=
          (Measure.map_map (hd.measurable p) mp.measurable).symm
        _ = _ := by rw [mp.map_eq]
    · rfl

variable {G : Type} [MeasurableSpace G] {s : Sample P G}
variable [Ambient R] [Ambient S]

theorem sampleMeasure (e : EvalAssumption) (hm : m.Matches P Q s.uses) (hs : s.IsMeasurable)
    (scale : ℝ) : (s.extend m Q).law scale = s.law scale := by
  funext p
  unfold Sample.law Sample.extend
  dsimp only
  by_cases h : (s.sel p).Nonempty
  · have mp := (e _ hm.strong (hm.eq (show p ∈ s.uses from h))).mp
    have rp := mp.restrict_preimage (hs.measurable_sel p)
    erw [mapOrZero_eq_map ((hs.measurable_h p).comp rp.measurable).aemeasurable,
      mapOrZero_eq_map (hs.measurable_h p).aemeasurable,
      ← Measure.map_map (hs.measurable_h p) rp.measurable, rp.map_eq]; rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp [mapOrZero_eq_map aemeasurable_zero_measure]

theorem sampleHorizon [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [BorelSpace G]
    (e : EvalAssumption) (hm : m.Matches P Q s.uses) {scale : ℝ}
    (hs : s.IsHorizon scale) : (s.extend m Q).IsHorizon scale where
  measurable_h p := (hs.measurable_h p).comp (m.continuous_eval ..).measurable
  measurable_sel p := (hs.measurable_sel p).preimage (m.continuous_eval ..).measurable
  pos := hs.pos
  horizon := by rw [sampleMeasure e hm hs.toIsMeasurable]; exact hs.horizon

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

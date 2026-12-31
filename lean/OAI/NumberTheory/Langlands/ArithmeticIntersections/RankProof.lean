module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RankAnalytic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ActualAlignment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized

/-!
# Paying for single-slot charges

On any retained evaluation with positive duration D giving
alignment, the specialized image lies in the requested slot, up
to evaluated gap zero, through that duration. The specialization
loss is thus maximal. By monotonicity and averaging, the global
excess per prime pays for the mean duration.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith

namespace Tape.Label

open _root_.MeasureTheory
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable [LengthComplete R.G] [EvalRank]

lemma PrePhase.local_payment (h : l.PrePhase m) {p} (hp : p ∈ m.retained)
    {w} (hw : 0 ≤ w) {B : Box L} {F Q : Profile G}
    (D : G → ℝ) (cts : Continuous D)
    (ax : ∀ e, 0 < D (m.h p e) → Aligned p (m.alpha p e) (B.band.lower * D (m.h p e)) F Q) :
    ∃ a b, B.band.lower * gap ((t.evG B w).push (l.kernel w F)) (l.slotK B w Q) *
      (∫ g, D g ∂m.measure p) ≤
      (P.spec p).excessMap a b (t.T w) (t.S B w) (t.ev B w) (l.kernel w F) (l.slotK B w Q) := by
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image cts.continuousOn
  have atp : l.ValidAt p (m.h p) := ⟨h.tape,h.label,h.subset hp,h.localAt hp⟩
  have := h.motion.places.spec hp
  refine ⟨-(B.band.lower*b),0,?_⟩
  have mo : (∫ g, D g ∂m.measure p) = ∫ e, D (m.h p e) ∂P.law p := by
    rw [m.measure_of_mem hp, m.law_eq_map p (h.motion.measurable p).aemeasurable]
    exact integral_map (h.motion.measurable p).aemeasurable cts.aestronglyMeasurable
  rw [mo,←integral_const_mul, ← Place.Eval.integral_lossMap]
  refine integral_mono ?_ ?_ ?_
  · exact (continuous_const.mul (cts.comp (h.motion.continuous hp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (Place.Eval.continuous_lossMap ..).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro e
  rcases le_or_gt (D (m.h p e)) 0 with sm|pos
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg B.band.lower_pos.le (gap_nonneg ..)) sm).trans (e.lossMap_nonneg ..)
  let d := B.band.lower * D (m.h p e)
  have le : -(B.band.lower*b) ≤ -d :=
    neg_le_neg (mul_le_mul_of_nonneg_left (hb ⟨_,mem_univ _,rfl⟩) B.band.lower_pos.le)
  refine le_trans ?_ (e.lossMap_mono _ _ _ _ _ _ _ _ le)
  have dp : 0 < d := mul_pos B.band.lower_pos pos
  rw [Place.Eval.lossMap, width,zero_sub,neg_neg,max_eq_left dp.le,
    e.gap_gc (P.isLocal ..) (P.isLocal ..),mul_right_comm B.band.lower]
  refine le_sub_iff_add_le.mpr (add_le_of_nonpos_right ?_)
  refine (e.gap_mono (P.isLocal ..) le_rfl (atp.actual_le hw _ _ Q B)).trans_eq ?_
  apply atp.sp_actual_aligned e hw 1
  rw [zero_sub,neg_neg,zpow_one]
  exact ax e pos

lemma PrePhase.singleCharge [HaveTapeDepth] [R.Excess] (h : l.PrePhase m) :
    l.SingleCharge m := by
  classical
  intro w hw F reg
  refine ⟨-((t.T w).d (l.kernel w F)).toReal, ?_⟩
  intro B K U c Q sep k q hq wide s D ct align ε he pay
  let t' := s.filter (· ∈ m.retained)
  have sub : ↑t' ⊆ t.uses := fun p hp => h.subset (Finset.mem_filter.mp hp).2
  refine sep.charge h.label h.tape k hq wide reg sub
    (fun p => ∫ g, D p g ∂m.measure p) ?_ he ?_
  · intro p hp
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
    exact h.local_payment b hw _ (ct p) (align _ a b)
  · refine pay.trans_eq (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro p hp n
    rw [m.measure_of_notMem (fun mem => n (Finset.mem_filter.mpr ⟨hp,mem⟩)),
      integral_zero_measure]

end Tape.Label

public theorem tapeRankProof [HaveTapeDepth] [EvalRank]
    [∀ R : Arith, R.Excess] : HaveTapeRank where
  result h := Tape.Label.fromCharge h h.singleCharge

end OAI.NumberTheory.Langlands.ArithmeticIntersections

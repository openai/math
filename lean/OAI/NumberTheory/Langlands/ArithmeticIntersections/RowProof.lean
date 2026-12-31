module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Grade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-! The row theorem. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable {cap f g : Profile G} {w D a b c : ℝ}

private lemma rowProof [LengthComplete R.G] [EvalRank] [HaveTapeDepth]
    (v : l.ValidAt p h) : l.Row p h where
  broad cap := by
    obtain ⟨D,pos,ev⟩ := v.reservoir cap
    refine ⟨D,pos,?_⟩
    filter_upwards [ev] with w hw e a b ab f g le le' pay
    exact (hw e).contact_result ab (sup_le le le') pay
  project e _ _ _ _ hw ac cb _ hj f g u pay := by
    refine le_antisymm ?_ (e.gap_nonneg (Place.isLocal_reduce ..) ..)
    refine ((v.testTrack e).suffix_bound hw ac rfl rfl (f ⊔ g) u).trans ?_
    exact gap_nonpos.mpr ((v.testTrack e).project_le (sub_nonneg.mpr cb) hj f g u pay)
  pair e _ _ _ hw _ _ _ hj band long ep := (v.testTrack e).pair_bound hw hj band long ep

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem tapeRowProof [Arith.EvalRank] [HaveTapeDepth] : HaveTapeRow where
  result := fun v => Tape.Label.rowProof v
  grade := fun ht _ hp => Tape.gradeProof ht hp

end OAI.NumberTheory.Langlands.ArithmeticIntersections

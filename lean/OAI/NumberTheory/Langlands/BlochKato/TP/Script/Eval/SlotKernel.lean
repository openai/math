module

public import OAI.NumberTheory.Langlands.Prices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve
open scoped Ac
open Filter Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {l : t.Label G} {m : PrimeMotion P G}

open Arith

variable [SetupPricesAPI] (hl : l.RunSetup m)
  {f : Profile G} {w : ℝ}
include hl

lemma slot_ker (hf : l.SlotOK w f) (hw : 0 ≤ w) :
    ((t.T w).map (l.slots.slot w f) (l.eval w f)).ker = l.kernel w f := by
  let := hl.ambient
  rw [← Bundle.fiber_ker, hl.prices.slots.valid.eval_ker hf hw]
  exact (hf.regular.kernel_rat hl.label hl.tape hw).isSat.1

lemma slot_epic (hf : l.SlotOK w f) (hw : f.mass < w) :
    ((t.T w).map (l.slots.slot w f) (l.eval w f)).Epic :=
  Bundle.epic_map _ _ (hl.prices.slots.valid.eval_epic hf hw)


end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

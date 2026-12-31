module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wide

/-!
# Epoch wire from a tape

The epoch-wire criterion (`Wide`) holds on any reversal, with *unchanged*
return labels. Slot cuts are exactly the reversed tape kernels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace Tape.Label
variable (l : t.Label G) (r : Reversal R S) (w : ℝ)

/-- Dual carrier and duals of kernel quotients as slots. -/
def wire : EpochWire S G where
  bundle := r.bundle (t.T w)
  slot f := r.cut (l.kernel w f)

lemma wire_bundle : (l.wire r w).bundle = r.bundle (t.T w) := rfl
lemma wire_slot (f) : (l.wire r w).slot f = r.cut (l.kernel w f) := rfl
lemma wire_rank : (l.wire r w).bundle.rank = (t.T w).rank := r.rank_bundle _

end Tape.Label

class HaveTapeWire : Prop where
  result {R S : Arith} [LengthComplete R.G]
      {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {m : PrimeMotion P G} {m' : PrimeMotion Q G} {r : Reversal R S}
      (h : l.Phase m) (hr : m'.ReverseOf m r) (hm' : m'.Valid) {w : ℝ} (hw : 0 < w) :
    (l.wire r w).Wide m' w

lemma Tape.Label.Phase.wide [HaveTapeWire]
    [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {m : PrimeMotion P G} {m' : PrimeMotion Q G} {r : Reversal R S}
    (h : l.Phase m) (hr : m'.ReverseOf m r) (hm' : m'.Valid) {w : ℝ} (hw : 0 < w) :
    (l.wire r w).Wide m' w :=
  HaveTapeWire.result h hr hm' hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections

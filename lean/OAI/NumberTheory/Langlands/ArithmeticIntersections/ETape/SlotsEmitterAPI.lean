module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Emitter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid

/-!
# Emitter tape health on slots

Two statements. Basic validity includes MDS and aperture shifts; richness
upgrades to exact local MDS for a pair fitting tape width.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open GaloisReciprocity.Fwd

class SlotValidAPI : Prop where
  valid {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    (h : t.Valid) {w : ℝ} (hw : 0 < w) (U : Set Nat.Primes) :
    (t.slotScalar w).Valid P U

class SlotRichAPI : Prop extends SlotValidAPI where
  rich {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    (h : t.Valid) {w : ℝ} (hw : 0 < w) (U : Set Nat.Primes) :
    (t.slotScalar w).Rich P U

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

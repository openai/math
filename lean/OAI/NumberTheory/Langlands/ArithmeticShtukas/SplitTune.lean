module

public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires

/-!
# Splitting between tapes in opposite orientations

`SlotPair` encodes pairs of slots in the **opposite** orientation (emitter)
with strong clearance between fat and thin at low widths. `Tunes` is a
separation property with respect to ordinary (AJ) tapes. This is helpful for
changing orientations in the disk interpolation argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections
open scoped Ac

/-- `Hear c x y` will be used for pairs of (fat,thin) slots with margin `c`. -/
abbrev SlotPair (B : Base) [B.R.NeutralTensor] :=
  ℝ → ∀ {Z}, B.R.wires.pred Z → B.R.wires.pred Z → Prop

variable {B : Base} [B.R.NeutralTensor]

/-- Meet specializes exactly at every prime place. -/
def CleanMeet {Z} (x y : B.R.wires.pred Z) : Prop :=
  ∀ p a b, a ≤ b →
    let f := B.P.sp p a b (B.R.ofN Z)
    f (x ⊓ y) = f x ⊓ f y

/-- Clear enclosure G contains `x × fat` and looks like `y` on thin.
The thin meet has no loss on reduction. -/
def SplitTune (H : SlotPair B) (c : ℝ) {X} (x y : B.R.wires.pred X) : Prop :=
  let T := B.R.wires.ten
  ∀ ε > (0 : ℝ), ∃ (Z : B.R.N) (fat thin : B.R.wires.pred Z),
    H c fat thin ∧ 0 < rk thin ∧
    ∃ G : B.R.wires.pred (X ⊗ₒ Z), B.R.wireDeg G = 0 ∧
      T.rect x fat ≤ G ∧
      CleanMeet G (T.lcyl X thin) ∧
      dist (G ⊓ T.lcyl X thin) (T.rect y thin) ≤ ε * rk thin

/-- Pair family makes sharp crossings available on the other tape,
by providing clear separators. -/
def Tunes (H : SlotPair B) (T : Tape B.P (1/50)) : Prop :=
  ∀ (i j : Box (1/50)), i.band = j.band → ∀ c : ℝ, 0 < c →
    c < (i.age - j.age) * i.band.lower →
    ∀ w : ℝ, i.mass < w → ∀ h : (T.T w).Neutral,
      SplitTune H c (X := h.inN) (T.evG i w).ker (T.evG j w).ker

end OAI.NumberTheory.Langlands.ArithmeticShtukas

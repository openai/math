module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy Filter

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- Increasing chain of stages with a family of "named" terms. -/
structure Path where
  stage : ℕ → O.Stage
  mono : Monotone stage
  Named : O.Term → Prop
  r : O.Term → ℝ
  d : O.Term → Form v
  named_bot : Named ⊥
  named_top : Named ⊤
  named_piece S : Named (O.piece S)
  named_inf {U V} : Named U → Named V → Named (U ⊓ V)
  named_sup {U V} : Named U → Named V → Named (U ⊔ V)
  realize {U} : Named U → ∀ᶠ n in atTop,
    O.Fresh (stage n) U ∧ O.r (stage n) U = r U ∧ O.d (stage n) U = d U

namespace Path

variable {O} (P : O.Path)

/-- Reflection of finite tuples of bounded-degree terms. -/
def Reflects : Prop :=
  ∀ (l : ℕ) ⦃k : ℕ⦄ (F : Fin k → O.Term), (∀ j, P.Named (F j)) →
  ∀ (C : ℝ) ⦃ε : ℝ⦄, 0 < ε →
  ∀ᶠ n in atTop, ∀ i, P.stage n ≤ i →
  ∀ V : Fin l → O.Term, (∀ j, O.Fresh i (V j)) → (∀ j, ‖O.d i (V j)‖ ≤ C) →
  ∃ W : Fin l → O.Term, (∀ j, P.Named (W j)) ∧
    (∀ j, |P.r (W j) - O.r i (V j)| < ε) ∧
    (∀ j, ‖P.d (W j) - O.d i (V j)‖ < ε) ∧
    (∀ j b, |P.r (W j ⊓ W b) - O.r i (V j ⊓ V b)| < ε) ∧
    (∀ j a, |P.r (W j ⊓ F a) - O.r i (V j ⊓ F a)| < ε)

/-- Reflection for improving an objective on an interval. No degree bound,
but only specified probes. -/
def Sees (X : Form v) : Prop :=
  ∀ ⦃U V⦄, P.Named U → P.Named V →
  ∀ (t a : ℝ) ⦃ε : ℝ⦄, 0 < ε →
  ∀ᶠ n in atTop, ∀ i, P.stage n ≤ i →
  ∀ W, O.Fresh i W → U ≤ W → W ≤ V → a < X.dot (O.d i W) - t * O.r i W →
  ∃ W', P.Named W' ∧ U ≤ W' ∧ W' ≤ V ∧ a - ε < X.dot (P.d W') - t * P.r W'

theorem fresh {U} (h : P.Named U) :
    ∀ᶠ n in atTop, O.Fresh (P.stage n) U :=
  (P.realize h).mono (fun _ => And.left)

end Path

/-- Availability of generic paths. -/
def HasPaths : Prop :=
  ∀ (i : O.Stage) (s : Set O.Term), s.Countable → (∀ x ∈ s, O.Fresh i x) →
  ∀ Z : Set (Form v), Z.Countable →
    ∃ P : O.Path, P.stage 0 = i ∧ (∀ x ∈ s, P.Named x) ∧
      P.Reflects ∧ ∀ X ∈ Z, P.Sees X

end OAI.NumberTheory.BSD.RADCOM.Orchard

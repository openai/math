module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.CoreCrop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror

/-!
# Restriction theorem specification

Paper one `fixed:restriction`. Takes a valid base (prescribed arithmetic)
and a narrow screen (ordinary payload). The tape slots are in
`P.machine`. This is the machine before the price upgrade too;
the slot formulas on revenues and all widths are given separately
after upgrade.

The target is literally a trimmed ultrapower of the prescription.
The positive ratio is arbitrary; take it to be `1 / m.r (T.K k)` to
get rank `W.w`.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Geometry.Langlands

open Arith

def LiteralPower {B D : Base} (r : Base.Relay dockU (fun _ => B) D) : Prop :=
  ∃ L, ∃ s : Map D.R L, ∃ p : ALim dockU (fun _ => B.R) s, r.p = p.pass

def FixedStatement [HaveSun] [Fire] [RecognitionAPI.{0}] : Prop :=
  ∀ B : Base, ∀ [B.Valid],
    ∃ D : Base, ∃ _ : D.R.Full, ∃ r : Base.Relay dockU (fun _ => B) D,
      LiteralPower r ∧ D.R.Trimmed ∧
      ∀ {o : OrdFrame} {T C} {N : Sky o.kit B.R}
        [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good]
        (k : ℕ) (m : o.Axes) (W : o.Width), 0 < m.ρ → 0 < W.w →
        ∀ ratio : ℝ, 0 < ratio → ∃ A : Register P G r k m W, A.Valid ratio

def FixedTheorem : Prop :=
  ∃ _ : HaveSun, ∃ _ : Fire, ∃ _ : RecognitionAPI.{0}, FixedStatement

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

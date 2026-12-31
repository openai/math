module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Clear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Ready

/-! # Focus at precise pure labels -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

open ArithmeticGeometry.Langlands
open Outboard OrdFrame

variable [Fire] {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] {P : Plate N T C}
  {n : ℕ} (m : o.Axes) (v : FinPlace (T.K n))
local notation "K" => T.K n

abbrev above : AbovePrime K v.p := ⟨v,rfl⟩
abbrev header (p : Piece K) := bar (views T n _ (above v)) p.f

lemma Ready.board_image (r : P.Ready) (p : Piece K) (U : o.Width) (a b : ℝ) :
    (r.board n m).image p U v a b =
      (P.console.disk (above v)).entry (header v p) m U a b :=
  rfl

variable [N.Grouped]

lemma diskWorks (P : Plate N T C) (p : Piece K) :
    (P.console.disk (above v)).Works (header v p) :=
  ⟨P.run trivial _,bar_good p.step⟩

variable [BoxBranchAPI]

lemma Ready.focus (r : P.Ready) {a b : ℝ} (hab : a ≤ b) {p : Piece K} {U : o.Width}
    (h : (header v p).Exact U (b-a)) :
    (r.board n m).Focus v a b p U :=
  fun W => (diskWorks v P p).send m W h hab

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

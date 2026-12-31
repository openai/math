module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationFixed

/-! # Common paired-pass synthesis target -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Geometry.Langlands
open Arith

variable [HaveSun] [Fire] [RecognitionAPI.{0}]
  {B : Base} [B.Valid]
  {o : OrdFrame} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [N.Good] (P : Plate N T C) (G : GLift N)

structure Mount (k : ℕ) (m : o.Axes) (W : o.Width) (ratio : ℝ) : Prop where
  scalar (D : Base) [D.R.Full] (r : Base.Relay dockU (fun _ => B) D) [r.p.T.IsDense] :
    ∃ A : Register P G r k m W, A.Valid ratio
  survey {g} (S : Survey P.machine (T.K k) m W g) (hs : S.Valid) :
    ∃ X Q, P.machine.Return B k m W ratio X Q ∧ ∀ f, S.Tested f → ∃ y, Q.rel f y

class MountAPI : Prop where
  mount [HaveSun] [Fire] [RecognitionAPI.{0}] {B : Base} [B.Valid]
      {o : OrdFrame} {T C} {N : Sky o.kit B.R}
      [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good]
      (k : ℕ) {m : o.Axes} {W : o.Width} {ratio : ℝ} :
    0 < m.ρ → 0 < W.w → 0 < ratio → Mount P G k m W ratio

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

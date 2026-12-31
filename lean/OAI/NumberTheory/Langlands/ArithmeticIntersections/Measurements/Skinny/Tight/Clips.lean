module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Tight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Pile

/-!
# Tightness through stamping and shifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open Clips

variable {C : Ac.{0}} [Tensor C] {S : FullSub C} [S.MulClosed] [S.UnitClosed]
  {A B : Bank} {r : A.pos → ℝ} {t : B.pos → ℝ} {L : Type}

theorem Tight.stamped {x y} {f : L → Mor (A.shape.eval x) (B.shape.eval y)}
    (a : Mask A x) (b : Mask B y)
    (h : ∀ i, Tight S (A.ports x r) (B.ports y t) (f i)) (i) :
    Tight S (A.ports x r) (B.ports y t) (stamp a b f i) :=
  let g := h i.2.1
  (Tight.shape _ g.source g.source).seq (g.seq (.shape _ g.target g.target))

theorem Tight.shifted {x y} {P R : Piles A x} {Q T : Piles B y}
    (hr : (R.ports r).Good S.mem) (ht : (T.ports t).Good S.mem)
    {f : L → Mor P.obj Q.obj} {i} (h : Tight S (P.ports r) (Q.ports t) (f i)) :
    Tight S (R.ports r) (T.ports t) (switch P Q R T f i) := by
  exact (show Tight S (R.ports r) (P.ports r) (P.iso R).inv from
    .shape _ hr h.source).seq (h.seq (show Tight S (Q.ports t) (T.ports t) (Q.iso T).hom from
      .shape _ h.target ht))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

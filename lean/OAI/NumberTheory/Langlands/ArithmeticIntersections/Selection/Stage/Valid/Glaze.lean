module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Bisque
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Celadon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Brush
import OAI.NumberTheory.Langlands.ProxReplication
import OAI.NumberTheory.Langlands.Score2.Gaussian

/-! # Generic flag laws of the selected prints -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

open ProbabilityTheory
variable {A : Lab K}

theorem pairLaw (t : Time) (x y : State h.draft.sky.gen A) :
    GaussianPair ((h.draft.lift.flag t x).toScore.pairLaw (h.draft.lift.flag t y))
      (t.val * dist x 0 ^ 2) (t.val * dist y 0 ^ 2) (t.val * pairing x y) := by
  have hx := h.repGen t x
  have hy := h.repGen t y
  have hg := hx.isGaussian_pairLaw hy Stock.generic (n := 0) ((S.regs _).dim _)
  have hc := Score2.gaussianPair hg (hx.mean_toScore 0) (hy.mean_toScore 0)
  rw [Time.dyadic, ← Row.toScore_zero,Row.dist_toScore,Row.dist_toScore,
    Row.pairing_toScore,(S.regs t).dim,Real.sqrt_one,one_mul,one_mul,one_mul,
    Print.pairing_map,Print.norm_sq,Print.norm_sq] at hc
  exact hc

theorem level [Ambient B.R] (t : Time) (x : State h.draft.sky.gen A) (s : ℝ) :
    -(h.draft.lift.row t A).bdl.d ((h.draft.lift.flag t x).ge s) =
      ↑(gaussianPDFReal 0 (t.val * dist x 0 ^ 2).toNNReal s) * (↑t.val * h.draft.sky.height x) := by
  have hn (n : ℕ) := (S.regs (t.dyadic n)).neutral A
  have G := Stock.theory (R := B.R) Empty.elim (fun i => i.elim)
  have hi (n) := G.height_act (G.neutral_mul (hn _) (hn _)) (hn _) (S.link A t n)
  have he := (h.repGen t x).threshold Stock.generic hn hi (n := 0) ((S.regs _).dim _) s
  rw [Time.dyadic,Print.norm_sq,h.height] at he
  exact he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid

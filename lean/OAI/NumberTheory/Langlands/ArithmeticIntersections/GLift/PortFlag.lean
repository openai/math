module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag

/-! # Port actions on arithmetic Gaussian flags -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith GaloisReciprocity

variable {R : Arith} [HaveSys] [LengthComplete R.G] {N : Sky finiteKit R}
    (G : GLift N) (t : PosReal) {A B : Alphabet}

theorem flag_push (e : A.Gate B) (x : State N.gen A) :
    G.flag t (push e x) = ((G.regs t).passHom e.port).mapScore2 (G.flag t x) := by
  unfold flag
  apply Score2.toScore_injective
  rw [(G.gen t).map_push, Row.toScore_act]
  exact Score.ext <| funext fun s => ((G.regs t).pass_gate e ((G.flag t x).ge s)).symm

theorem flag_tens (x : State N.gen A) (y : State N.gen B) :
    G.flag t (x ⊗ₑ y) =
      ((G.regs t).passHom (.left A B)).mapScore2 (G.flag t x) +
      ((G.regs t).passHom (.right A B)).mapScore2 (G.flag t y) := by
  apply Score2.toScore_injective
  rw [flag, (G.gen t).map_tens, Row.toScore_act, Row.toScore_mul, Score2.toScore_add]
  let f := ((G.regs t).mulIso A B).bdlGen.rankHom
  let X := G.flag t x
  let Y := G.flag t y
  change f.mapScore (X.toScore.tensor Y.toScore) = _
  rw [Score.tensor_def, RankHom.mapScore_add]
  refine congrArg₂ (· + ·) (Score.ext <| funext fun s => ?_) (Score.ext <| funext fun s => ?_)
  · have h := (G.regs t).pass_left B (X.ge s)
    rw [Sb.tensor_top] at h
    exact h.symm
  · have h := (G.regs t).pass_right A (Y.ge s)
    rw [Sb.top_tensor] at h
    exact h.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

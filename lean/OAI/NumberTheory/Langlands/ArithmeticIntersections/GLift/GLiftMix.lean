module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.LMS.GaussMix

/-!
# Dyadic mixture for arithmetic Gaussian lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith Selection

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
  (G : GLift N) [G.Sound]

theorem mixes (conv : LMS.ConvolutionAPI.{0}) (t : Time) (A : Lab K) (k : ℕ) :
    LMS.DyadicMix t.val (fun x : State N.gen A => G.gen t x) k := by
  induction k generalizing t with
  | zero =>
    refine LMS.DyadicMix.at_zero.mpr ⟨(G.gen t).dist_sq, fun x => ?_⟩
    rw [LMS.IsGauss₀, ← (G.gen t).map_zero, G.genLaw, (G.gen t).dist_sq, dist_comm]
  | succ k ih =>
    exact LMS.DyadicMix.square ((conv _).mpr inferInstance) (ih t.half) _
      (G.squareIso t A) (G.squareGen t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

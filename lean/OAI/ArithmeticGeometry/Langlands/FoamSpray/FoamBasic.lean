module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.Spray
public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.ScoreTensorSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Foam

Property of scores on a time-1 register inside a wire system:
* centered Gaussian;
* infinitely divisible along the specified dyadic squarings;
* thermally split.

Supports joint laws in any compatible specialization. The splitting
is expressed by countably many incidences involving actual projections in
the base measured category.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FoamSpray

open NumberTheory.Langlands

open scoped Ac SG
open ProbabilityTheory

variable {Γ : SG} {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  (F : FoamSpray Γ C) (S : WireSys C) [S.Complete] {A : Γ}

/-- Thermal splitting, by projector tests. -/
def Split (x : Score2 (S.pred (F.rep 0 A))) : Prop :=
  ∀ q r : ℚ, S.map ((F.therm.m A).proj (Set.Ici (q:ℝ))) (x.ge r) ≤ x.ge r

variable [S.Independent]

def Square (x : ∀ n, Score2 (S.pred (F.rep n A))) : Prop :=
  ∀ n, (S.rankIso ((F.square n).app A)).mapScore2
    ((S.pair _ _).tensor2 (x (n+1)) (x (n+1))) = x n

structure Foam (x : Score2 (S.pred (F.rep 0 A))) : Prop where
  roots : ∃ y, y 0 = x ∧ F.Square S y
  gauss : x.law = gaussianReal 0 (dist x 0 ^ 2).toNNReal
  split : F.Split S x

end OAI.ArithmeticGeometry.Langlands.FoamSpray

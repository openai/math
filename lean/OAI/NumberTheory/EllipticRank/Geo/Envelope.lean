module

public import OAI.NumberTheory.EllipticRank.Housing.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

def envelope (q : ℕ) (L : ℝ) : Housing.Env where
  d := q ^ 200
  s := Real.exp (- (q : ℝ)^40)
  zmin := Real.exp L
  M := Real.exp (L^20)
  eps := Real.exp (-L^30)

end OAI.NumberTheory.EllipticRank.Geo

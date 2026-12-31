module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.UniformSeed.OfScalarSeed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.Transverse.Echo.StairConclusion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Transverse

theorem power_of_echo [NeutralEchoAPI] [ApproxAPI] : PowerAPI where
  tails R := (NeutralEchoAPI.echo R).some.tails (weighting_len _)
  strong R := (NeutralEchoAPI.echo R).some.strong (weighting_len _) AllLengths.exists_len


theorem provision_of_seed [ScalarSeed.Results.{0}] (n : Separation.NormalAPI.{0}) :
    ProvisionAPI where
  supply := by
    obtain ⟨B,h⟩ := (ScalarSeed.Results.seed n.1).seedBounded
    refine ⟨B,fun R _ => h R.N ?_⟩
    obtain ⟨_,h⟩ := Rich.sep (R := R)
    exact h.separating

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

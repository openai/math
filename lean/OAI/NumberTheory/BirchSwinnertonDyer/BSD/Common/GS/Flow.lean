module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
public import Mathlib.Topology.IsLocalHomeomorph
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FlowImpl

/-!
# Existence and uniqueness of the exponential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open scoped Analytic

variable {K : Type} [RCLike K] (G : GS K) [G.IsSmooth]

theorem isExp_exp : G.IsExp G.exp := by
  exact Impl.isExp_exp G

theorem eq_exp_of_hasVelocity (c : ℝ →+ G.pt (.id K)) (v : G.Lie)
    (h : G.HasVelocity c v) (t : ℝ) :
    c t = G.exp (t • v) := by
  exact Impl.eq_exp_of_hasVelocity G c v h t

theorem isLocalHomeomorph_exp : IsLocalHomeomorph G.exp := by
  exact Impl.isLocalHomeomorph_exp G

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

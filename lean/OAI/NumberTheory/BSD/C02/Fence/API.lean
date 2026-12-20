module
public import OAI.NumberTheory.BSD.C02.Fence.Defs
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C02.Boreal.GaussianLift
public import OAI.NumberTheory.BSD.C02.Launch.Defs
public import OAI.NumberTheory.BSD.Cat.Opp.Stage
public import OAI.NumberTheory.BSD.C05.Sep.Tests
public import OAI.NumberTheory.BSD.C14.Signed.Binary
public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor

/-!
# Realization of separating and binary flags
-/

@[expose] public section

open OAI.NumberTheory.HeckeWeil Ent G

namespace OAI.NumberTheory.BSD.C02.Fence

/-- Given the Gaussian entropy lift and separating flags, realize
the categorical separation tests and binary permutation structure
in a launch on the reversed metric system. -/
class API : Prop where
  deliver {s : C02.Scale} {P : Type} {ν : P → ℝ} {M : Sys s.ent ν}
      {S : Stage ν} [Windowed S.toBare]
      {D : Sep.Schedule} {Λ : ℝ} {A : AC} [A.Tensor] [A.Ntensor] [A.G.Rational] [A.N.Rational]
      (sep : MSeparates D S) (lift : GaussianLift M S) (L : Launch S.rev Λ A) :
    Sep.Good A.N D ∧ Nonempty (Binary A.N)

end OAI.NumberTheory.BSD.C02.Fence

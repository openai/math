module
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC

/-- Convolution compatibility (ordinary). -/
class Conv (A : AC) [A.Tensor] : Prop where
  convolution (B C : A.Bundle) : (B ⊗ᵦ C).law = B.law * C.law

/-- Convolution compatibility with finite penalties. -/
class Tilted (A : AC) [A.Tensor] : Prop where
  convolution (B C : A.Bundle) (p : Penalty B.Cut) (q : Penalty C.Cut) :
    ((B ⊗ᵦ C).D.penalize (p.push (fun x => x ⊗ₛ ⊤) + q.push (fun y => ⊤ ⊗ₛ y))).law =
      (B.D.penalize p).law * (C.D.penalize q).law

class Ambient (A : AC) [A.Tensor] : Prop extends A.TorsionComplete, A.Tilted

variable {A : AC} [A.Tensor]

theorem Bundle.law_tens [A.Conv] (B C : A.Bundle) :
    (B ⊗ᵦ C).law = B.law * C.law :=
  Conv.convolution B C

instance [A.Tilted] : A.Conv where
  convolution B C := by simpa using Tilted.convolution B C 0 0

end OAI.NumberTheory.BSD.AC

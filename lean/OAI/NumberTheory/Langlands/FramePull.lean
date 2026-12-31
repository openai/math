module

public import OAI.NumberTheory.Langlands.FramesAPI
public import OAI.NumberTheory.Langlands.ED.Framed.Pull

/-!
# Frame evaluation: compatibility with pullback
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ED FundamentalCurve.Forms
open scoped Matrix

variable [Division] [Division.Laws]

class FundamentalCurve.Forms.Points.FramePull (k : Type) [Field k] [Algebra K0 k] [Points k]
    [Points.FramesAPI k] : Prop where
  pull {d e R : Type} [Fintype d] [Fintype e] [CommRing R] [Algebra k R]
    (p : Framed k d R) (T : Matrix e d GaussRat) (x) :
    (p.pull T).phi x = p.phi (x ᵥ* T)

variable {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  [Points.FramePull k] {d e R : Type} [Fintype d] [Fintype e] [CommRing R] [Algebra k R]

theorem ED.Framed.phi_pull (p : Framed k d R) (T : Matrix e d GaussRat) (x) :
    (p.pull T).phi x = p.phi (x ᵥ* T) :=
  Points.FramePull.pull p T x

end OAI.NumberTheory.Langlands

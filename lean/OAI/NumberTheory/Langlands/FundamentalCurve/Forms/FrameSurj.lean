module

public import OAI.NumberTheory.Langlands.FramesAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.BasicCover

/-!
# Unary framed surjectivity — interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open ED Sites CategoryTheory

/-- Every Φ point comes from a frame at flat rings closed under positive
finite free extensions. -/
class Points.FrameSurj (k : Type) [Division] [Field k] [Algebra K0 k] [Points k]
    [Points.FramesAPI k] : Prop where
  exists_frame' {R : CommAlgCat.{0} k} (hr : IsFlatRing R)
      (hs : ∀ {S} (f : R ⟶ S), PositiveFree f.op → ∃ g, f ≫ g = 𝟙 _)
      (p : Phi R) :
    ∃ x : Framed k Unit R, x.phi 1 = p

variable {k : Type} [Division] [Field k] [Algebra K0 k] [Points k]
    [Points.FramesAPI k] [Points.FrameSurj k]

theorem Phi.exists_frame {R : CommAlgCat.{0} k} (hr : IsFlatRing R)
    (hs : ∀ {S} (f : R ⟶ S), PositiveFree f.op → ∃ g, f ≫ g = 𝟙 _) (p : Phi R) :
    ∃ x : Framed k Unit R, x.phi 1 = p :=
  Points.FrameSurj.exists_frame' hr hs p

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

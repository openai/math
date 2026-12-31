module

public import OAI.AlgebraicGeometry.Langlands.Berk.Curves
public import OAI.AlgebraicGeometry.Langlands.CFF.CurveFrames
public import OAI.AlgebraicGeometry.Langlands.CFF.Twist
public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI

/-! # Curve geometry API at locally finite residue field -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

class CurvesAPI : Prop where
  both : ∀ {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] [Algebra k K],
    Stability.Represents k K → CFF.LocalFinite p k → Curves K ∧ CFF.Frames k K

end OAI.AlgebraicGeometry.Langlands.Berk

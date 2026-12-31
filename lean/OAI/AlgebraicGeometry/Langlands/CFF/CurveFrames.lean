module

public import OAI.AlgebraicGeometry.Langlands.CFF.Frame
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs

/-! # Full constant curve frames -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k]
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]
  [Algebra k K]
  {F : Type} [Field F] [Algebra k F] [Curve k F]
  {S : Finset (Place k F)}

/-- A star realization with the open-length part in the analytic interior. -/
structure Frame.Full (Γ : Frame K S A) (R : Place k F → ℝ) : Prop where
  curve : Berk.IsCurve A
  star : Γ.star R = univ
  inside : Γ.inside R ⊆ Berk.inner K A
  lift : ∀ b : Branch K k F, b.InStar S R → ∃ z, Γ.branch z = b

variable (k K) in
class Frames : Prop where
  exists_full : ∀ {F : Type} [Field F] [Algebra k F] [Curve k F]
    {S : Finset (Place k F)} {R}, S.Nonempty → Strict K S R →
    ∃ (A : AffinoidAlg K) (Γ : Frame K S A), Γ.Full R

end OAI.AlgebraicGeometry.Langlands.CFF

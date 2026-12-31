module

public import OAI.AlgebraicGeometry.Langlands.Berk.ChartStudy
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs

/-! # Admissible charts for normal curves -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]
  [IsAlgClosed K]

variable (K) in
class Curves : Prop where
  chart : ∀ {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A] {x : Berk A}, IsCurve A → x ∈ inner K A →
    ∃ c : Chart K A, x ∈ c.e.target ∧ c.study.Admissible

theorem IsCurve.covered [Curves K] (h : IsCurve A) {x : Berk A} (hx : x ∈ inner K A) :
    Covered K x := by
  obtain ⟨c,hx,_⟩ := Curves.chart h hx
  exact ⟨c,hx⟩

end OAI.AlgebraicGeometry.Langlands.Berk

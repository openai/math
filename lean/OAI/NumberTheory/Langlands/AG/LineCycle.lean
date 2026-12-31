module

public import OAI.NumberTheory.Langlands.AG.LineCut
public import OAI.NumberTheory.Langlands.AG.Length

/-!
# Line Euler cuts: calibration by lengths
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Calibration of Euler cuts on cycles via a cokernel. -/
class LineCycleAPI : Prop where
  eCut_cycle {X : Space k} [QP X] {E : QC X} (he : E.HasRank 1) (s : E.Sec)
      {M N : QC X} {b : M.tensor E ⟶ N}
      {i : ℤ} (hm : M.CohOn (dimLE X i))
      (h : SEPair (s.right M) b) :
    Cy.eCut s (M.cycle i) = N.cycle (i-1)
  eCut_unit {X : Space k} [QP X] {E : QC X} (he : E.HasRank 1) (s : E.Sec)
      {N : QC X} {b : E ⟶ N} {i : ℤ} (hX : ∀ x : X.Pt, iDim x ≤ i)
      (h : SEPair s.hom b) :
    Cy.eCut s ((QC.unit X).cycle i) = N.cycle (i-1)
  point_quo {X : Space k} [QP X] {E : QC X} (he : E.HasRank 1)
      {s : E.Sec} {x : X.Pt} (h : x ∉ s.zeroSet) :
    ∃ (N : QC X) (b : (pointSheaf x).tensor E ⟶ N),
      SEPair (s.right (pointSheaf x)) b

export LineCycleAPI (eCut_cycle eCut_unit)

variable {k} [LineCycleAPI k] [GLengthAPI k] {X : Space k} [QP X] {E : QC X}

lemma eCut_point (he : E.HasRank 1) (s : E.Sec)
    {x : X.Pt} {N : QC X} {b : (pointSheaf x).tensor E ⟶ N}
    (h : SEPair (s.right (pointSheaf x)) b) :
    Cy.eCut s (Cy.gen x) = N.cycle (iDim x - 1) := by
  rw [← G.cycle_point rfl, G.cycle_cl (G.point_cohDim le_rfl)]
  exact eCut_cycle he s (G.point_cohDim le_rfl) h

lemma eCut_integral (he : E.HasRank 1) {s : E.Sec} {x : X.Pt}
    (h : x ∉ s.zeroSet) (y : X.Pt) :
    ∃ n : ℕ, Cy.eCut s (Cy.gen x) y = n := by
  obtain ⟨N,b,hb⟩ := LineCycleAPI.point_quo he h
  rw [eCut_point he s hb, QC.cycle]
  split
  · rw [Finsupp.ofSupportFinite_coe, QC.coeff]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

end OAI.NumberTheory.Langlands.AG

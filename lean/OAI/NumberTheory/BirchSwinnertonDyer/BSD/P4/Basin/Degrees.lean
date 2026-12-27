module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charges


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open Common
variable (B : Basin)

/-- Degree of the Bloch extension; written in terms of base, rank, and Gm. -/
def fee (A : AV ℚ) : ℝ := B.degree A.toGS + A.rank * B.degree (GS.Gm ℚ)

lemma degree_eq_of_geom {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
    (h : Y.GeomIsogenous Z) : B.degree Y = B.degree Z := by
  rw [degree, degree, B.lambda_eq_of_geom h]

lemma degree_prod (A A' : AV ℚ) :
    B.degree (A.prod A').toGS = B.degree A.toGS + B.degree A'.toGS := by
  unfold degree
  rw [B.lambda_prod, map_add]

lemma degree_pi {ι : Type} [Fintype ι] (A : ι → AV ℚ) :
    B.degree (AV.pi A).toGS = ∑ i, B.degree (A i).toGS := by
  unfold degree
  rw [B.lambda_pi, map_sum]

lemma degree_bloch (A : AV ℚ) [A.BlochSetup] :
    B.degree A.G = B.fee A := by
  unfold fee degree
  rw [B.lambda_bloch, map_add, map_nsmul, nsmul_eq_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

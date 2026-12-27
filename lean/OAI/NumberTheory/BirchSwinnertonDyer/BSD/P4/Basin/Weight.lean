module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Degrees


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open Common P5

local notation "Ω" => AlgebraicClosure ℚ
variable (B : Basin) {K : Type} [Field K] [NumberField K]

lemma geoWeight_degree : GeoWeight (fun A : AV ℚ => B.degree A.toGS) :=
  ⟨fun h => B.degree_eq_of_geom h, fun A => B.degree_pi A⟩

/-- Degree extended to AVs over ℚbar. -/
def δ : AV Ω → ℝ :=
  B.geoWeight_degree.extension.exists.choose

lemma overWeight_δ : OverWeight (fun A => B.degree A.toGS) B.δ :=
  B.geoWeight_degree.extension.exists.choose_spec

lemma δ_bc (A : AV K) (ι : K →+* Ω) :
    Module.finrank ℚ K * B.δ (A.bc ι) = B.degree (A.res ℚ).toGS :=
  B.overWeight_δ.bc A ι

lemma δ_bc_rat (A : AV ℚ) (ι : ℚ →+* Ω) :
    B.δ (A.bc ι) = B.degree A.toGS :=
  B.overWeight_δ.extends_rat A ι

lemma δ_galois (A : AV Ω) (σ : Ω →+* Ω) : B.δ (A.bc σ) = B.δ A :=
  B.overWeight_δ.gal A σ

lemma δ_eq_of_isogenous {A X : AV Ω} (h : A.toGS.Isogenous X.toGS) :
    B.δ A = B.δ X :=
  B.overWeight_δ.congr h.geom

lemma δ_pi {ι : Type} [Fintype ι] (A : ι → AV Ω) :
    B.δ (AV.pi A) = ∑ i, B.δ (A i) :=
  B.overWeight_δ.pi A

lemma δ_prod (A X : AV Ω) : B.δ (A.prod X) = B.δ A + B.δ X :=
  B.overWeight_δ.prod A X

lemma δ_zero (h : ∀ A : AV ℚ, B.degree A.toGS = 0) (A : AV Ω) : B.δ A = 0 := by
  have H : OverWeight (fun A => B.degree A.toGS) (fun _ => 0) :=
    ⟨⟨fun _ => rfl, fun _ => Finset.sum_const_zero.symm⟩, fun _ _ => rfl, fun _ _ => (h _).symm⟩
  exact congrFun (B.overWeight_δ.unique H) A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

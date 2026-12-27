module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

/-!
# Character twists of matrix representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open scoped Matrix Kronecker

variable {R S G H ι κ : Type} [CommRing R] [TopologicalSpace R] [ContinuousMul R]
  [CommRing S] [TopologicalSpace S] [ContinuousMul S] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (X : MatRep R G ι) (Y : MatRep R G κ)
  (χ : G →ₜ* R)

/-- Twist by a continuous character. -/
def twist : MatRep R G ι where
  act := {
    toFun g := χ g • X.act g
    map_one' := by rw [map_one, map_one, one_smul]
    map_mul' _ _ := by rw [map_mul, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  continuous_act := χ.continuous.smul X.continuous_act

lemma twist_act (g : G) : (X.twist χ).act g = χ g • X.act g := rfl

lemma res_twist (ρ : H →ₜ* G) : (X.twist χ).res ρ = (X.res ρ).twist (χ.comp ρ) := rfl

lemma map_twist (φ : R →+* S) (hφ : Continuous φ) :
    (X.twist χ).map φ hφ = (X.map φ hφ).twist
      ((⟨φ.toMonoidHom, hφ⟩ : R →ₜ* S).comp χ) :=
  ext fun _ => Matrix.ext fun _ _ => map_mul φ _ _

variable {X Y} in
lemma IsEquivariant.twist {A : Matrix κ ι R} (h : X.IsEquivariant Y A) :
    (X.twist χ).IsEquivariant (Y.twist χ) A := fun _ => by
  rw [twist_act, twist_act, Matrix.smul_mul, h, Matrix.mul_smul]

lemma twist_tensor : (X.twist χ).tensor Y = (X.tensor Y).twist χ :=
  ext fun _ => Matrix.smul_kronecker ..

lemma tensor_twist : X.tensor (Y.twist χ) = (X.tensor Y).twist χ :=
  ext fun _ => Matrix.kronecker_smul ..

lemma twist_dual_twist [ContinuousInv G] :
    (X.twist χ).dual.twist χ = X.dual := ext fun _ => by
  rw [twist_act, dual_act, dual_act, twist_act, Matrix.transpose_smul, smul_smul,
    ← map_mul, mul_inv_cancel, map_one, one_smul]

lemma twist_one : X.twist 1 = X := ext fun _ => one_smul _ _

lemma twist_mul (χ' : G →ₜ* R) : X.twist (χ * χ') = (X.twist χ').twist χ :=
  ext fun _ => (smul_smul ..).symm

variable (ι) in
/-- Isotypic representation by scalar matrices. A line if `ι` is a singleton. -/
def line : MatRep R G ι := (triv R G ι).twist χ

lemma line_act (g : G) : (line ι χ).act g = χ g • 1 := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

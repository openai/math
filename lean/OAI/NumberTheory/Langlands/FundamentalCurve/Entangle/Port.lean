module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Template

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


/-- Positions on the left and right. -/
abbrev PortHalf (I : Type) := Fin 2 × I

/-- Both signs. -/
abbrev Port (I : Type) := Signed (PortHalf I)

/-- Port wiring into a chart. -/
abbrev Wire (I ι : Type) := Fin 2 → Matrix ι (Port I) ℝ

variable {I ι j k : Type}

/-- Cost of the identity test on wiring positions. -/
def rawTrace [Fintype I] (W : Wire I ι) : Test ι :=
  ∑ b, ∑ i, probe b (fun t => W b t i)

lemma rawTrace_apply [Fintype I] (W : Wire I ι) (b) :
    rawTrace W b = W b * (W b)ᵀ := by
  rw [rawTrace,Finset.sum_apply,Finset.sum_eq_single b]
  · ext
    simp [probe,Matrix.mul_apply, Matrix.sum_apply, vecMulVec]
  · intro a _ hab
    simp [probe,Ne.symm hab]
  · simp

lemma rawTrace_eq [Fintype I] [DecidableEq I] (W : Wire I ι) :
    rawTrace W = substitute W 1 := by
  funext b
  simp [rawTrace_apply,substitute_apply]


/-- Bundle a pair of matrices indexed by final columns, acting on the
A port at sign 0 and both B ports equally. -/
structure Adapter (I j : Type) where
  A : Matrix (PortHalf I) j ℝ
  B : Matrix (PortHalf I) j ℝ

variable (D : Adapter I j)

/-- Lift to A or B position matrices. -/
def atPort (b : Fin 2) (C : Matrix k j ℝ) : Matrix (Signed k) j ℝ :=
  of fun p i => if b = 0 ∧ p.1 ≠ 0 then 0 else C p.2 i

@[simp] lemma atPort_A [Fintype j] (C : Matrix k j ℝ) (x) :
    atPort 0 C *ᵥ x = atSign 0 (C *ᵥ x) := by
  funext ⟨d,i⟩
  fin_cases d <;> simp [atPort,mulVec,dotProduct,atSign]

@[simp] lemma atPort_B [Fintype j] (C : Matrix k j ℝ) (x) :
    atPort 1 C *ᵥ x = diagVec (C *ᵥ x) := by
  funext ⟨d,i⟩
  simp [atPort,mulVec,dotProduct,diagVec]

lemma continuous_atPort (b : Fin 2) :
    Continuous (atPort b : Matrix k j ℝ → _) := by
  apply continuous_matrix
  intro p i
  by_cases h : b = 0 ∧ p.1 ≠ 0
  · simpa only [atPort, of_apply, ite_eq_left h] using continuous_const
  · simp only [atPort, of_apply, ite_eq_right h]
    fun_prop

namespace Adapter

/-- End-to-end matrix. -/
def map [Fintype I] (W : Wire I ι) (b : Fin 2) : Matrix ι j ℝ :=
  W b * atPort b (if b = 0 then D.A else D.B)

variable [Fintype I]

@[simp] lemma map_A [Fintype j] (W : Wire I ι) (x) :
    D.map W 0 *ᵥ x = W 0 *ᵥ atSign 0 (D.A *ᵥ x) := by
  rw [map, ← mulVec_mulVec]; simp

@[simp] lemma map_B [Fintype j] (W : Wire I ι) (x) :
    D.map W 1 *ᵥ x = W 1 *ᵥ diagVec (D.B *ᵥ x) := by
  rw [map, ← mulVec_mulVec]; simp

lemma continuous_map_B (A : Matrix (PortHalf I) j ℝ) (W : Wire I ι) :
    Continuous (fun B => (mk A B).map W) := by
  apply continuous_pi
  intro b
  unfold map
  by_cases h : b = 0
  · simp only [ite_eq_left h]; exact continuous_const
  · simp only [ite_eq_right h]; exact continuous_const.matrix_mul (continuous_atPort _)

end Adapter
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

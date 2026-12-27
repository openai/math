module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Toe
public import Mathlib.Data.Matrix.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.BigJet

/-!
# Jump equations in big jets

Real coefficient matrices and size convention for both the pointwise
comparison and the transport test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.Motion
open P3.Vol P3.Jensen

abbrev JetIx (l : ℕ) := Fin l × Bool

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {m n : Type*}

/-- Substitute center and radius then multiply jets. -/
def jetMatrix (a : Matrix m n (End (Formal.of W))) (c r : ℂ) (l : ℕ) :
    Matrix (m × JetIx l) (n × JetIx l) (End W) :=
  .of fun i j => bigJet (a i.1 j.1) c r l i.2 j.2

/-- Feed the real constant term. -/
def baseInc (l : ℕ) : Matrix (Unit × JetIx l) Unit (End W) :=
  .of fun i _ => if i.2.1.val = 0 ∧ i.2.2 = false then 1 else 0

def residual [DecidableEq m] (p : End W)
    (T : Matrix m m (End (Formal.of W))) (h : Matrix m Unit (End (Formal.of W)))
    (c r : ℂ) (l : ℕ) :
    Matrix (Unit ⊕ (m × JetIx l)) (Unit ⊕ (m × JetIx l)) (End W) :=
  .fromBlocks (1 - Matrix.of (fun _ _ => p)) 0
    (-(jetMatrix h c r l * baseInc l)) (1 - jetMatrix T c r l)

variable (c r : ℂ) (l : ℕ)

@[simp]
theorem jetMatrix_apply (a : Matrix m n (End (Formal.of W)))
    (i : m × JetIx l) (j : n × JetIx l) :
    jetMatrix a c r l i j = bigJet (a i.1 j.1) c r l i.2 j.2 := rfl

@[simp]
theorem jetMatrix_zero :
    jetMatrix (0 : Matrix m n (End (Formal.of W))) c r l = 0 :=
  Matrix.ext fun i j => Matrix.ext_iff.mpr (bigJet_zero (W:=W) c r l) i.2 j.2

end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer

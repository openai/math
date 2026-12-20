module
public import OAI.NumberTheory.BSD.C02.Tape.Table

/-!
# Row (or column) masks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Tbl

variable {s : Scale} {R : Type}

/-- Diagonal mask. -/
def diag (X : Coord s) (R : Type) [Zero R] [One R] (p : ∀ n, X n → Prop) : Tbl X X R :=
  open Classical in fun n ↦ Matrix.diagonal fun i ↦ if p n i then 1 else 0

variable {X Y : Coord s}

lemma diag_apply [Zero R] [One R] (p : ∀ n, X n → Prop) (n : ℕ+)
    [DecidableEq (X n)] [DecidablePred (p n)] :
    diag X R p n = Matrix.diagonal (fun i ↦ if p n i then 1 else 0) := by
  ext i j
  simp only [diag, Matrix.diagonal_apply]
  split_ifs <;> rfl

lemma diag_mul_apply [Semiring R] (p : ∀ n, X n → Prop) (A : Tbl X Y R) (n) (i : X n) (j : Y n)
    [Decidable (p n i)] :
    (diag X R p).mul A n i j = if p n i then A n i j else 0 := by
  classical
  simp [diag_apply]

lemma mul_diag_apply [Semiring R] (A : Tbl X Y R) (p : ∀ n, Y n → Prop) (n) (i : X n) (j : Y n)
    [Decidable (p n j)] :
    A.mul (diag Y R p) n i j = if p n j then A n i j else 0 := by
  classical
  simp [diag_apply]

lemma diag_add_compl [Semiring R] (p : ∀ n, X n → Prop) :
    diag X R p + diag X R (fun n i ↦ ¬ p n i) = ident X R := by
  classical
  ext n i j
  by_cases h : p n i <;> simp [diag_apply, Matrix.diagonal_apply, Matrix.one_apply, h]

lemma diag_zero_or_one [Zero R] [One R] (p : ∀ n, X n → Prop) (n) (i j : X n) :
    diag X R p n i j = 0 ∨ diag X R p n i j = 1 := by
  classical
  rw [diag_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma price_diag (K : NF) (p : ∀ n, X n → Prop) : (diag X ℂ p).Price K 0 := by
  refine ⟨⟨.of_forall fun n i j ↦ ?_, .of_forall fun n i j ↦ ?_⟩, le_rfl,
    fun ε hε ↦ .of_forall fun n i j σ ↦ ?_⟩
  · rcases diag_zero_or_one (R := ℂ) p n i j with h|h <;> simp [h]
  · rcases diag_zero_or_one (R := ℂ) p n i j with h|h <;>
      simp [h, isIntegral_zero, isIntegral_one]
  · refine le_trans (b := 1) ?_ (Real.one_le_exp (by positivity))
    rcases diag_zero_or_one (R := ℂ) p n i j with h|h <;> simp [h]

end OAI.NumberTheory.BSD.C02.Tbl

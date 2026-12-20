module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Algebra

/-!
# Rank of finitary quaternion matrices

Definitions of the row and column space, rank, fullness predicates and
pseudoinverse, for possibly infinite axes.
See `OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Basic` and subsequent files for the main lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ η : Type}

/-- Multiplication on the right sends row vectors to row vectors. -/
def rowMap (A : QMat ι κ) : QRow ι →ₗ[ℝ] QRow κ where
  toFun x := x * A
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul _ _ _

@[simp] theorem rowMap_apply (A : QMat ι κ) (x : QRow ι) : A.rowMap x = x * A := rfl

/-- Multiplication on the left sends column vectors to column vectors. -/
def colMap (A : QMat ι κ) : QCol κ →ₗ[ℝ] QCol ι where
  toFun x := A * x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul _ _ _

@[simp] theorem colMap_apply (A : QMat ι κ) (x : QCol κ) : A.colMap x = A * x := rfl

/-- Row space (left quaternion span of the rows), as a real subspace. -/
def rowSpace (A : QMat ι κ) : Submodule ℝ (QRow κ) := LinearMap.range A.rowMap

/-- Column space (right quaternion span of the columns), as a real subspace. -/
def colSpace (A : QMat ι κ) : Submodule ℝ (QCol ι) := LinearMap.range A.colMap

/-- Row containment via factorization, equivalent to row space containment. -/
def RowLE (A : QMat ι κ) (B : QMat η κ) : Prop := ∃ C : QMat ι η, A = C * B

/-- Column containment via factorization. -/
def ColLE (A : QMat ι κ) (B : QMat ι η) : Prop := ∃ C : QMat η κ, A = B * C

/-- Quaternion rank. -/
def rank (A : QMat ι κ) : ℕ := Module.finrank ℝ A.rowSpace / 4

/-- Full row rank. -/
def IsFullRow (A : QMat ι κ) : Prop := ∀ x : QRow ι, x * A = 0 → x = 0

/-- Full column rank. -/
def IsFullCol (A : QMat ι κ) : Prop := ∀ x : QCol κ, A * x = 0 → x = 0

/-- Conditions defining a Moore–Penrose inverse. -/
structure IsPinv (A : QMat ι κ) (B : QMat κ ι) : Prop where
  aba : A * B * A = A
  bab : B * A * B = B
  adj_ab : (A * B).adj = A * B
  adj_ba : (B * A).adj = B * A

open scoped Classical in
/-- Moore–Penrose inverse (see `isPinv_pinv`). -/
def pinv (A : QMat ι κ) : QMat κ ι := if h : ∃ B, A.IsPinv B then h.choose else 0

/-- Orthogonal projection to row space. -/
def rowProj (A : QMat ι κ) : QMat κ κ := A.pinv * A

/-- Orthogonal projection to column space. -/
def colProj (A : QMat ι κ) : QMat ι ι := A * A.pinv

variable {A : QMat ι κ}

theorem isFullRow_iff_injective : A.IsFullRow ↔ Function.Injective A.rowMap :=
  (injective_iff_map_eq_zero A.rowMap).symm

theorem IsFullRow.injective (h : A.IsFullRow) : Function.Injective A.rowMap :=
  isFullRow_iff_injective.mp h

theorem IsFullRow.adj (h : A.IsFullRow) : A.adj.IsFullCol := by
  intro x hx
  have ha := congrArg QMat.adj hx
  rw [adj_mul, adj_adj, adj_zero] at ha
  exact adj_eq_iff.mp ((h _ ha).trans adj_zero.symm)

theorem isFullCol_iff_injective : A.IsFullCol ↔ Function.Injective A.colMap :=
  (injective_iff_map_eq_zero A.colMap).symm

theorem IsFullCol.injective (h : A.IsFullCol) : Function.Injective A.colMap :=
  isFullCol_iff_injective.mp h

theorem IsFullCol.adj (h : A.IsFullCol) : A.adj.IsFullRow := by
  intro x hx
  have ha := congrArg QMat.adj hx
  rw [adj_mul, adj_adj, adj_zero] at ha
  exact adj_eq_iff.mp ((h _ ha).trans adj_zero.symm)

@[simp] theorem isFullRow_adj : A.adj.IsFullRow ↔ A.IsFullCol :=
  ⟨fun h => adj_adj A ▸ h.adj, IsFullCol.adj⟩

@[simp] theorem isFullCol_adj : A.adj.IsFullCol ↔ A.IsFullRow :=
  ⟨fun h => adj_adj A ▸ h.adj, IsFullRow.adj⟩

end OAI.NumberTheory.BSD.RADCOM.QMat

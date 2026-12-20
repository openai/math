module

public import Mathlib.Algebra.Algebra.Rat
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Rat.Star

/-!
# Hermitian widths with rational entries
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.Herm

variable {ι κ : Type*}

/-- A real width is rational if obtained from a rational width by base change. -/
def Rational (A : Herm ι ℝ) : Prop := ∃ B : Herm ι ℚ, B.cast ℝ = A

theorem rational_cast (A : Herm ι ℚ) : (A.cast ℝ).Rational := ⟨A, rfl⟩

theorem rational_iff {A : Herm ι ℝ} :
    A.Rational ↔ ∀ i j, ∃ q : ℚ, (q : ℝ) = A i j := by
  constructor
  · rintro ⟨B, rfl⟩ i j
    exact ⟨B i j, by simp [cast_apply]⟩
  · intro h
    choose f hf using h
    refine ⟨⟨.of f, ?_⟩, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact_mod_cast show (f j i : ℝ) = f i j by rw [hf, hf, A.symm]
    · ext i j
      simp [hf]

theorem rational_zero : (0 : Herm ι ℝ).Rational :=
  ⟨0, by ext; simp⟩

theorem rational_one : (1 : Herm ι ℝ).Rational := by
  classical
  exact ⟨1, by ext; simp [Matrix.one_apply]⟩

variable {A B : Herm ι ℝ}

theorem Rational.apply (h : A.Rational) (i j : ι) : ∃ q : ℚ, (q : ℝ) = A i j :=
  rational_iff.mp h i j

theorem Rational.add (hA : A.Rational) (hB : B.Rational) : (A + B).Rational := by
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact ⟨A + B, by ext; simp⟩

theorem Rational.neg (hA : A.Rational) : (-A).Rational := by
  obtain ⟨A, rfl⟩ := hA
  exact ⟨-A, by ext; simp⟩

theorem Rational.sub (hA : A.Rational) (hB : B.Rational) : (A - B).Rational := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem Rational.smul (hA : A.Rational) (q : ℚ) : ((q : ℝ) • A).Rational := by
  obtain ⟨A, rfl⟩ := hA
  exact ⟨q • A, by ext; simp⟩

theorem Rational.res (hA : A.Rational) (f : κ → ι) : (A.res f).Rational :=
  rational_iff.mpr fun i j => hA.apply (f i) (f j)

theorem Rational.reindex (hA : A.Rational) (e : ι ≃ κ) : (A.reindex e).Rational :=
  hA.res _

theorem Rational.block (hA : A.Rational) {B : Herm κ ℝ} (hB : B.Rational) :
    (A.block B).Rational := by
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact ⟨A.block B, by ext (_|_) (_|_) <;> simp⟩

theorem Rational.pad (hA : A.Rational) (e : ι ↪ κ) : (A.pad e).Rational :=
  (hA.block rational_zero).reindex _

theorem rational_diag (d : ι → ℚ) : (diag fun i => (d i : ℝ)).Rational := by
  classical
  exact ⟨diag d, by ext i j; by_cases h : i = j <;> simp [h]⟩

theorem rational_outer (v : ι → ℚ) : (outer fun i => (v i : ℝ)).Rational :=
  ⟨outer v, by ext; simp [Matrix.vecMulVec_apply]⟩

theorem Rational.push [Finite ι] (hA : A.Rational) (M : Matrix κ ι ℚ) :
    (A.push (M.map (Rat.castHom ℝ))).Rational := by
  cases nonempty_fintype ι
  obtain ⟨A, rfl⟩ := hA
  refine ⟨A.push M, ?_⟩
  ext i j
  simp [Matrix.mul_apply]

end OAI.NumberTheory.BSD.Herm

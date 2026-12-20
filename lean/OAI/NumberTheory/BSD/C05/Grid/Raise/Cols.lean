module

public import OAI.NumberTheory.BSD.C05.Var.Border.Pair
public import OAI.NumberTheory.BSD.C04.Herm.Pad

/-!
# Probe columns at padded levels

Zero insertion along column indices commutes with appending from a border.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open scoped Matrix

section

variable {κ ι ν : Type}

def colPad (Z : Matrix κ ι ℝ) (e : ι ↪ ν) : Matrix κ ν ℝ :=
  Matrix.of fun i => vecPad e (Z i)

lemma colPad_apply (Z : Matrix κ ι ℝ) (e : ι ↪ ν) (i : κ) (j : ι) :
    colPad Z e i (e j) = Z i j :=
  vecPad_apply e _ _

lemma colPad_out (Z : Matrix κ ι ℝ) (e : ι ↪ ν) (i : κ) {j : ν} (hj : j ∉ Set.range e) :
    colPad Z e i j = 0 :=
  vecPad_of_notMem _ hj

lemma colPad_mulVec [Fintype ι] [Fintype ν] (Z : Matrix κ ι ℝ) (e : ι ↪ ν)
    (w : ν → ℝ) :
    colPad Z e *ᵥ w = Z *ᵥ (w ∘ e) :=
  funext fun i => vecPad_dotProduct e (Z i) w

variable [Fintype κ]

lemma mul_colPad {σ : Type} (A : Matrix σ κ ℝ) (Z : Matrix κ ι ℝ) (e : ι ↪ ν) :
    A * colPad Z e = colPad (A * Z) e := by
  ext i j
  cases j using rangeCases e with
  | inside j => simp only [Matrix.mul_apply, colPad_apply]
  | outside j hj =>
    simp only [Matrix.mul_apply, colPad_out _ _ _ hj, mul_zero, Finset.sum_const_zero]

lemma push_colPad_transpose (D : Herm κ ℝ) (Z : Matrix κ ι ℝ) (e : ι ↪ ν) :
    D.push (colPad Z e)ᵀ = (D.push Zᵀ).pad e := by
  apply Herm.eq_pad
  · intro i j
    simp only [Herm.mat_push, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      colPad_apply]
  · intro i hi j
    simp only [Herm.mat_push, Matrix.mul_apply, Matrix.transpose_apply, colPad_out _ _ _ hi,
      zero_mul, Finset.sum_const_zero]

omit [Fintype κ] in
lemma fromBlocks_colPad (A : Herm κ ℝ) (Z : Matrix κ ι ℝ) (D : Herm ι ℝ) (e : ι ↪ ν) :
    A.fromBlocks (colPad Z e) (D.pad e) =
      (A.fromBlocks Z D).pad ((Function.Embedding.refl κ).sumMap e) := by
  apply Herm.eq_pad
  · rintro (i|i) (j|j)
    · rfl
    · exact colPad_apply Z e i j
    · exact congrArg star (colPad_apply Z e j i)
    · exact D.pad_in e i j
  · rintro (i|i) hi j
    · exact (hi ⟨.inl i, rfl⟩).elim
    · have h : i ∉ Set.range e := by
        rintro ⟨a,rfl⟩
        exact hi ⟨.inr a,rfl⟩
      cases j with
      | inl j => exact (congrArg star (colPad_out Z e j h)).trans (star_zero _)
      | inr j => exact D.pad_out_left e h j

lemma Cell.append_colPad {σ : Type} (B : Cell σ κ) (Z : Matrix κ ι ℝ) (W : Herm ι ℝ)
    (e : ι ↪ ν) :
    B.append (colPad Z e) (W.pad e) =
      (B.append Z W).pad ((Function.Embedding.refl σ).sumMap e) := by
  rw [append, append, mul_colPad, push_colPad_transpose, ← Herm.pad_add, fromBlocks_colPad]

end

variable {κ ι ν σ : Bool → Type}

namespace DCols

variable (Z : DCols κ ι) (e : DInc ι ν)

/-- Inserting zero columns in each color. -/
def pad : DCols κ ν :=
  fun b => colPad (Z b) (e b)

lemma pad_apply (b : Bool) : Z.pad e b = colPad (Z b) (e b) := rfl

lemma pad_mulVec (b : Bool) [Fintype (ι b)] [Fintype (ν b)] (w : ν b → ℝ) :
    (Z.pad e b) *ᵥ w = Z b *ᵥ (w ∘ e b) :=
  colPad_mulVec ..

lemma pad_refl : Z.pad (.refl _) = Z := by
  funext b
  ext i j
  exact colPad_apply (Z b) (.refl _) i j

lemma pad_pad (d : DInc ν σ) : (Z.pad e).pad d = Z.pad (e.trans d) := by
  funext b
  ext i j
  exact congrFun (vecPad_vecPad (d b) (e b) (Z b i)) j

lemma pad_gram [∀ b, Fintype (κ b)] (D : DWidth κ) :
    (Z.pad e).gram D = (Z.gram D).pad e :=
  funext fun b => push_colPad_transpose (D b) (Z b) (e b)

end DCols

lemma Border.append_pad [∀ b, Fintype (κ b)] (B : Border σ κ) (Z : DCols κ ι) (W : DWidth ι)
    (e : DInc ι ν) :
    B.append (Z.pad e) (W.pad e) = (B.append Z W).pad ((DInc.refl σ).block e) :=
  funext fun b => (B b).append_colPad (Z b) (W b) (e b)

end OAI.NumberTheory.BSD.C05

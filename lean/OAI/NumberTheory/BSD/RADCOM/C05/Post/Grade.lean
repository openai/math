module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Piece
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeCut

/-!
# Lengths of lane grades
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length]

namespace Carrier

variable (c : Carrier C) (W : World T C) [LinearOrder c.idx]
  {t : Finset ℕ} {F : Face} {A : HMat ℕ}

theorem len_grade (u : Ev C.Cut) (i : c.idx) (t F A) :
    len (c.grade W u i t F A) =
      len ((u ⊓ c.piece W (Set.Iic i)) t F A) -
      len ((u ⊓ c.piece W (Set.Iio i)) t F A) :=
  (c.stack W t F A).len_gradeCut _ _

theorem sum_len_grade {u : Ev C.Cut} (hu : u t F A ≤ (c.X W t F A).full) :
    ∑ i, len (c.grade W u i t F A) = len (u t F A) := by
  have h := (c.stack W t F A).len_gradedCut hu
  rw [Stack.gradedCut, Stack.len_box _ (Stack.gradeCut_le_full _ _)] at h
  exact h

end Carrier


variable {c : Carrier C} {W : World T C} [LinearOrder c.idx]
  {s t : Finset ℕ} {F : Face} {A : HMat ℕ} {u : Ev C.Cut}

theorem Term.sum_len_grade (hu : Term W s c u) (h : W.Test s t F A) :
    ∑ i, len (c.grade W u i t F A) = len (u t F A) :=
  c.sum_len_grade W (hu.le h)

end OAI.NumberTheory.BSD.RADCOM.C05.Post

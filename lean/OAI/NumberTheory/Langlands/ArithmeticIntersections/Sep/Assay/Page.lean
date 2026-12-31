module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Prepared

/-!
# Pages: charts in assay categories
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

variable (s) in
/-- Codes to keep column types flexible yet within the small universe. -/
inductive ColCode (p : B → ℕ+) where
  | ix (X : s.C)
  | tape (g : Rows.Grade s.C)
  | mix (g h : Rows.Grade s.C)
  | fin (n : ℕ+ → ℕ)
  | sum (c d : ColCode p)
  | prod (c d : ColCode p)

@[instance_reducible]
def ColCode.col : ColCode s p → ℕ+ → Type
  | .ix X => s.I X
  | .tape g => fun _ => s.Tape p g
  | .mix g h => fun _ => s.Mix g h
  | .fin n => fun K => Fin (n K)
  | .sum c d => fun K => c.col K ⊕ d.col K
  | .prod c d => fun K => c.col K × d.col K

instance ColCode.finCol : ∀ c : ColCode s p, ∀ K, Fintype (c.col K)
  | .ix X => s.finI X
  | .tape g => fun _ => s.finTape p g
  | .mix g h => fun _ => s.finMix g h
  | .fin n => fun K => inferInstanceAs (Fintype (Fin (n K)))
  | .sum c d => fun K => @instFintypeSum _ _ (finCol c K) (finCol d K)
  | .prod c d => fun K => @instFintypeProd _ _ (finCol c K) (finCol d K)

variable (s p) in
/-- A page on row A: bounded arrays for all scales. -/
structure Page (A : Row s.C) where
  code : ColCode s p
  tri : ∀ K, Tri F (s.I A.obj K) (s.Tape p A.grade) (code.col K)
  prepared : Prepared .fast tri

namespace Page

abbrev Col (x : Page s p A) := x.code.col

def Small (x : Page s p A) : Prop := MatBD .slow (fun K => (x.tri K).mat)

end Page

/-- Tape transport. -/
def tapeCast (p : B → ℕ+) (a : A.Same D) :
    s.Tape p A.grade ≃ s.Tape p D.grade :=
  .cast (congrArg (s.Tape p) a.grade_eq)

theorem tapeCast_refl : tapeCast p (.refl A) = .refl _ := rfl

lemma tapeCast_trans (a : A.Same D) (b : D.Same E) :
    (tapeCast p a).trans (tapeCast p b) = tapeCast p (a.trans b) := by
  ext
  simp [tapeCast, Equiv.cast_apply]

lemma tapeCast_symm (a : A.Same D) :
    (tapeCast p a).symm = tapeCast p a.symm := by
  rfl

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

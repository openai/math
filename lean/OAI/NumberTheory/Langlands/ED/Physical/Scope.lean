module

public import OAI.NumberTheory.Langlands.ED.Physical.Deep
public import OAI.NumberTheory.Langlands.ED.Physical
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

omit [Division] in
private lemma mark_sq (i : Bool) :
    Width.sq (mark i) = Width.diag (Pi.single i 1) := by
  have h : mark i = Pi.single i 1 := by funext j; simp [Pi.single_apply,mark]
  rw [h,Width.sq_single_one]

omit [Division] in
private lemma pos {δ : ℚ} (h : 0 < δ) (A B : ℚ) :
    Width.Positive (diagonal A B - diagonal (A-δ) (B-δ)) := by
  rw [show diagonal A B - diagonal (A-δ) (B-δ) = diagonal δ δ by unfold diagonal; module]
  rw [diagonal, mark_sq,mark_sq, ← Width.diag_smul, ← Width.diag_smul,
    ← Width.diag_add, Width.positive_diag_iff]
  rintro (_|_) <;> simp [h]

structure Raw (s : Scalar R) (X : Cargo R Bool) : Prop where
  pencil : IsPencil s.target X.D X.A
  soft : Soft X
  diag (A B : ℚ) : 0 < A+B →
    diagonal A B ∈ X.D ∧ brank (X.A (diagonal A B)) = (A:ℝ) + (B:ℝ)

structure Plumb (s : Scalar R) (X : Cargo R Bool) : Prop extends Raw s X where
  done : completed X.D = X.D

variable {X : Cargo R Bool}

lemma Test.plumb (h : Test s X) : Plumb s X :=
  ⟨⟨h.pencil,h.neutral,h.diag⟩,h.upper.completed_eq⟩

lemma Plumb.deep (h : Plumb s X) : Deep s X :=
  ⟨h.pencil,h.done⟩

lemma Plumb.true (h : Plumb s X) : Test s (heart X) where
  upper := h.deep.upper
  pencil := h.deep.main.left.pencil
  neutral W hw := h.soft W (h.deep.sub hw)
  diag A B ab := by
    let δ := (A+B)/3
    exact ⟨⟨_, (h.diag (A-δ) (B-δ) (by dsimp [δ]; linarith)).1,
      pos (show 0 < δ by dsimp [δ]; linarith) _ _⟩,(h.diag A B ab).2⟩

variable [PencilExtension.{0}]

lemma Raw.lift (v : s.Valid) (h : Raw s X) :
    ∃ A, Plumb s ⟨completed X.D,A⟩ ∧ X.A.IsoOn A X.D := by
  obtain ⟨A,a,e⟩ := PencilExtension.lift v.effective h.pencil
  refine ⟨A,⟨⟨a,?_,?_⟩,completed_completed⟩,e⟩
  · exact mild_done v h.pencil.domain a (fun W hw => (h.soft W hw).of_iso (e.app hw).some.symm)
  · intro P Q r
    obtain ⟨m,d⟩ := h.diag P Q r
    exact ⟨subset_completed m,(brank_iso (e.app m).some.symm).trans d⟩

end OAI.NumberTheory.Langlands.ED.Physical

module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesFrob
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Tate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Rational
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Realizes

/-!
# Raw and middle graded action

Abstracts marked cycles with their raw (unnormalized) rotation,
their dimension grading and the action by correspondences.
`Arena.middle` restricts to middle dimension and normalizes
rotation. For complex operator action on this, the compatibility
required is that matrix action agrees with any correspondence
realizing a rational matrix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}

variable [BM (Space k)] [Biv (Space k)]
  {θ : Equiv.Perm E}

universe u

variable (p k n E θ) in
structure Arena extends Rotating.{u} n E θ where
  grade : ∀ A, ℤ → Submodule ℂ (space A)
  rotate_grade {A B} {i : ℤ} {x} :
    x ∈ grade (A ++ B) i → rotate A B x ∈ grade _ i
  act : ∀ {A B}, Corr p k A B →+ space A →ₗ[ℂ] space B

namespace Arena
variable (S : Arena.{u} p k n E θ)

structure Law : Prop where
  rotating : S.toRotating.Law
  grade {A B} {α : Corr p k A B} {i j : ℤ} {x} :
    α.HasDegree i → x ∈ S.grade A j → S.act α x ∈ S.grade B (j-i)
  id (A) : S.act (Corr.id p k A) = LinearMap.id
  comp {A B C} {α : Corr p k A B} {β : Corr p k B C} {i j : ℤ} :
    α.HasDegree i → β.HasDegree j →
    S.act (Corr.thenCorr α β) = (S.act β).comp (S.act α)
  rotate {A A' B B'} {α : Corr p k A A'} {β : Corr p k (relabel θ B) (relabel θ B')} {i j : ℤ} :
    α.HasDegree i → β.HasDegree j →
    ∀ x, S.rotate A' B' (S.act (Corr.tensor α (Corr.baseF 1 θ β)) x) =
      S.act (Corr.tensor β α) (S.rotate A B x)

variable {A B : Word n E}

/-- Cycles of middle dimension. -/
def mid (A) : Submodule ℂ (S.space A) := centerPart (S.grade A) (wordDim A)

lemma mid_nil : S.mid [] = S.grade [] 0 := centerPart_even rfl

lemma rotate_mid {x} (h : x ∈ S.mid (A ++ B)) : S.rotate A B x ∈ S.mid _ := by
  rcases mem_centerPart.mp h with rfl|⟨i, hi, hx⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  apply mem_centerPart.mpr
  exact Or.inr ⟨i, by rwa [wordDim_append, relabel, wordDim_map, add_comm,
    ← wordDim_append], S.rotate_grade hx⟩

/-- Restriction with normalized rotation (cyc:rotation). -/
def middle : Rotating.{u} n E θ where
  space A := S.mid A
  rotate A B := tate p (wordDim B) • (S.rotate A B).restrict (fun _ => S.rotate_mid)

/-- Underlying raw cycle. -/
def out : S.middle.space A →ₗ[ℂ] S.space A := (S.mid A).subtype

lemma out_mid (x : S.middle.space A) : S.out x ∈ S.mid A := x.property

lemma out_rotate (x : S.middle.space (A ++ B)) :
    S.out (S.middle.rotate A B x) = tate p (wordDim B) • S.rotate A B (S.out x) := rfl

lemma out_transfer (h : A = B) (x) :
    S.out (S.middle.transfer h x) = S.transfer h (S.out x) := by subst B; rfl

lemma out_inj : Function.Injective (S.out (A := A)) := Subtype.val_injective

variable [CorrMatrix p k n E]

def Compatible (c : ComplexOps S.middle) : Prop :=
  ∀ {A B} {α : Corr p k A B} {f}, Realizes α f →
    ∀ x, S.out (c.op (qmap ℂ f) x) = S.act α (S.out x)

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

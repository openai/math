module

public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.DegreesPair

/-!
# The Lovász potential of a degree

Bridge to the concave-function API for Paper 9. For a degree with
L² HN, we define the concave function on the cone by Lovász extension.
The definition is totalized (guarded) to avoid proof dependencies.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Realizes potential by the Lovász formula. -/
structure IsPotential (D : Degree L) (f : Concave (Score2 L)) : Prop where
  zero_mem : 0 ∈ f.dom
  zero : f 0 = 0
  mem_dom (X) : X ∈ f.dom ↔ D.lovasz X ≠ ⊥
  eq (X) : f X = (D.lovasz X).toReal

variable (D : Degree L)

private def fallback : Concave (Score2 L) where
  dom := Set.univ
  nonempty := ⟨0, trivial⟩
  val _ := 0
  concave := by simp [GeoConcaveOn, GeoConvex]
  isClosed := by intro a; by_cases h : a ≤ 0 <;> simp [h]

open Classical in
/-- Lovász potential. -/
def potential : Concave (Score2 L) :=
  if h : ∃ f, D.IsPotential f then h.choose else fallback

theorem isPotential_of (h : ∃ f, D.IsPotential f) : D.IsPotential D.potential := by
  rw [potential, dite_eq_left h]
  exact h.choose_spec

@[simp] theorem zero_mem_dom : 0 ∈ D.potential.dom := by
  unfold potential
  split
  next h => exact h.choose_spec.zero_mem
  · trivial

@[simp] theorem potential_zero : D.potential 0 = 0 := by
  unfold potential
  split
  next h => exact h.choose_spec.zero
  · rfl

/-- Pair of potentials. -/
@[expose] def pairWith (E : Degree L) : DegreePair (Score2 L) where
  h := D.potential
  v := E.potential
  nonempty := ⟨0,D.zero_mem_dom,E.zero_mem_dom⟩

@[simp] theorem pairWith_h (E : Degree L) : (D.pairWith E).h = D.potential := rfl
@[simp] theorem pairWith_v (E : Degree L) : (D.pairWith E).v = E.potential := rfl

end Degree

end OAI.NumberTheory.Langlands

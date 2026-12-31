module

public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Natural operations on state families

A `Batch` of states describes systems of possibly different geometries in
which we mark some vectors of states, compatibly with the tensor and CAT
operations and with *uniform* limits. Use as a lowest common denominator
for naturality (of e.g. heat and compression) under evaluations, splicing,
or other changes of geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {I : Type*}

/-- A marking on a family of geometries. -/
structure Batch (G : I → Geo K) where
  mark {A} : (∀ i, State (G i) A) → Prop
  bound {A} {x : ∀ i, State (G i) A} :
    mark x → ∃ M : ℝ, ∀ i, dist (x i) 0 ≤ M
  closed {A} {x : ∀ i, State (G i) A} :
    (∀ ε > (0 : ℝ), ∃ y, mark y ∧ ∀ i, dist (x i) (y i) ≤ ε) → mark x
  zero (A) : mark (fun i => (0 : State (G i) A))
  push {A B} (e : Gate A B) {x} : mark x → mark (fun i => push e (x i))
  tens {A B} {x : ∀ i, State (G i) A} {y : ∀ i, State (G i) B} :
    mark x → mark y → mark (fun i => x i ⊗ₑ y i)
  interp {A} (t : ℝ) {x y : ∀ i, State (G i) A} :
    mark x → mark y → mark (fun i => interp (x i) (y i) t)
  warm {A} (t : ℝ) {x : ∀ i, State (G i) A} : mark x → mark (fun i => warm (x i) t)
  split {A B : Lab K} {x : ∀ i, State (G i) (A.prod B)} :
    mark x → mark (fun i => (split (x i)).1) ∧ mark (fun i => (split (x i)).2)

end OAI.NumberTheory.Langlands.EN

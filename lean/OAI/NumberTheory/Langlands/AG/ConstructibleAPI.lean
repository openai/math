module

public import OAI.NumberTheory.Langlands.AG.Formula
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.NoetherianSpace

/-!
# Fiber dimension on constructible sets
-/

@[expose] public section

open CategoryTheory Topology TopologicalSpace

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] {X Y : Space k}

/-- Dimension at a fiber (computed in the fiber). -/
noncomputable def fiberDim (f : X ⟶ Y) (s : Set X.Pt) (y : Y.Pt) : WithBot ℕ∞ :=
  dimSet (ptMap (fiber.ι f y) ⁻¹' s)

structure FiberDimLaw (f : X ⟶ Y) (s : Set X.Pt) : Prop where
  constructible (t : Set (WithBot ℕ∞)) :
    IsConstructible (fiberDim f s ⁻¹' t)
  image : IsConstructible (ptMap f '' s)
  closed {y : Y.Pt} (hy : IsClosed {y}) :
    fiberDim f s y = dimSet (s ∩ ptMap f ⁻¹' {y})
  lower (n : WithBot ℕ∞) (h : ∀ y ∈ ptMap f '' s, IsClosed {y} →
    n ≤ dimSet (s ∩ ptMap f ⁻¹' {y})) :
    dimSet (ptMap f '' s) + n ≤ dimSet s
  upper (n : WithBot ℕ∞) (h : ∀ y ∈ ptMap f '' s, IsClosed {y} →
    dimSet (s ∩ ptMap f ⁻¹' {y}) ≤ n) :
    dimSet s ≤ dimSet (ptMap f '' s) + n

class FiberDimAPI : Prop where
  law
    {k : Type} [Field k] {X Y : Space k} [NoetherianSpace X.Pt] [NoetherianSpace Y.Pt]
    (hx : LocallyFiniteExpansion (toPt X))
    (hy : LocallyFiniteExpansion (toPt Y))
    (f : X ⟶ Y) {s : Set X.Pt} (hs : IsConstructible s) :
    FiberDimLaw f s
  exists_closed
    {k : Type} [Field k] {X : Space k}
    (hx : LocallyFiniteExpansion (toPt X))
    {s : Set X.Pt} (hs : IsConstructible s) (ne : s.Nonempty) :
    ∃ x ∈ s, IsClosed {x}

end OAI.NumberTheory.Langlands.AG

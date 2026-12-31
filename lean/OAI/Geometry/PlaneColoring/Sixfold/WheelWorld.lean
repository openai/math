module

public import OAI.Geometry.PlaneColoring.OrdinaryPhases

/-!
# Systems for the Sixfold exclusion

The sixfold center observes a rotating word on a dense open set of phases. Its letters are minimal
blockers. Nonminimal blockers are projected onto minimal ones by
one choice function per system.

A `World` bundles a Good cover with such a center and a projection. Angles are
measured positively in units of π/3. Reflecting the world reverses their
orientation.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

open Words

def IsMin (H : Cover) (x : ℂ) (q : Palette) : Prop :=
  H.Letter x q ∧ ∀ p, H.Letter x p → p ⊆ q → p = q

structure World where
  H : Cover
  [good : H.Good]
  x : ℂ
  full : H.M x = Finset.univ
  proj : Palette → Palette
  law (p : Palette) : H.Letter x p → proj p ⊆ p ∧ IsMin H x (proj p)

attribute [instance] World.good

def residue (w : Word) : Set Palette :=
  {p | p.card = 2 ∧ ∃ k, p = (w k ∪ w (k + 3))ᶜ}

namespace World

variable (W : World)

def project (w : Word) : Word := fun k => W.proj (w k)

def plot : Plot Word := (W.H.plot W.x).map W.project

def ord (θ : ℝ) : Prop := W.H.Ordinary W.x θ

def actual : Set Word := {w | ∃ θ, W.plot θ w}

def letters : Set Palette := {p | ∃ w ∈ W.actual, ∃ k, w k = p}

def g : Set Palette := {p | p.card = 2 ∧ p ∈ W.letters}

def r : Set Palette := {p | ∃ w ∈ W.actual, p ∈ residue w}

end World

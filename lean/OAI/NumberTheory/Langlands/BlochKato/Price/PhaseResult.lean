module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceOccurs
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Embeds

/-!
# Compactness for constraints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Profile

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

/-- Realized globally and after all changes of labels. This is the
domain used for closedness/upward closure in the phase theorem. -/
structure Regular (φ : Profile k I) (s : Set I) : Prop where
  realized : φ.Realized s
  along {J : Type} {f : J → I} {t : Set J} (h : Set.MapsTo f t s) (ne : t.Nonempty) :
    ((φ.pull f).cut t).Realized t

/-- On the domain of regular profiles, a condition is closed and upwards closed. -/
structure Upward (s : Set I) (P : Set (Profile k I)) : Prop where
  closed : IsClosed {x : {φ : Profile k I // φ.Regular s} | x.val ∈ P}
  up {φ ψ : Profile k I} : φ.Regular s → ψ.Regular s → φ ≤ ψ → φ ∈ P → ψ ∈ P

/-- Finite fragments can be satisfied.

For upward conditions the witness can be any regular profile
satisfying them; but we also allow any profile *occurring* in a
room, asking only that it guarantee the conditions on dominating
regular profiles. -/
def Feasible (s : Set I) (d : I → I → ℝ) (G : Set (Set (Profile k I))) : Prop :=
  ∀ (p : Finset I), (↑p : Set I) ⊆ s →
    ∀ (F : Finset (Set (Profile k I))), (↑F : Set _) ⊆ G →
      ∃ φ : Profile k I,
        φ.Occurs s ∧
        (∀ a ∈ p, ∀ b ∈ p, φ.width {a, b} ≤ d a b) ∧
        (∀ ψ : Profile k I, ψ.Regular s → φ ≤ ψ → ∀ P ∈ F, ψ ∈ P)

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Metric universal extension property
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k J : Type} [NormedField k] [IsUltrametricDist k]

/-- A metric phase space (here using all the labels of the ambient)
with universal extension for a size bound Λ. -/
structure Profile.Universal (ψ : Profile k J) (Λ : Type) : Prop where
  space : ψ.Space Set.univ
  metric (x y : J) (h : ψ.width {x, y} = 0) : x = y
  /-- Any phase embedding of a subspace of a small phase space extends.
  The values of f outside the subspace are irrelevant. -/
  extend {I : Type} (small : Nonempty (I ↪ Λ)) {φ : Profile k I}
    (hφ : φ.Space Set.univ)
    (t : Set I) (f : I → J)
    (embed : t.Nonempty → (ψ.pull f).cut t = φ.cut t) :
    ∃ g : I → J, ψ.pull g = φ ∧ Set.EqOn g f t

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Phase theorem
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

/-- Realization and extension of phase spaces (`price:thm:phase`). -/
structure PhaseResult (k : Type) [NormedField k] [IsUltrametricDist k] : Prop where
  /-- (i): room extension, faithful. -/
  perfect {I : Type} {s : Set I} (C : Room k s) (hs : s.Nonempty) :
    ∃ D : Room k s, D.Perfect ∧ C.Embeds D
  /-- (ii): realization. -/
  realize {I : Type} {s : Set I} (φ : Profile k I) (h : φ.Space s) :
    ∃ C : Room k s, C.Perfect ∧ C.profile = φ
  /-- (ii): coherent system. -/
  coherent {I : Type} {s : Set I} (hs : s.Nonempty) (φ : Profile k I)
    (h : ∀ p, Active s p → (φ.cut p).Realized p) :
    ∃ ψ : Profile k I, ψ.Space s ∧ φ.cut s ≤ ψ
  /-- (iii): joint phase space; with width in the finite case. -/
  joint {I : Type} {s t : Set I} (φ ψ : Profile k I)
    (overlap : (s ∩ t).Nonempty)
    (h : φ.Space s) (h' : ψ.Space t)
    (eq : φ.cut (s ∩ t) = ψ.cut (s ∩ t)) :
    ∃ ξ : Profile k I,
      ξ.Space (s ∪ t) ∧ ξ.cut s = φ ∧ ξ.cut t = ψ ∧
      (∀ p q : Finset I, (↑p : Set I) = s → (↑q : Set I) = t →
        ξ.width (p ∪ q) = φ.width p + ψ.width q - φ.width (p ∩ q))
  /-- (iv): compactness. -/
  compact {I : Type} {s : Set I} (hs : s.Nonempty)
    (d : I → I → ℝ) (G : Set (Set (Profile k I)))
    (good : ∀ P ∈ G, Profile.Upward s P) (h : Profile.Feasible s d G) :
    ∃ φ : Profile k I, φ.Space s ∧ (∀ P ∈ G, φ ∈ P) ∧
      ∀ a ∈ s, ∀ b ∈ s, φ.width {a, b} ≤ d a b
  /-- (v): universal extension. -/
  universal (Λ : Type) :
    ∃ (J : Type) (φ : Profile k J), φ.Universal Λ

end OAI.NumberTheory.Langlands.BlochKato.Price

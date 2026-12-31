module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile

/-!
# Phase spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

/-- Phase space: nonempty extent; one table determining a phase on
each finite patch. -/
structure Profile.Space (φ : Profile k I) (s : Set I) : Prop where
  nonempty : s.Nonempty
  cut : φ.cut s = φ
  phase {p} (hp : Active s p) : (φ.cut p).Phase (p : Set I)

namespace Room

variable {s : Set I}

/-- Complete price attained with denominator price one by a local
environment. -/
def Attains (C : Room k s) (t : Test k I) (p : Set I) : Prop :=
  ∃ z : ℕ → C.V, (∀ n, C.toPre.Lives p (z n)) ∧
    C.h (C.toPre.eval t.Q z) = 1 ∧ C.h (C.toPre.eval t.P z) = C.profile t

/-- Local, normalized realization of a phase space. -/
structure Perfect (C : Room k s) : Prop where
  space : C.profile.Space s
  attains {p} (hp : Active s p) {t : Test k I} (ht : t.On p) (hq : t.Q ≠ 0) :
    C.Attains t p

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price

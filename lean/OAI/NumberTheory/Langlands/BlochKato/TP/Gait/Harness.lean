module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Fiber

/-!
# From a pulse test to a Gear

Here we isolate the purely local and one-level step:
a ground test on pro-lattice endpoint data -> a test on tangent vectors.
The intermediate gear scale is specified by a natural amplitude and
a tolerance in tangent norm.

Ground test is a predicate Q on two finite tuples.
Gear means the test can be made to hold (on ground representatives)
by rounding within tolerance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Filter

variable {E : Point} {X Y : Type} [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y]
  {J : Type}
  (T : TanShift E) (A : ProLattice E X) (B : ProLattice E Y)
  (a : ℕ) (b : ℝ)
  (Q : (J → X) → (J → Y) → Prop)

def Round (x : A.Fiber T) (u : T.copy X) : Prop :=
  a • x - A.lat T u ∈ A.disk T b

def Harness : Set ((J → A.Fiber T) × (J → B.Fiber T)) :=
  {p | ∃ (u : J → T.copy X) (v : J → T.copy Y),
    (∀ j, Round T A a b (p.1 j) (u j)) ∧
    (∀ j, Round T B a b (p.2 j) (v j)) ∧
    ∀ᶠ σ in T.env, Q (fun j => T.rep (u j) σ) (fun j => T.rep (v j) σ)}

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait

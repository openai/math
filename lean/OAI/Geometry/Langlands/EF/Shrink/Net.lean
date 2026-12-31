module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# EF Shrink: network scalar

Integer contraction notation for directed-arc networks in the Shrink argument of the
Euclidean-flat proof.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

/-- A payload; the network prescribes its width. -/
abbrev Wire := Σ n : ℕ, Fin n → Bool

/-- Local integer tensor. First argument out, second in.
Tables accept all wire widths; only prescribed widths matter in a contraction. -/
abbrev Table (d : ℕ) := (Fin d → Wire) → (Fin d → Wire) → ℤ

/-- Make widths explicit. -/
def msg {A : Type} {w : A → ℕ} (x : ∀ a, Fin (w a) → Bool) (a : A) : Wire := ⟨_, x a⟩

open scoped Classical in
/-- Contract at given outgoing widths. Incoming stub reads the outgoing stub indicated by
`pull`, typically a permutation. -/
def contract {d : ℕ} {V : Type} [Fintype V]
    (pull : V × Fin d → V × Fin d) (w : V × Fin d → ℕ) (t : V → Table d) : ℤ :=
  ∑ x : ∀ a, Fin (w a) → Bool,
    ∏ v, t v (fun i => msg x (v, i)) (fun i => msg x (pull (v, i)))

end OAI.Geometry.Langlands.EF.Shrink

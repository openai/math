module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module

/-!
# Modules flat over powers

`IsPowFlat M s m`: the element s acts with m nilpotent layers on the
module M, each layer identified with M/s by powers of s. For O-modules,
`M.PowFlat s m` is the stalkwise condition (s a raw scalar). Used especially
on the thickening cut by the m-th power of an effective Cartier divisor.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


open Function

/-- The module really has m equal constant layers for s. -/
def IsPowFlat {R : Type*} [Monoid R] (M : Type*) [Zero M] [SMul R M] (s : R) (m : ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, a + b = m → Exact (fun v : M => s ^ a • v) (fun v => s ^ b • v)

namespace OAI.NumberTheory.Transcendence.ModSh

/-- Stalkwise flatness over powers of a raw scalar. -/
def PowFlat {X : Scheme.{0}} (M : X.Mod) (s : X.Raw) (m : ℕ) : Prop :=
  ∀ x : X, IsPowFlat (M x) (s x) m

end OAI.NumberTheory.Transcendence.ModSh

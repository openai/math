module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionDefs
public import OAI.NumberTheory.Langlands.SatakeEq.Motion

/-!
# Determinant charge: interface

`Construction` is a slot for the **definition** of what it means for the triple
(category, motion, charge) to be the actual construction from sections on
separated axes. Eventually the main statement has to use the actual predicate
in this slot, of course. This modularization limits build dependencies.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory SatakeEq

/-- Data at homotopy category level. -/
structure Triple (Z : Type*) (n : ℕ) where
  D : TriCat.{u}
  move : D → (Fin n → Z) → D
  y : D → ℂ

namespace Triple

variable {Z V : Type*} {n : ℕ} (t : Triple Z n) (w : (Fin n → Z) → ℝ)

/-- The translates of the charge, with change of units `w`. -/
def m := reading w t.move t.y

variable [Group Z]

structure Good : Prop where
  move_iso {X Y} (e : X ≅ Y) (g) : Nonempty (t.move X g ≅ t.move Y g)
  move_one (X) : Nonempty (t.move X 1 ≅ X)
  move_mul (X g h) : Nonempty (t.move (t.move X g) h ≅ t.move X (g * h))
  charge : IsCharge t.y
  nonzero : ∃ X, t.y X ≠ 0

variable [TopologicalSpace Z] (d : PlacementData Z V) (r : V → Multiset ℂ)

/-- Properties to be proved of determinant triples in Theorem 1.4.2. -/
structure Equations : Prop extends Good t where
  interp : Interpolates d r (t.m w)

/-- Intermediate: inputs of the interpolation argument. -/
structure Experiments : Prop extends Good t where
  repetition : ∃ (I : Type) (u : Ultrafilter I), ∃ acc, IsRepeating (t.m w) u acc
  trace : HasLifts d (fun v f => ChargeIdentity t.y (t.m w) (r v) f)

end Triple
end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open SatakeEq

abbrev motionWeight {K : Type} {n : ℕ} : (Fin n → TimeGroup K) → ℝ :=
  weight (fun g => g.1.toAdd)

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

structure Construction where
  makes {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n b : ℕ} : Basic F n b → Triple.{u} (ZF K ι) n → Prop

namespace Construction

variable {K} [Stabilizers K] (c : Construction K)

/-- Intermediate target, input for the last interpolation step. -/
def Ready : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n b : ℕ}, 2 ≤ n → 0 < b → ∀ B : Basic F n b,
    ∃ t, c.makes ι B t ∧ t.Experiments motionWeight (motionPlacements K ι) B.roots

/-- Theorem 1.4.2 with hypothesis generalized to `Basic`. -/
def Works : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n b : ℕ}, 2 ≤ n → 0 < b → ∀ B : Basic F n b,
    ∃ t, c.makes ι B t ∧ t.Equations motionWeight (motionPlacements K ι) B.roots

end Construction
end OAI.NumberTheory.Langlands.ArithmeticShtukas

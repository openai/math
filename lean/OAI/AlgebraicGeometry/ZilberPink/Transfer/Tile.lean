module

public import OAI.AlgebraicGeometry.ZilberPink.Optimal
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.BoundedEquations
public import Mathlib.Computability.Partrec

/-!
# Tiles

Part of the formalization of *Effective Zilber–Pink for mixed Shimura
varieties*. Interfaces.

`Tile` is an abstraction of one nice affine chart of the exists_legendre
Shimura variety. We do the effective bound argument there, *before*
transferring to the variety in the statement of the theorem.

We use also powers with extra free coordinates. These cost no amplitude,
so one works with integer rather than natural defects. This is helpful
for both the transfer and the family argument.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set
open OAI.NumberTheory.Transcendence.Groups (FI)

structure Tile where
  I : FI
  M : Set (I → ℂ)
  special (r : ℕ) : Set (Fin r × I → ℂ) → Prop

namespace Tile

variable (T : Tile)
variable {r s : ℕ} {J : FI}

abbrev ipow (r : ℕ) : FI := FI.of (Fin r × T.I)
abbrev iext (r : ℕ) (J : FI) : FI := FI.of (T.ipow r ⊕ J)

abbrev Pow (r : ℕ) := T.ipow r → ℂ
abbrev Ext (r : ℕ) (J : FI) := T.iext r J → ℂ

def coord (i : Fin r) (x : T.Pow r) : T.I → ℂ := fun j => x (i,j)

def reindex (f : Fin s → Fin r) (x : T.Pow r) : T.Pow s :=
  fun p => x (f p.1, p.2)

def fst (x : T.Ext r J) : T.Pow r := x ∘ Sum.inl
def snd (x : T.Ext r J) : J → ℂ := x ∘ Sum.inr

def base (r : ℕ) : Set (T.Pow r) := {x | ∀ i, T.coord i x ∈ T.M}
def space (r : ℕ) (J : FI) : Set (T.Ext r J) := T.fst ⁻¹' T.base r

abbrev scl (Z : Set (T.Pow r)) : Set (T.Pow r) := specialClosure (T.special r) Z
abbrev a (Z : Set (T.Pow r)) : ℕ := amplitude (T.special r) Z

def amp (Z : Set (T.Ext r J)) : ℕ := T.a (T.fst '' Z)
def defectZ (Z : Set (T.Ext r J)) : ℤ := ↑(T.amp Z) - dimZ Z

abbrev Opt (Y Z : Set (T.Ext r J)) : Prop := OptimalFor T.amp Y Z

/-- Geometric specifications. -/
structure Spec : Prop where
  closedM : ZC T.M
  definedM : Defined T.M
  sub {r : ℕ} {Z : Set (T.Pow r)} : T.special r Z → Z ⊆ T.base r
  closed {r : ℕ} {Z : Set (T.Pow r)} : T.special r Z → ZC Z
  irr {r : ℕ} {Z : Set (T.Pow r)} : T.special r Z → ZI Z
  defined {r : ℕ} {Z : Set (T.Pow r)} : T.special r Z → Defined Z
  dense {r : ℕ} {Z : Set (T.Pow r)} : T.special r Z → zcl {x ∈ Z | T.special r {x}} = Z
  countable (r : ℕ) : {Z | T.special r Z}.Countable
  least {r : ℕ} {Z : Set (T.Pow r)} : ZI Z → Z ⊆ T.base r →
    IsLeast {W | T.special r W ∧ zcl Z ⊆ W} (T.scl Z)

  gain {r s : ℕ} (f : Fin s → Fin r) {Z W : Set (T.Pow r)} : Function.Injective f →
    ZI Z → ZI W → Z ⊆ W → W ⊆ T.base r →
    (T.a (T.reindex f '' W) : ℤ) - T.a (T.reindex f '' Z) ≤ (T.a W : ℤ) - T.a Z

/-! ## Effective finiteness for integer input -/

/-- Input set given *within* our space by cheap integer equations. -/
def IntInput (n : ℕ) (X : Set (T.Ext r J)) : Prop :=
  ∃ P, (∀ p ∈ P, Cheap n p) ∧ X = T.space r J ∩ zeros P

/-- Output set is a component in our space cut by cheap integer equations. -/
def IntOutput (m : ℕ) (Z : Set (T.Ext r J)) : Prop :=
  ∃ X, T.IntInput m X ∧ Comp X Z

def Bound (n m : ℕ) : Prop :=
  ∀ (r : ℕ) (J : FI), 0 < r → r ≤ n → Fintype.card J ≤ n →
    ∀ X Z : Set (T.Ext r J), T.IntInput n X → T.Opt X Z → T.IntOutput m Z

def Bounded : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ∀ n, T.Bound n (F n)

end Tile

end OAI.AlgebraicGeometry.ZilberPink

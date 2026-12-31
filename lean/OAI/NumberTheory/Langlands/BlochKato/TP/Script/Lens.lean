module

public import OAI.NumberTheory.Langlands.ED.Torsion

/-!
# Script: unary elliptic presentation labels

TP ACT. Predicate labels for rigidity with elliptic columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED ED.Torsion

/-- Label for the PP predicate "this tuple is in the elliptic column".
`v` is the mark and the `extra` rows accompany a canonical pencil. Width 2 by
default, width 4 in `double` mode (via canonical square pencil). -/
structure Lens (V : Type) where
  v : V
  double : Bool
  n : ℕ
  extra : Fin n → P → K0

namespace Lens

variable {V V' : Type}

abbrev Index (l : Lens V) := Bool ⊕ Fin l.n

def map (f : V → V') (l : Lens V) : Lens V' :=
  ⟨f l.v, l.double, l.n, l.extra⟩

def width (l : Lens V) : ℚ :=
  if l.double then 4 else 2

def cost (l : Lens V) (h : V → ℝ) : ℝ :=
  (l.width : ℝ) * h l.v

variable [Division] [TorsionData]

def theta (l : Lens V) : l.Index → P → K0
  | .inl false => if l.double then (thetaFn ^ 2) ^ 2 else thetaFn ^ 2
  | .inl true => if l.double then thetaX ^ 2 else thetaX
  | .inr i => l.extra i

def Valid (l : Lens V) : Prop :=
  ∀ i, l.theta i ∈ unary l.width

end Lens

namespace Lens

variable {V ι : Type} [Division] [TorsionData] [AddCommGroup V] [Module P V]
  [Fintype ι] [DecidableEq ι]

abbrev Entries (ls : ι → Lens V) := ∀ i, (ls i).Index

def column (l : Lens V) (x : V →ₗ[P] P) (i : l.Index) : K0 :=
  l.theta i (x l.v)

def onLine (l : Lens V) (x : V →ₗ[P] P) (u : l.Index → K0) : Prop :=
  ∀ i j, u i * l.column x j = u j * l.column x i

def tensorColumn (ls : ι → Lens V) (x : V →ₗ[P] P) (s : Entries ls) : K0 :=
  ∏ i, (ls i).column x (s i)

def Vanishes (ls : ι → Lens V) (c : Entries ls → K0) : Prop :=
  ∀ x, ∑ s, c s * tensorColumn ls x s = 0

def Hits (ls : ι → Lens V) (l : Lens V) (c : l.Index → Entries ls → K0) : Prop :=
  ∀ x, l.onLine x (fun i => ∑ s, c i s * tensorColumn ls x s)

end Lens

open Lens

variable {V ι X : Type}

/-- Intersection of column predicates, one per tensor leg. -/
def ColumnSlices [DecidableEq ι]
    (Γ : (l : Lens V) → (l.Index → X) → Prop) (ls : ι → Lens V)
    (u : Entries ls → X) : Prop :=
  ∀ i s, Γ (ls i) (fun j => u (Function.update s i j))

variable [Division] [TorsionData] [AddCommGroup V] [Module P V]
  [Fintype ι] [DecidableEq ι] [AddCommGroup X] [SMul K0 X]

def VanishLaw (Γ : (l : Lens V) → (l.Index → X) → Prop) (ls : ι → Lens V) : Prop :=
  ∀ (c : Entries ls → K0), Vanishes ls c → ∀ u, ColumnSlices Γ ls u → ∑ s, c s • u s = 0

def HitLaw (Γ : (l : Lens V) → (l.Index → X) → Prop) (ls : ι → Lens V) (l : Lens V) : Prop :=
  ∀ (c : l.Index → Entries ls → K0), Hits ls l c → ∀ u, ColumnSlices Γ ls u →
    Γ l (fun j => ∑ s, c j s • u s)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script

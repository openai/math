module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

/-- The price system and menu of splitting declarations. -/
structure Env where
  K : Type
  [field : Field K]
  [num : NumberField K]
  S : Scene
  C : Config.Costs S K
  kit : Kit C
  /-- Unit of depth. -/
  D : ℝ
  D_pos : 0 < D
  /-- Unit of price. -/
  Z : ℝ
  Z_pos : 0 < Z
  Kind : Type
  Arg : Kind → Type
  Pad : Kind → Type
  pad (k : Kind) : Station C (Pad k)
  Out : Kind → Type
  residual (k : Kind) : Arg k → Pad k → Out k

attribute [instance] Env.field Env.num

namespace Env
variable (E : Env)

abbrev Place := FinPlace E.K
abbrev Mode := Option E.Place
abbrev port (v : E.Mode) := DeskTheory.ports E.S v

abbrev P := E.kit.setup
abbrev flow := E.kit.flow

instance (k : E.Kind) : Nonempty (E.Pad k) := (E.pad k).nonempty
instance (k : E.Kind) : Finite (E.Pad k) := (E.pad k).finite

/-- Palette of ordinary desks. -/
structure Color where
  n : ℕ
  h : ℕ
  reel : Reel E.C (Fin (h + 1)) (Fin (n + 1))
  ready : reel.Ready

variable {E}

abbrev Color.Sym (c : E.Color) := Fin (c.n + 1)

def Color.st (c : E.Color) : Station E.C c.Sym := c.ready.box

variable (E)

/-- Non-declaration input spots. -/
@[ext]
structure Root where
  color : E.Color
  index : ℕ

variable {E}

abbrev Root.Sym (r : E.Root) := r.color.Sym

abbrev Root.st (r : E.Root) : Station E.C r.Sym := r.color.st

/-! ## Universal product

Level-recursive key syntax for splits by extensional argument equality.
A split uses the first level that works.
Include all possible keys, not restricting here to finite dependence
or legal applicability.
-/

/-- Key names at level n, by their function arguments. -/
def Name (E : Env) (n : ℕ) (k : E.Kind) : Type :=
  ((∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)) → E.Arg k
termination_by n
decreasing_by exact Fin.isLt i

/-- Lower level data. -/
abbrev Levels (E : Env) (n : ℕ) :=
  (∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)

def Name.equiv (n : ℕ) (k : E.Kind) : E.Name n k ≃ (E.Levels n → E.Arg k) :=
  Equiv.cast (by rw [Env.Name])

/-- A potential splitting declaration. -/
structure Key (E : Env) where
  n : ℕ
  kind : E.Kind
  name : E.Name n kind

/-- All spots: roots and keys. -/
inductive Spot (E : Env)
  | root (r : E.Root)
  | key (a : E.Key)

namespace Spot

def level : E.Spot → ℕ
  | root _ => 0
  | key a => a.n + 1

@[reducible] def Sym : E.Spot → Type
  | root r => r.Sym
  | key a => E.Pad a.kind

def st : (p : E.Spot) → Station E.C p.Sym
  | root r => r.st
  | key a => E.pad a.kind

abbrev bundle (p : E.Spot) : E.flow.Desk := ⟨p.Sym, E.kit.box p.st⟩

instance (p : E.Spot) : Nonempty p.Sym := p.st.nonempty
instance (p : E.Spot) : Finite p.Sym := p.st.finite

end Spot

/-- Universal signal domain. -/
def Ω (E : Env) := ∀ p : E.Spot, p.Sym

instance : Nonempty E.Ω := inferInstanceAs (Nonempty (∀ p : E.Spot, p.Sym))

def Spot.sym (p : E.Spot) (ω : E.Ω) : p.Sym := ω p

def Root.sym (r : E.Root) : E.Ω → r.Sym := (Spot.root r).sym

def Key.pad (a : E.Key) : E.Ω → E.Pad a.kind := (Spot.key a).sym

def levels (n : ℕ) (ω : E.Ω) : E.Levels n :=
  ⟨fun r => r.sym ω, fun i k name => ω (.key ⟨i,k,name⟩)⟩

def Key.arg (a : E.Key) : E.Ω → E.Arg a.kind :=
  Name.equiv _ _ a.name ∘ levels _

def Key.res (a : E.Key) (ω : E.Ω) : E.Out a.kind :=
  E.residual _ (a.arg ω) (a.pad ω)

/-- Eligible to furnish a split signal at argument f (argument nonconstant,
minimal possible level). Not requiring legality yet. -/
def First {k : E.Kind} (f : E.Ω → E.Arg k) (n : ℕ) (name : E.Name n k) : Prop :=
  (∃ x y, f x ≠ f y) ∧
  (Key.mk n k name).arg = f ∧
  ∀ m (b : E.Name m k), (Key.mk m k b).arg = f → n ≤ m

open Classical in
/-- The canonical split pad. Returns a constant in the absence of a `First` name.
In particular returns a constant for constant f. -/
def split (E : Env) (k : E.Kind) (f : E.Ω → E.Arg k) : E.Ω → E.Pad k :=
  if h : ∃ n, ∃ a, First f n a then (Key.mk h.choose k h.choose_spec.choose).pad
  else fun _ ↦ Classical.ofNonempty

end Env
end OAI.NumberTheory.EllipticRank.LEX

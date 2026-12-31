module

public import OAI.NumberTheory.Langlands.Bose.Basic
public import Mathlib.Data.Fintype.Order

/-!
# Masks and lenses

Syntax for measurements of Paper VII §W1. A clause is a nonempty list
of endpoints, read up to its maximum. A mask profile is a minimum of
clause profiles, realized by inserting fresh auxiliary polynomial
variables; a lens can combine several such masks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

/-- Clause of a mask. For a clipping clause, the first endpoint `o` is the
root (takes an exponent), and must strictly dominate all other endpoints
at zero momentum. -/
structure Clause (E : Type) where
  o : AffineEnd E
  more : List (AffineEnd E) := []

inductive Mask (E : Type)
  | base (c : Clause E)
  | clip (m : Mask E) (c : Clause E)

/-- A list of masks to install together, on the same observable. -/
structure Lens (E : Type) where
  masks : List (Mask E)

variable {E F : Type}

def Clause.map (c : Clause E) (f : AffineEnd E → AffineEnd F) : Clause F :=
  ⟨f c.o, c.more.map f⟩

def Mask.map (m : Mask E) (f : AffineEnd E → AffineEnd F) : Mask F :=
  match m with
  | base c => base (c.map f)
  | clip m c => clip (m.map f) (c.map f)

def Lens.map (l : Lens E) (f : AffineEnd E → AffineEnd F) : Lens F :=
  mk (l.masks.map fun m => m.map f)

def Clause.endpoints (c : Clause E) : List (AffineEnd E) := c.o :: c.more

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex clause profile. -/
def Clause.profile (c : Clause E) (z : E) : ℝ :=
  ⨆ e : {e // e ∈ c.endpoints}, aff e z

def Mask.profile (m : Mask E) (z : E) : ℝ :=
  match m with
  | base c => c.profile z
  | clip m c => min (m.profile z) (c.profile z)

/-- Profile offered after installing a lens in a system reading `g`. -/
def Lens.profile (l : Lens E) (g : E → ℝ) (z : E) : ℝ :=
  l.masks.foldr (fun m r => max (m.profile z) r) (g z)

/-- The fee-gap conditions on mask data. -/
def Mask.Valid : Mask E → Prop
  | base _ => True
  | clip m c => m.Valid ∧ m.profile 0 < c.o.2 ∧ (∀ e ∈ c.more, e.2 < c.o.2)

/-- Well-formed lens with fees below `r` at the origin. -/
def Lens.Valid (l : Lens E) (r : ℝ) : Prop :=
  ∀ m ∈ l.masks, m.Valid ∧ m.profile 0 < r

/-- A lens realizing a specific upgrade. -/
def Lens.Upgrade (l : Lens E) (g f : E → ℝ) : Prop :=
  l.Valid (g 0) ∧ l.profile g = f

open Classical in
/-- Choose a lens realizing this upgrade, if possible. Used to define
geometric probes; exposure rules will ensure the choice is immaterial. -/
def Lens.get (g f : E → ℝ) : Lens E :=
  if h : ∃ l : Lens E, l.Upgrade g f then h.choose else mk []

end OAI.NumberTheory.Langlands.Bose

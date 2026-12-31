module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles

/-!
# Spike prescriptions

Small syntax for requests used to transfer PP lengths on a pair. This does not include the axis address in a full script.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open ED Script

/-- One block of a pair request. The arbitrary pole, and column if present,
are on the chosen axis. On the other axis there's an ordinary box budget. -/
structure Block (P V : Type) where
  axis : Bool
  p : P
  box : ℝ × ℝ
  col : Option (Lens V)

namespace Block

variable {P V : Type}

def Coord : Option (Lens V) → Type
  | none => Unit
  | some l => l.Index

instance (c : Option (Lens V)) : Fintype (Coord c) :=
  match c with
  | none => inferInstanceAs (Fintype Unit)
  | some l => inferInstanceAs (Fintype l.Index)

variable (b : Block P V)

abbrev Index := Coord b.col

def Valid [Division] [TorsionData] : Prop :=
  ∀ l, b.col = some l → l.Valid

section

variable {X : Type} [AddCommGroup X]

/-- Tuple constraint on a wire. For column blocks, the requirement that every entry
lives in the wire is implicit in the choice of line. -/
def constraint (W : AddSubgroup X) (Γ : (l : Lens V) → Set (l.Index → X)) :
    ∀ c : Option (Lens V), Set (Coord c → X)
  | none => {x | x () ∈ W}
  | some l => Γ l

end

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

def pole (i : Bool) := if i = b.axis then b.p else Poles.box b.box

@[simp] lemma pole_axis : b.pole b.axis = b.p := by simp [pole]
@[simp] lemma pole_other : b.pole (!b.axis) = Poles.box b.box := by simp [pole]

def pad (ε : ℝ) : Bool → P :=
  b.pole + fun _ => Poles.strip ε

lemma pad_apply (ε : ℝ) (i : Bool) : b.pad ε i = b.pole i + Poles.strip ε := rfl

lemma pad_zero : b.pad 0 = b.pole := by ext; simp [pad_apply]

end Block

variable {P V : Type} {X : Type} [AddCommGroup X]

/-- A spike prescription (special PP query with a selected coordinate). -/
structure Champ (P V : Type) where
  n : ℕ
  block : Fin n → Block P V
  m : ℕ
  eqn : Fin m → (Σ i, (block i).Index) → K0
  t : Bool → ℝ
  sel : Σ i, (block i).Index

namespace Champ

variable (c : Champ P V)

abbrev Index := Σ i, (c.block i).Index

/-- Solve a prescription under given block constraints. -/
structure Solves [SMul K0 X]
    (S : (b : Block P V) → Set (b.Index → X)) (x : c.Index → X) : Prop where
  mem : ∀ i, (fun j => x ⟨i, j⟩) ∈ S (c.block i)
  eqn : ∀ i, ∑ j, c.eqn i j • x j = 0

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [Division] [TorsionData]

structure Valid : Prop where
  block : ∀ i, (c.block i).Valid
  scalar : (c.block c.sel.1).col = none
  pole : (c.block c.sel.1).pole = fun i => Poles.point (c.t i)

end Champ

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable (W : (Bool → P) → AddSubgroup X)
  (Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X))

/-- Padded constraints induced by wires and lines. -/
def allowed (ε : ℝ) (b : Block P V) : Set (b.Index → X) :=
  Block.constraint (W (b.pad ε)) (fun l => Γ b.axis l (b.pad ε)) b.col

lemma allowed_none (ε : ℝ) (i p a) :
    allowed W Γ ε ⟨i, p, a, none⟩ = {x | x () ∈ W ((Block.mk (V := V) i p a none).pad ε)} := rfl

lemma allowed_some (ε : ℝ) (i p a) (l : Lens V) :
    allowed W Γ ε ⟨i, p, a, some l⟩ = Γ i l ((Block.mk i p a (some l)).pad ε) := rfl

variable [SMul K0 X] [Division] [TorsionData]

/-- Prescription-triggering criterion on a native pair. -/
structure Champ.Triggered (c : Champ P V)
    (W : (Bool → P) → AddSubgroup X)
    (Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X)) : Prop where
  valid : c.Valid
  exists_sol : ∀ ε > 0, ∃ x, c.Solves (allowed W Γ ε) x ∧ x c.sel ≠ 0

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike

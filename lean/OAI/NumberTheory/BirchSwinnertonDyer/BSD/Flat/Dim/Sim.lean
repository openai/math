module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.View
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.ExistsUnique

/-!
# Trivalent circuit complexity

Besides the usual trivalent setting (integer contraction of a network of
0/+1/−1 ternary gates), a SIMD version, where the hardware is replicated in
lanes simultaneously (`Sim`). In the latter a gate reads variables with
lane shifts, also gets one lane mask bit.

These definitions also use the idea of proving circuit size
bounds without writing programs or even designing explicit hardware, by
proving things about *fake oracles*. We set up the rendition using
witness-worlds and oracles as the main abstraction instead of circuits.
The proof that this implies the existence of an actual network is given later
(see Net, in the setting there: finite monoid lanes, bit pins).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.Flat.Dim

/-- Primitive lane-control masks available at a gate. -/
class Masks (L : Type) where
  isMask : (L → Bool) → Prop
  no : isMask (fun _ ↦ false)

instance : Masks Unit where
  isMask _ := True
  no := trivial

/-- Gate code. -/
structure Gate3 (L : Type) [Masks L] where
  table : Bool → (Fin 3 → Bool) → ℚ
  small (m x) : table m x = 0 ∨ table m x = 1 ∨ table m x = -1
  shift : Fin 3 → L
  mask : L → Bool
  allowed : Masks.isMask mask

def Gate3.atLane {L : Type} [Masks L] [Add L] (g : Gate3 L) (x : Fin 3 → L → Bool)
    (l : L) : ℚ :=
  g.table (g.mask l) (fun i ↦ x i (l + g.shift i))

def Gate3.eval {L : Type} [Masks L] [Add L] [Fintype L] (g : Gate3 L)
    (x : Fin 3 → L → Bool) : ℚ := ∏ l, g.atLane x l

namespace Cir

/-- A fake oracle: pretends to evaluate signals at some ω.
Preserves absolute constants (false, true constant across lanes). -/
structure Oracle (Ω L : Type) where
  run : (Ω → L → Bool) → L → Bool
  const (b : Bool) : run (fun _ _ ↦ b) = fun _ ↦ b

variable {Ω L : Type}

def honest (ω : Ω) : Oracle Ω L where
  run s := s ω
  const _ := rfl

/-- Questions we care about (exposed pins & internal selection). -/
abbrev Ports (Ω L : Type) := Set (Ω → L → Bool)

/-- Oracle agrees with ω on these signals. -/
def Oracle.agrees (f : Oracle Ω L) (p : Ports Ω L) (ω : Ω) : Prop :=
  ∀ s ∈ p, f.run s = s ω

/-- Tests paid for. -/
structure Sheet (Ω L : Type) [Masks L] [Add L] [Fintype L] where
  T : Type
  [ft : Fintype T]
  gate : T → Gate3 L
  read : T → Fin 3 → Ω → L → Bool
  actual (t ω) : (gate t).eval (fun i ↦ read t i ω) ≠ 0

attribute [instance] Sheet.ft

variable [Masks L] [Add L] [Fintype L]

def Sheet.size (s : Sheet Ω L) := Fintype.card s.T

def Sheet.pass (s : Sheet Ω L) (f : Oracle Ω L) : Prop :=
  ∀ t, (s.gate t).eval (fun i ↦ f.run (s.read t i)) ≠ 0

def Sheet.ports (s : Sheet Ω L) : Ports Ω L :=
  {r | ∃ t i, s.read t i = r}

def Sheet.sign (s : Sheet Ω L) (ω : Ω) : ℚ :=
  ∏ t, (s.gate t).eval (fun i ↦ s.read t i ω)

/-- Successful prescription for a witness-world. Passing oracles
correspond to genuine witnesses, uniquely (ignoring signals not of interest). -/
structure Film (Ω L : Type) [Masks L] [Add L] [Fintype L] where
  sheet : Sheet Ω L
  ports : Ports Ω L
  uses : sheet.ports ⊆ ports
  cert (f : Oracle Ω L) (pass : sheet.pass f) : ∃! ω, f.agrees ports ω

open scoped Classical in
/-- Weighted tensor via a prescribed witness-world.
(Here we can take local classical for Decidable; mathematically the sums don't
depend on the choice of Decidable.) -/
def Realizes {α : Type} [View α] (c : ℕ) (x : (L → α) → ℚ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (film : Film Ω L) (label : Ω → L → α),
  film.sheet.size ≤ c ∧
  Fintype.card Ω ≤ 2 ^ (c * Fintype.card L) ∧
  (∀ s, Obs s → (fun ω l ↦ s (label ω l)) ∈ film.ports) ∧
  (∀ a, x a = ∑ ω, if label ω = a then film.sheet.sign ω else 0)

end Cir
end BSD.Flat.Dim
end

public section
namespace BSD.Flat.Dim

variable {L : Type} [Masks L] [Add L] [Fintype L] {α : Type} [View α]

/--
Tensor has SIMD-size budget c. In particular realized by a signed
trivalent CSP with O(c+1) variables and gates times #lanes.
The label type α specifies the open interface bits per lane via its
view. Witnesses with nonzero sign have labels, compatible with the bits;
tensor value is the sum of their signs. The label type need not be finite.
-/
def Sim (c : ℕ) (x : (L → α) → ℚ) : Prop :=
  Cir.Realizes c x

lemma Cir.sim_iff {c : ℕ} {x : (L → α) → ℚ} : Sim c x ↔ Cir.Realizes c x := by rfl

/-- Tensor has trivalent-size budget c (ordinary case without lanes).
In particular realized by a signed trivalent CSP with O(c+1) variables and gates. -/
def Easy (c : ℕ) (x : α → ℚ) : Prop :=
  Sim c (fun l : Unit → α ↦ x (l ()))

lemma Cir.easy_iff {c : ℕ} {x : α → ℚ} :
    Easy c x ↔ Sim c (fun l : Unit → α ↦ x (l ())) := by rfl

end BSD.Flat.Dim

end
end OAI.NumberTheory.BirchSwinnertonDyer

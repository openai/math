module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Bouquet
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Canopies: raw principal shift action

An enriched effective-principal monoid acts on families. Each shift
identifies all families with those under its principal cut, preserving
rank at translated width. Before imposing naturality, shifts need not
act contractively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

structure Canopy where
  b : Bouquet
  P : Type
  [monoid : AddCommMonoid P]
  wt : P →+ Width
  nonneg (p) : 0 ≤ wt p
  shift : P → b.Crown → b.Crown
  zero (x) : shift 0 x = x
  add (p q x) : shift (p+q) x = shift p (shift q x)
  range (p) {y} (h : y ≤ shift p ⊤) : ∃ x, shift p x = y
  gap_shift (p x y w) :
    gap (shift p x (w+wt p)) (shift p y (w+wt p)) = gap (x w) (y w)

attribute [instance] Canopy.monoid
attribute [simp] Canopy.zero Canopy.gap_shift

namespace Canopy

variable (C : Canopy)

abbrev Crown := C.b.Crown

variable (p : C.P)

theorem comm (q x) : C.shift p (C.shift q x) = C.shift q (C.shift p x) := by
  rw [← C.add, ← C.add, add_comm]

@[simp] theorem shift_le_at (x y w) :
    C.shift p x (w+C.wt p) ≤ C.shift p y (w+C.wt p) ↔ x w ≤ y w := by
  rw [← gap_eq_zero, C.gap_shift, gap_eq_zero]

theorem shift_le_at' (x y w) :
    C.shift p x w ≤ C.shift p y w ↔ x (w-C.wt p) ≤ y (w-C.wt p) := by
  have h := C.shift_le_at p x y (w-C.wt p)
  rw [sub_add_cancel] at h
  exact h

@[simp] theorem shift_le_shift (x y) : C.shift p x ≤ C.shift p y ↔ x ≤ y :=
  ⟨fun h _ => (C.shift_le_at ..).mp (h _),
   fun h _ => (C.shift_le_at' ..).mpr (h _)⟩

theorem mono : Monotone (C.shift p) := fun _ _ => (C.shift_le_shift ..).mpr

theorem injective : Function.Injective (C.shift p) := by
  intro x y h
  rw [le_antisymm_iff, C.shift_le_shift, C.shift_le_shift, ← le_antisymm_iff] at h
  exact h

/-- Principal preimage. -/
def pull (x) := (C.range p (y := x ⊓ C.shift p ⊤) inf_le_right).choose

@[simp] theorem shift_pull (x) : C.shift p (C.pull p x) = x ⊓ C.shift p ⊤ :=
  (C.range p inf_le_right).choose_spec

@[simp] theorem pull_shift (x) : C.pull p (C.shift p x) = x := by
  apply C.injective p
  simp

theorem gc : GaloisConnection (C.shift p) (C.pull p) := by
  intro x y; rw [← C.shift_le_shift p x]; simp

@[simp] theorem shift_bot : C.shift p ⊥ = ⊥ := (C.gc p).l_bot

@[simp] theorem shift_sup (x y) :
    C.shift p (x ⊔ y) = C.shift p x ⊔ C.shift p y := (C.gc p).l_sup

theorem shift_iSup {ι : Sort*} (x : ι → C.Crown) :
    C.shift p (⨆ i, x i) = ⨆ i, C.shift p (x i) := (C.gc p).l_iSup

@[simp] theorem shift_inf (x y) :
    C.shift p (x ⊓ y) = C.shift p x ⊓ C.shift p y := by
  have h : C.pull p (C.shift p x ⊓ C.shift p y) = x ⊓ y := by
    rw [(C.gc p).u_inf, pull_shift, pull_shift]
  rw [← h, shift_pull, inf_of_le_left (inf_le_left.trans (C.mono p le_top))]

theorem shift_iInf {ι : Sort*} [Nonempty ι] (x : ι → C.Crown) :
    C.shift p (⨅ i, x i) = ⨅ i, C.shift p (x i) := by
  have h : C.pull p (⨅ i, C.shift p (x i)) = ⨅ i, x i := by
    simp only [(C.gc p).u_iInf, pull_shift]
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← h, shift_pull, inf_of_le_left ((iInf_le _ i).trans (C.mono p le_top))]

@[simp] theorem shift_bot_at (x w) :
    C.shift p x (w+C.wt p) = ⊥ ↔ x w = ⊥ := by
  simpa only [shift_bot, Pi.bot_apply, le_bot_iff] using C.shift_le_at p x ⊥ w

@[simp] theorem here_shift (x w) : Here (w+C.wt p) (C.shift p x) ↔ Here w x := by
  constructor
  · intro h v hv
    exact (C.shift_bot_at ..).mp (h (by simpa using hv))
  · intro h v hv
    rw [← sub_add_cancel v (C.wt p), shift_bot_at]
    exact h (mt sub_eq_iff_eq_add.mp hv)

theorem homogeneous : Homogeneous (C.shift p) (C.wt p) :=
  fun _ _ => (C.here_shift ..).mpr

@[simp] theorem rk_shift (x w) : rk (C.shift p x (w+C.wt p)) = rk (x w) := by
  simpa [gap] using C.gap_shift p x ⊥ w

theorem rk_shift' (x w) : rk (C.shift p x w) = rk (x (w-C.wt p)) := by
  have h := C.rk_shift p x (w-C.wt p)
  rw [sub_add_cancel] at h
  exact h

end Canopy

end OAI.NumberTheory.Langlands.BlochKato.Square

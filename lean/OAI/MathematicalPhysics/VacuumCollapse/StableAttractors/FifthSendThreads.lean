module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendSpot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthDrives

/-!
# Printing beam locations

Indices of printing beams and final gates for the two senders,
with finite sets of active beams (`Ep.fibres`) and active pairs
(`Ep.looms`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth

namespace Fibre

def equiv : Fibre ≃ Fin 3 ⊕ (Spout × Bool) where
  toFun
    | early i => .inl i
    | late j b => .inr (j, b)
  invFun
    | .inl i => early i
    | .inr (j, b) => late j b
  left_inv i := by cases i <;> rfl
  right_inv i := by cases i <;> rfl

instance : Encodable Fibre := Encodable.ofEquiv _ equiv

/-- Allocation for each final gate and its feeding lines. -/
def root (i : Fibre) : Addr := (Addr.child [] true).child i

/-- Final gate. -/
def gate (i : Fibre) : Addr := i.root.child true

/-- Final gate output (a printing beam). -/
def port (i : Fibre) : Port := ⟨i.gate, []⟩

theorem gate_injective : Function.Injective gate := by
  intro i j h
  simp only [gate, root, Addr.child, List.cons.injEq, true_and] at h
  exact Encodable.encode_injective h.1

theorem port_injective : Function.Injective port :=
  fun _ _ h => gate_injective (congrArg Port.gate h)

end Fibre

namespace Loom

theorem beam_ne (l : Loom) : l.beam false ≠ l.beam true := by
  cases l with
  | early i =>
    intro h
    exact (by decide : ∀ i : Fin 3, i ≠ i + 1) i (Fibre.early.inj h)
  | late j => simp [beam]

theorem beam_injective (l : Loom) : Function.Injective l.beam := by
  rintro (_ | _) (_ | _) h
  · rfl
  · exact (l.beam_ne h).elim
  · exact (l.beam_ne h.symm).elim
  · rfl

end Loom

end Fifth

namespace Ep

open Fifth

def fibresOf (js : Finset Spout) : Finset Fibre :=
  Finset.univ.image Fibre.early ∪
    (js ×ˢ Finset.univ).image (fun i => Fibre.late i.1 i.2)

def loomsOf (js : Finset Spout) : Finset Loom :=
  Finset.univ.image Loom.early ∪ js.image Loom.late

/-- Active beams: one early triple and an isolated pair per drive. -/
def fibres : ℋ (Finset Fibre) := fibresOf drives

/-- Active beam pairs. -/
def looms : ℋ (Finset Loom) := loomsOf drives

theorem fibres_bd : K.Bd 0 (Nat.cast (R := ℝ) fibres.card) :=
  slow_bd 1 (fun v => Nat.cast (fibresOf ((Finset.range (v 0+1)) ×ˢ Finset.univ)).card)

theorem looms_bd : K.Bd 0 (Nat.cast (R := ℝ) looms.card) :=
  slow_bd 1 (fun v => Nat.cast (loomsOf ((Finset.range (v 0+1)) ×ˢ Finset.univ)).card)

variable [Cur]

@[simp] theorem early_mem_fibres (i : Fin 3) : Fibre.early i ∈ fibres := by
  simp [fibres, fibresOf]

@[simp] theorem late_mem_fibres {j : Spout} {b : Bool} :
    Fibre.late j b ∈ fibres ↔ j ∈ drives := by
  simp [fibres, fibresOf]

@[simp] theorem early_mem_looms (i : Fin 3) : Loom.early i ∈ looms := by
  simp [looms, loomsOf]

@[simp] theorem late_mem_looms {j : Spout} :
    Loom.late j ∈ looms ↔ j ∈ drives := by
  simp [looms, loomsOf]

@[simp] theorem beam_mem_fibres {l : Loom} {b : Bool} :
    l.beam b ∈ fibres ↔ l ∈ looms := by
  cases l <;> cases b <;> simp [Loom.beam]

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendThreads
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarTemplates

meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Style of final emission gates

Fix one cubic quartet (and, if needed, a second row with the same output).
The same quartet will be used in relay chains, alternating forward and
reversed roles. Fix also the prices for their sockets and outputs.

* First row: signal token, constant token and mask token.
* One beam per late pair has a second row too: signal, controller
  drive and mask. For this beam, use the first row for its fast
  component and the second row for its bias component.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Price

open Ep

namespace Send

def finLabel (u v : ℝ) : Label where
  dir := ![0, u, v]
  freq := 1
  e₁ := ![1, 0, 0]
  e₂ := ![0, v, -u]

def diagonal : ℝ := Real.sqrt 2 / 2

/-- COM collision, all directions in one plane and transverse first axis
common to all labels. This will make the scalar address common to all
ports the first coordinate of the label. -/
def quartet : Collision 3 where
  leaf := ![
    finLabel diagonal diagonal,
    finLabel (-diagonal) (-diagonal),
    finLabel 0 (-1)]
  out := finLabel 0 1

/-- Screen normal. Parameter will be small positive subpower. -/
def tilt (d : ℝ) : X 4 := ![1+d, 1, 0, -1]

/-- Local label of the drive input (only on gates with a second row). -/
def driveLeaf : Addr := [2, 0]

variable [Epoch]

/-- Price of each input at final gate. For drive this is external,
not derated. -/
@[price_unfold] def inputPrice : Bool → ℝ
  | false => t * s / 3
  | true => WBus

/-- Physical gain, exponent, of one screen. -/
@[price_unfold] def screenGain : ℝ := 1 - a - χ / 2

/-- Output price, bias component. -/
@[price_unfold] def outputPrice (late : Bool) : ℝ := 3 * inputPrice late - screenGain

end Send

/-- Extra price for a fast component. Two bias components and two fast
components pay exactly `price`. -/
@[price_unfold] def Tint.extra [Epoch] (c : Tint) : ℝ :=
  c.price / 2 - 2 * Send.outputPrice c.sender

namespace Fibre

open Send

/-- Has a drive. -/
def doubled : Fibre → Bool
  | .late _ true => true
  | _ => false

def spout : Fibre → Spout
  | .late j _ => j
  | _ => default

/-- Recipe for the final gate. Always `[]` is a key; `[0]` iff doubled. -/
def starGate (i : Fibre) : Far.StarGate 3 :=
  .shared (if i.doubled then {[], [0]} else {[]}) none

/-- Key of row to contribute a component (`fast` flag). -/
def key (i : Fibre) (fast : Bool) : Addr :=
  if i.doubled && !fast then [0] else []

/-- Token slots (all except the drive). -/
def slots (i : Fibre) : Finset Addr := i.starGate.ins.erase driveLeaf

variable (i : Fibre)

@[simp] theorem nil_mem : [] ∈ i.starGate.keys := by
  unfold starGate
  split <;> simp [Far.StarGate.shared]

theorem mem_keys (k : Addr) :
    k ∈ i.starGate.keys ↔ k = [] ∨ k = [0] ∧ i.doubled := by
  simp only [starGate, Far.StarGate.shared]
  cases i.doubled <;> simp

theorem key_mem (fast : Bool) : i.key fast ∈ i.starGate.keys := by
  rw [mem_keys]
  unfold key
  cases fast <;> cases i.doubled <;> simp

theorem mem_ins {a : Addr} :
    a ∈ i.starGate.ins ↔ ∃ k ∈ i.starGate.keys, ∃ j, i.starGate.leaf k j = a := by
  simp only [Far.StarGate.ins, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]

theorem leaf (k : Addr) (j : Fin 3) : i.starGate.leaf k j = (j.val + 1) :: k := by
  simp [starGate, Far.StarGate.leaf, Far.StarGate.shared]

@[simp] theorem out (k : Addr) : i.starGate.out k = [] := by
  simp [starGate, Far.StarGate.out, Far.StarGate.shared]

theorem outs : i.starGate.outs = {[]} := by
  ext k
  rw [Far.StarGate.outs, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact i.out _
  · rintro rfl
    exact ⟨[], i.nil_mem, i.out []⟩

theorem leaf_drive (k : Addr) (j : Fin 3) :
    i.starGate.leaf k j = driveLeaf ↔ k = [0] ∧ j = 1 := by
  simp only [leaf, driveLeaf, List.cons.injEq]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, Fin.ext (Nat.succ.inj h)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem drive_mem : driveLeaf ∈ i.starGate.ins ↔ i.doubled := by
  simp [mem_ins, leaf_drive, mem_keys]

end Fibre

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

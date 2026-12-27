module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plate

/-!
# Worker aggregation and socket layout

Given a worker tensor, we contract T copies to yield a tensor on rail ends.
Each copy has sockets for its rail allocation, tape segment, instruction
segment, and cables to and from each worker. Sum over cable contents; these
are the small volume of *blanket* bits from the plan.

Every socket family has an index set of base slots; each base holds H bits
indexed by lanes. This file fixes the format, also from the perspective of
the side and SIMD networks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params

open scoped Classical

variable (p : Params)

abbrev Worker := Fin p.T
abbrev EndPt := Fin p.k × Bool

/-- L literal bits per all workers. -/
def litSize := powS p.n 1 1 (-3/4) (1 - p.a)

/- Base slot counts (one unit per H bits). Eventually:
* rail H slots × H = P;
* tape H slots × H = D/T;
* instr H slots × H = B/T;
* lit H slots × H = L/T;
* cable H slots × H = P/(T 2^s).
-/

def railRows := powS p.n 1 0 (-1) (96/100 - p.a)
def tapeRows := powS p.n 1 0 (-1 - 1/8) (96/100 - p.a)
def instrRows := powS p.n 1 0 (-1 - 1/2) (96/100 - p.a)
def litRows := powS p.n 1 0 (-1 - 3/4) (96/100 - p.a)
def cableRows := powS p.n 1 (-1) (-1) (96/100 - p.a) / 2^p.s

abbrev RailBase := Fin p.railRows
abbrev TapeBase := Fin p.tapeRows
abbrev InstrBase := Fin p.instrRows
abbrev LitBase := Fin p.litRows
abbrev CableBase := Fin p.cableRows

/-- Rail slots per worker (per axis). -/
abbrev RailSlot := p.RailBase × p.Lanes
/-- Private sockets per worker: tape, instructions, cables (false outgoing). -/
abbrev AuxBase := p.TapeBase ⊕ (p.InstrBase ⊕ (Bool × p.Worker × p.CableBase))
abbrev PrivatePins := (p.AuxBase × p.Lanes) → Bool
/-- Worker kernel interface. -/
abbrev Kernel := (Rail p.k p.RailSlot × p.PrivatePins) → ℚ

/-- Full interfaces by lane. -/
abbrev TapeRows := p.Worker × p.TapeBase
abbrev InstrRows := p.Worker × p.InstrBase
abbrev LitRows := p.Worker × p.LitBase
abbrev CableRows := p.Worker × p.Worker × p.CableBase

abbrev Tape := p.Lanes → p.TapeRows → Bool
abbrev Instr := p.Lanes → p.InstrRows → Bool
abbrev Lits := p.Lanes → p.LitRows → Bool
abbrev Cables := p.Lanes → p.CableRows → Bool

/-- Initialization of one worker's private sockets. -/
def privateVal (tape : p.Tape) (instr : p.Instr) (c : p.Cables)
    (u : p.Worker) : p.PrivatePins
  | (.inl s, l) => tape l (u, s)
  | (.inr (.inl s), l) => instr l (u, s)
  | (.inr (.inr (false, v, s)), l) => c l (u, v, s)
  | (.inr (.inr (true, v, s)), l) => c l (v, u, s)

/-- External rails slightly fewer than sockets (TP−D per axis).
This is the Q-bundle count. -/
def extCount := p.T * ((p.railRows - p.tapeRows) * 2^p.rHi)

abbrev ExtSlot := Fin p.extCount × p.Low × p.Offset
abbrev Rails := Rail p.k p.ExtSlot

/-- Global socket Q-bundle slot (per endpoint). -/
abbrev RailQ := p.Worker × p.RailBase × p.Hi

/-- Optional external bundle label. `none` bit is activity flag. -/
abbrev LabelBit := Option (Fin (2*p.h))
abbrev Label := p.LabelBit → Bool

/-- Particular coding choice not important; rest of planner never needs to
interpret non-flag bits. -/
def readLabel (lab : p.Label) : Option (Fin p.extCount) :=
  if lab none then
    let b := (Fintype.equivFin _ (lab ∘ some)).val
    if h : b < p.extCount then some ⟨b, h⟩ else none
  else none

abbrev AssignBit := p.EndPt × p.RailQ × p.LabelBit
abbrev Assign := p.AssignBit → Bool

def assignLabel (y : p.Assign) (e : p.EndPt) (j : p.RailQ) : p.Label :=
  if (∑ s : p.RailQ, (y (e, s, none)).toNat) ≤ p.extCount then
    fun i ↦ y (e, j, i)
  else fun _ ↦ false

/-- Populate one worker's rail sockets from the external inputs. Spares
fixed to false. No well-formedness checks; e.g. two bundles could get the
same external rail bundle. Endpoint preserved. -/
def railVal (y : p.Assign) (x : p.Rails) (u : p.Worker) : Rail p.k p.RailSlot :=
  fun i d (s,hi,l,o) ↦
    match p.readLabel (p.assignLabel y (i,d) (u,s,hi)) with
    | none => false
    | some b => x i d (b,l,o)

/-- Assignment, instructions, tape fixed: aggregate worker contraction. -/
def agg (w : p.Kernel) (y : p.Assign) (i : p.Instr) (t : p.Tape) (x : p.Rails) : ℚ :=
  ∑ c : p.Cables, ∏ u : p.Worker, w (p.railVal y x u, p.privateVal t i c u)

/-! ## Static SIMD pin format -/

abbrev Static := ((p.EndPt × p.Worker × p.RailBase) ⊕ (p.TapeRows ⊕ p.LitRows))

def staticVal (y : p.Assign) (lit : p.Lits) (t : p.Tape) (x : p.Rails) (l : p.Lanes) :
    p.Static → Bool
  | .inl ((i,d), u, s) => p.railVal y x u i d (s,l)
  | .inr (.inl s) => t l s
  | .inr (.inr s) => lit l s

/-- Q-pins on the static SIMD interface. -/
abbrev StaticQ := p.Static × p.Hi


/-! ## Sizes -/

structure SocketSizes : Prop where
  railRows : p.railRows * p.H = p.P
  tapeRows : p.T * p.tapeRows * p.H = p.D
  instrRows : p.T * p.instrRows * p.H = p.B
  litRows : p.T * p.litRows * p.H = p.litSize
  cableRows : 2^p.s * (p.T * p.cableRows * p.H) = p.P
  tapeRows_le : p.tapeRows ≤ p.railRows

namespace SocketSizes

variable {p} (h : p.SocketSizes)
include h

open Fintype (card)

lemma rail : card p.RailSlot = p.P := by
  rw [Fintype.card_prod, Fintype.card_fin, p.card_lanes, h.railRows]

lemma tape : card p.TapeRows * p.H = p.D := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h.tapeRows]

lemma instr : card p.InstrRows * p.H = p.B := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h.instrRows]

lemma lit : card p.LitRows * p.H = p.litSize := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h.litRows]

lemma cable : 2^p.s * (card p.CableRows * p.H) = p.T * p.P := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← h.cableRows]
  ac_rfl

lemma ext : card p.ExtSlot + p.D = p.T * p.P := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Binary.card, Binary.card]
  unfold extCount
  change (p.T * ((p.railRows - p.tapeRows) * _)) * p.Q + p.D = _
  rw [mul_assoc, mul_assoc (p.railRows - _), ← h.tapeRows, ← h.railRows]
  change p.T * ((p.railRows - p.tapeRows) * p.H) + _ = _
  rw [mul_assoc, ← mul_add, ← add_mul, Nat.sub_add_cancel h.tapeRows_le]

lemma stat : card p.Static * p.H = 2*p.E + (p.D + p.litSize) := by
  rw [Fintype.card_sum, Fintype.card_sum, add_mul, add_mul, h.tape, h.lit]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  unfold E
  rw [← h.railRows]
  ac_rfl

lemma assign : card p.AssignBit * p.Q = 2*p.E * (2*p.h + 1) := by
  simp only [AssignBit, EndPt, RailQ, LabelBit, Fintype.card_prod, Worker, RailBase,
    Hi, Binary.card, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  rw [E, ← h.railRows, H]
  ac_rfl

end SocketSizes

/-! ## Side circuit specification -/

/-- For each public pin type P, a side circuit which universality-programs arbitrary
small tensors on SIMD pins. Its program consumes one tape. -/
def HasSide : Prop :=
  ∀ (P : Type) [Fintype P], Fintype.card P * p.H ≤ 4 * p.B →
    ∃ (f : p.Tape → (p.Lanes → P → Bool) → ℚ) (c : ℕ),
      c * p.H ≤ p.D * p.h ∧
      Sim c (fun z : p.Lanes → (p.TapeRows → Bool) × (P → Bool) ↦
        f (fun l ↦ (z l).1) (fun l ↦ (z l).2)) ∧
      ∀ g, Easy p.M g → ∃ t, f t = g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params

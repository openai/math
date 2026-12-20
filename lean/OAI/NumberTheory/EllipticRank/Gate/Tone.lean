module
public import Mathlib.Data.ZMod.ValMinAbs
public import OAI.NumberTheory.EllipticRank.Gate.Script
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Gems ANG Wind

namespace Stage
variable (t : Stage)

abbrev Lane := t.D ⊕ t.D

abbrev line (r : Shard) (l : t.stock.slot) : t.Lane → (t.Pair r).slot
  | .inl a => .inl (l,a)
  | .inr a => .inr (l,a)

abbrev pitch (r : Shard) {a : Shape (t.g r)}
    (i : t.RowLabel r) (z : a.slot) (v : a.Label) : t.R :=
  a.coord (v i) z

/-- One block of lanes, cyclic readings lifted to integers. -/
abbrev lineLift (r : Shard) (i : t.RowLabel r) (l : t.stock.slot)
    (v : (t.Pair r).Label) (a : t.Lane) : ℤ :=
  (t.pitch r (a := t.Pair r) i (t.line r l a) v).valMinAbs

end Stage

namespace Theater

variable (t : Theater) (r : Shard)

abbrev Reg (a : Shape (t.g r)) := t.Packet a.Label

/-- Cellwise type condition on a station packet. -/
def Tone (a : Shape (t.g r)) (p : t.Reg r a) : Prop :=
  ∀ (i : t.RowLabel r) (z : a.slot) φ,
  (∀ s ∈ t.site i.2 (a.cell z), φ (dir s) ≤ 0) →
  solo (Kit.st p.desk.2) t.frame (t.pitch r (a := a) i z ∘ p.signal) φ = 0

/-- Localized SKU quality required on output. -/
def Tuned (T : t.Item) (p : t.Reg r (t.Pair r)) : Prop :=
  t.Tone r _ p ∧
  ∀ i l, T.sku.Fit ((t.N : ℝ)^10) (t.s^5) p.desk.2 (t.lineLift r i l ∘ p.signal)

/-- Capacity guard for mask commitments. -/
def Limit (T : t.Item) (b : ℝ) : Prop :=
  ∀ p, t.Tuned r T p → t.Pe r p ≤ b

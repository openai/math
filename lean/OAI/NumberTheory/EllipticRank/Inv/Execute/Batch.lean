module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Piece
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s) (r : B.Play)

/-- Job or padding token. -/
abbrev Item (B : P.Book) (fast) := B.Job fast ⊕ P.C.Tok

variable {fast : Bool}

/-- Individual instruction. -/
@[implicit_reducible] def piece : Item B fast → P.Op :=
  Sum.elim s.job s.carry

def input : Item B fast → P.Cargo :=
  Sum.elim (fun j => j.trade.input.bag) (fun t => {t})

def output : Item B fast → P.Cargo :=
  Sum.elim (fun j => j.trade.output.bag) (fun t => {t})

def chargeItem : Item B fast → ℝ :=
  Sum.elim s.jobFee (fun _ => 0)

theorem piece_act : ∀ t : Item B fast, (s.piece t).Action s.mask (input t) (output t)
  | .inl _ => s.job_act _
  | .inr _ => s.carry_act _

variable (fast) (k : ℕ) (pad : SlotList P.C.Tok)

/-- k copies of job pool, plus padding items. -/
abbrev rack := SlotList.deck k (r.job fast) pad

/-- One fused instruction to process job copies while keeping padding. -/
@[implicit_reducible] def batch : P.Op :=
  .pi fun j => s.piece ((rack r fast k pad).slot j)

theorem rack_input :
    (rack r fast k pad).total input = k • r.load fast + pad.bag := by
  rw [rack,SlotList.total_deck,Book.Play.load,SlotList.bag_pi]; rfl

theorem rack_output :
    (rack r fast k pad).total output = k • r.unload fast + pad.bag := by
  rw [rack,SlotList.total_deck,Book.Play.unload,SlotList.bag_pi]; rfl

/-- Presents correct input and output cargo. -/
theorem batch_act :
    (s.batch r fast k pad).Action s.mask (k • r.load fast + pad.bag)
      (k • r.unload fast + pad.bag) := by
  rw [← rack_input, ← rack_output]
  exact Op.action_pi _ (fun j => s.piece_act ((rack r fast k pad).slot j))

theorem rack_fee :
    (rack r fast k pad).total s.chargeItem = if fast then 0 else k * s.resets r := by
  rw [rack,SlotList.total_deck,nsmul_eq_mul]
  change (k : ℝ) * (r.job fast).total s.jobFee + pad.total (fun _ => 0) = _
  rw [SlotList.total_const,smul_zero,add_zero]
  cases fast
  · rfl
  · simp [SlotList.total]

theorem rack_size (hi : k ≤ P.s.T^30) (sz : pad.size ≤ P.s.T^40) :
    (rack r fast k pad).size ≤ P.s.T^50 := by
  rw [rack,SlotList.size_deck]
  pay (products := 2) [hi,sz,r.job_size fast]

/-- Batch net-risk bound with reset charges (zero for fast), plus slack. -/
theorem batch_cover (hi : k ≤ P.s.T^30)
    (on : B.On pad.bag) (sz : pad.size ≤ P.s.T^40) :
    s.Covered (s.batch r fast k pad) (if fast then 0 else k * s.resets r) := by
  rw [← s.rack_fee r fast k pad]
  apply fusion _ _ (rack_size _ _ _ _ hi sz)
  exact SlotList.all_deck k (r.job fast) pad (fun t => s.Priced (s.piece t) (s.chargeItem t))
    (fun _ => s.priced_job _) (fun j => s.priced_carry (.inl (on _ (pad.slot_mem j))))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

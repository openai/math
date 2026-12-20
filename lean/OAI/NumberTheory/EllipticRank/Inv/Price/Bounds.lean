module

public import OAI.NumberTheory.EllipticRank.Inv.API.WalletSlots
public import OAI.NumberTheory.EllipticRank.Inv.API.DPI
public import OAI.NumberTheory.EllipticRank.Inv.Pay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w) {c d : Ctx P.W.Sym}

include hw

theorem zero_right (v) (x : Tape c (P.K.ports v))
    (h : w.Has (c.toSlotList.prod d.toSlotList)) :
    w.q.fare v (x.prod (0 : Tape d _)) = w.q.fare v x :=
  hw.noop v x.block d h

theorem zero_left (v) (x : Tape d (P.K.ports v))
    (h : w.Has (c.toSlotList.prod d.toSlotList)) :
    w.q.fare v ((0 : Tape c _).prod x) = w.q.fare v x :=
  ((Block.prod_comm (.noop c) x.block).cost hw.invariant).trans
    (hw.noop _ _ _ h.swap)

theorem cost_nil (v) : w.q.cost v .nil = 0 :=
  (hw.core _ (show w.Has (Block.nil (P := P.K.ports v)).c.toSlotList from w.has_nil)).zero v

theorem cold_nil : w.cold .nil = 0 := hw.cost_nil _

theorem cold_same {A B : Cold P} (h : A.Same B) : w.cold A = w.cold B :=
  h.cost hw.invariant

/-- Cold subadditivity: stitch two tapes each leaving the other context idle. -/
theorem fare_sub (x : Tape c Clock.dry) (y : Tape d Clock.dry)
    (h : w.Has (c.toSlotList.prod d.toSlotList)) :
    w.q.fare none (x.prod y) ≤ w.q.fare none x + w.q.fare none y := by
  have t := (hw.core (c.prod d) h).merge (v := none)
    (Tape.prod_stitch (Tape.stitch_zero x) (Tape.zero_stitch y))
  rwa [hw.zero_right _ _ h, hw.zero_left _ _ h] at t

theorem cold_sub (A B : Cold P)
    (h : w.Has (A.slots.prod B.slots)) :
    w.cold (A.prod B) ≤ w.cold A + w.cold B :=
  hw.fare_sub A.tape B.tape h

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

namespace OAI.NumberTheory.EllipticRank.Gems.Block

variable {W : Type*} {α : W → Type} {P : OAI.NumberTheory.RankCircuits.Flow.Ports}
variable {ι : Type} [Fintype ι]

/-- Compare a function on blocks by checking increments, under a
bag bound. -/
theorem sum_compare (A : ι → Block α P) (f : Block α P → ℝ) (g : ι → ℝ)
    (congr : ∀ X Y : Block α P, X.Same Y → f X = f Y)
    (step : ∀ (i : ι) (X : Block α P),
      (X.slots.prod (A i).slots).bag ≤ (pi A).slots.bag →
      f (X.prod (A i)) ≤ f X + g i) :
    f (pi A) ≤ f nil + ∑ i, g i := by
  classical
  suffices h : ∀ (s : Finset ι) (X : Block α P), X.pile = ∑ i ∈ s, (A i).pile →
      X.slots.bag ≤ (pi A).slots.bag → f X ≤ f nil + ∑ i ∈ s, g i from
    h _ _ (pi_pile _) le_rfl
  intro s
  induction s using Finset.induction with
  | empty =>
    intro X e _
    rw [Finset.sum_empty] at e ⊢
    rw [congr X _ (pile_eq.mp (e.trans nil_pile.symm)),add_zero]
  | @insert i s hi ih =>
    intro X e b
    let Y := (∑ j ∈ s, (A j).pile).out

    have ey : Y.pile = _ := Pile.pile_out _
    have r : X.Same (Y.prod (A i)) := pile_eq.mp (by
      rw [e,Finset.sum_insert hi,prod_pile,ey,add_comm])
    rw [r.bag,slots_prod] at b
    rw [congr X _ r, Finset.sum_insert hi,add_comm (g i), ← add_assoc]
    refine (step _ _ b).trans (add_le_add (ih Y ey ?_) le_rfl)
    exact le_trans (by rw [SlotList.bag_prod]; exact le_self_add) b

theorem sum_lower (A : ι → Block α P) (f : Block α P → ℝ) (g : ι → ℝ)
    (congr : ∀ X Y : Block α P, X.Same Y → f X = f Y)
    (step : ∀ (i : ι) (X : Block α P),
      (X.slots.prod (A i).slots).bag ≤ (pi A).slots.bag →
      f X + g i ≤ f (X.prod (A i))) :
    f nil + ∑ i, g i ≤ f (pi A) := by
  have h := sum_compare A (fun X => -f X) (fun i => -g i)
    (fun X Y h => congrArg _ (congr X Y h))
    (fun i X b => by rw [← neg_add]; exact neg_le_neg (step i X b))
  rwa [Finset.sum_neg_distrib, ← neg_add, neg_le_neg_iff] at h

end OAI.NumberTheory.EllipticRank.Gems.Block

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet} {ι : Type} [Fintype ι]

/-- Cold price of juxtaposition at most sum. -/
theorem cold_pi (hw : Sound E w) (A : ι → Cold P) (h : w.Has (Block.pi A).slots) :
    w.cold (.pi A) ≤ ∑ i, w.cold (A i) := by
  have t := Block.sum_compare A w.cold (fun i => w.cold (A i))
    (fun _ _ => hw.cold_same)
    (fun _ _ b => hw.cold_sub _ _ (h.sub b))
  rwa [hw.cold_nil,zero_add] at t

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound

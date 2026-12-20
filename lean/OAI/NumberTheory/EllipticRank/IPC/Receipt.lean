module

public import OAI.NumberTheory.EllipticRank.IPC.Stock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

def blanks (l : P.Lot) := l.total (fun s => if owned s then 0 else (1 : ℝ))

lemma blanks_le (l : P.Lot) : blanks l ≤ l.size := by
  unfold blanks SlotList.total
  calc
    _ ≤ ∑ _i : l.I, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by dsimp; split <;> simp)
    _ = _ := by simp [SlotList.size]

lemma toll_nn (s : P.W.Slot) : 0 ≤ toll s := by
  cases s with
  | aux => exact P.cost_nn _
  | key k =>
    simp only [toll]
    cases k.stamp.source
    · exact le_refl (0:ℝ)
    · exact P.cost_nn _

structure Receipt (w : P.Wallet) (l : P.Lot) (u : P.Wallet) : Prop extends w.Move l u where
  papers : u.ink ≤ w.ink + blanks l

namespace Receipt
variable {w u v : P.Wallet} {l m n : P.Lot} {t : P.Port} {hero : Bool}

lemma with_mint (r : Receipt w l u) (g : w.Mint u t hero 1)
    (h : w.Has (l.prod m)) : u.Has ((SlotList.single (.key t)).prod m) := by
  intro k nt
  have s := h k nt
  have a := r.shelf k
  rw [needs_prod] at s
  rw [needs_prod,needs_single]
  split
  · next e =>
      cases Catalog.Slot.key.inj e
      have f := g.fresh
      have c := g.copies
      omega
  · omega

lemma with_mint_extra (r : Receipt w l u) (g : w.Mint u t hero 1)
    (h : w.Has ((l.prod m).prod n)) :
    u.Has (((SlotList.single (.key t)).prod m).prod n) := by
  suffices s : w.Has (l.prod (m.prod n)) by

    exact (r.with_mint g s).of_bag (by simp [SlotList.bag_prod,add_assoc])
  exact h.of_bag (by simp [SlotList.bag_prod,add_assoc])

lemma then_mint (r : Receipt w l u) (g : w.Mint u t hero 1)
    (s : Receipt u ((SlotList.single (.key t)).prod m) v) :
    w.Move (l.prod m) v where
  shelf k := by
    have a := r.shelf k
    have b := s.shelf k
    rw [needs_prod]
    rw [needs_prod,needs_single] at b
    split at b
    · next e =>
        cases Catalog.Slot.key.inj e
        rw [g.fresh]
        exact Nat.zero_le _
    omega
  ink := by
    refine s.papers.trans ((add_le_add_left r.papers _).trans ?_)
    rw [add_assoc]
    refine add_le_add le_rfl (le_trans ?_ (blanks_le _))
    have own : owned (P := P) (.key t) := Port.not_native_of_source g.source
    simp [blanks,SlotList.total_prod,SlotList.total_single,own]
  spent := by
    refine s.spent.trans ((add_le_add_left r.spent _).trans ?_)
    simp [Lot.bill,SlotList.total_prod,SlotList.total_single,toll,g.source,add_assoc]
  cold A h :=
    (s.cold A (r.with_mint_extra g h)).trans (r.cold A (by
      intro k n; have u := h k n
      simp only [needs_prod] at u ⊢
      omega))
  wire b i h :=
    (s.wire b i (r.with_mint_extra g h)).trans (r.wire b i (by
      intro k n; have u := h k n
      simp only [needs_prod] at u ⊢
      omega))

end Receipt
end Expedition
end OAI.NumberTheory.EllipticRank.IPC

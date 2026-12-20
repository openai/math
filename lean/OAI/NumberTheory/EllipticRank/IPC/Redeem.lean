module

public import OAI.NumberTheory.EllipticRank.IPC.Entropy
public import OAI.NumberTheory.EllipticRank.IPC.Fresh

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

namespace Stage

variable {S : D.Stage}

lemma draw_owned {l : P.Lot} (h : Enough S.box l) (k : l.All owned) :
    ∃ x : D.Draw l, x.box ⊆ S.box := by
  apply inject_draw
  intro s
  by_cases o : owned s
  · exact enough_iff.mp h s o
  · rw [wanted_zero (l := l) (s := s) (fun i e => o (e ▸ k i))]
    exact Nat.zero_le _

lemma State.with_noise (R : D.Ready) (g : S.State)
    (c : Ctx P.W.Sym) (x : D.Draw c.toSlotList) (m : x.box ⊆ S.box)
    (b : Ctx P.C.Sym) (z : D.Fresh b.toSlotList) (d : Disjoint S.τ.roots z.roots)
    {F : Type} (f : c.Ω × b.Ω → F) :
    S.wallet.q.ent (c.prod (P.supply.ctx b)) f =
      (S.τ.enlarge z.roots).H (S.foot + tap z.sym) (fun w => f (x.read c w, D.label b z w)) := by
  have h := import_supply z d
  have G := (g.model R).more (S.opens h)
  let sep := (g.toSafe.dis h).mono_left m
  let y : D.Draw (c.prod (P.supply.ctx b)).toSlotList := x.pair (importTag z) sep
  have a : y.box ⊆ (S.plus (importTag z).box).box :=
    (x.pair_box _ sep).le.trans (Finset.union_subset_union m le_rfl)
  rw [G.ent _ f y a, g.toSafe.import_H R z d (Live.map (y.live (c.prod (P.supply.ctx b)) a) f)]
  unfold y
  rw [Draw.read_pair, import_label]
  rfl

open scoped BigOperators

lemma State.cash (R : D.Ready) (g : S.State)
    (b : P.Bill) (length : (b.coupons.size : ℝ) ≤ P.s.H)
    (held : b.target.l.All fun k => ¬ k.Native) (has : S.wallet.Has b.target.slots) :
    P.s.L * S.wallet.q.full b.target -
    2 * P.s.L * b.ticket.ask P.supply S.wallet.q b.target - b.ticket.S - b.fee ≤
      S.wallet.spent := by
  obtain ⟨x,m⟩ := draw_owned (S := S) ((S.wallet_has _).mp has) (fun i => held i)
  obtain ⟨z,d⟩ := Batch.exists_fresh (fun i => D.raw (b.ticket.noise.slots.slot i)) S.τ.roots
  have q := R.cash _ b.accept length S.τ g.earned g.y _ g.good _
    (x.typed_beam b.target R g.toSafe m) (x.live_beam b.target m) z d
  have e : b.ticket.ask P.supply S.wallet.q b.target =
      𝔼 t, (S.τ.enlarge z.roots).H (S.foot + tap z.sym)
        (fun w r => b.ticket.test t (x.beam b.target w r, D.label b.ticket.noise.ctx z w r)) :=
    Finset.expect_congr rfl fun t _ =>
      g.with_noise R b.target.ctx x m b.ticket.noise.ctx z d
        (fun u r => b.ticket.test t (u.1 r,u.2 r))
  rw [e, (g.model R).full b.target x m]
  exact q

lemma State.spent (R : D.Ready) (g : S.State) : 0 ≤ S.wallet.spent := by
  let l := SlotList.nil (Coupon P.C P.roll)
  let c := Coupon.pi l.slot
  have len : (l.size : ℝ) ≤ P.s.H := by simpa [l,SlotList.size_nil] using P.s.H_pos.le
  let X (i : l.I) : E.Ω → (l.slot i).src.Label := 0
  let x : E.Ω → c.src.Label := fun w r i => X i w r
  have const (w v) : x w = x v := rfl
  have live : S.τ.Live S.foot x := .le (Test.exact_le.mpr (fun w v _ => const w v))
  obtain ⟨z,d⟩ := Batch.exists_fresh (fun i => D.raw (c.noise.slots.slot i)) S.τ.roots
  have q := R.cash l SlotList.all_nil len S.τ g.earned g.y _ g.good x
    (R.works.typed_pi (x := X) (fun i => Empty.elim i)) live z d
  have zero (t) :
      (S.τ.enlarge z.roots).H (S.foot + tap z.sym)
        (fun w r => c.test t (x w r,D.label c.noise.ctx z w r)) = 0 :=
    (g.good.enlarge (z.good 0) d).H_zero (fun _ _ => funext fun _ => funext fun i => Empty.elim i)
  have score : c.S = 0 := by
    change ∑ i, (l.slot i).S = 0
    exact Finset.sum_eq_zero (fun i => Empty.elim i)

  change P.s.L * S.τ.H S.foot x -
      2 * P.s.L * (𝔼 t, (S.τ.enlarge z.roots).H (S.foot + tap z.sym)
        (fun w r => c.test t (x w r,D.label c.noise.ctx z w r))) -
      c.S - (SlotList.nil _).total _ ≤ S.wallet.spent at q
  simpa only [zero,g.good.H_zero const,score,SlotList.total_nil,Finset.expect_const_zero,
    mul_zero,sub_zero] using q

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC

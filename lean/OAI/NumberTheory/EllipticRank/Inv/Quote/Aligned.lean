module

public import OAI.NumberTheory.EllipticRank.Inv.API.Sums

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Seal
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Mapped

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

/-- Agrees on Small cold contexts with the wallet through the mask. -/
def Aligned (s : Seal W B) (x : State W) (p : P.Table) : Prop :=
  ∀ (A : P.QueryBlock), B.Small A.slots → p.cost none A = x.value s.mask A

namespace Aligned

variable {p : P.Table} (e : s.Aligned x p) (n : s.Near x)
variable {α K I : Shape P.g}
include e

theorem diff (a b : Bundle P.C.tokens α) (h : B.Small (a.slots.prod b.slots)) :
    p.diff a b = x.w.q.diff (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.diff b) (by rwa [Bundle.slots_diff])).trans (x.sound.cold_same (s.mask.map_diff ..))

theorem proj (a : Bundle P.C.tokens (K.prod I)) (h : B.Small a.slots) :
    p.proj a = x.w.q.proj (s.mask.portfolio a) :=
  e (a.proj 0 1) h

theorem minusK (a : Bundle P.C.tokens (K.prod I)) (b : Bundle P.C.tokens K)
    (h : B.Small (a.slots.prod b.slots)) :
    p.minusK a b = x.w.q.minusK (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.minusK b) (by rwa [Bundle.slots_minusK])).trans (x.sound.cold_same (s.mask.map_minusK ..))

theorem minusI (a : Bundle P.C.tokens I) (b : Bundle P.C.tokens (K.prod I))
    (h : B.Small (a.slots.prod b.slots)) :
    p.minusI a b = x.w.q.minusI (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.minusI b) (by rwa [Bundle.slots_minusI])).trans (x.sound.cold_same (s.mask.map_minusI ..))

theorem ask (d : Coupon P.C P.roll) (a : Bundle P.C.tokens d.src)
    (h : B.Small (a.slots.prod (d.noise.slots.map P.C.offer.slot))) :
    d.ask P.C.offer p a = d.ask P.supply x.w.q (s.mask.portfolio a) := by
  rw [Coupon.ask_eq,Coupon.ask_eq]
  exact Finset.expect_congr rfl (fun t _ => (e (d.saw P.C.offer a t) (by rwa [Coupon.slots_saw])).trans
    (x.sound.cold_same (s.mask.map_saw d a t)))

theorem rate (u : P.C.tokens.Slot) (h : u.All B.Visible) :
    p.rate u = x.w.q.rate (s.mask.play.slot u) := by
  have l := e ((Ctx.single _ u).tap 1 id) (Cabinet.small_single h)
  cases u <;> exact l

theorem rkey {t} (h : B.Visible t) :
    p.rkey t = x.w.q.rkey (s.mask.port t) :=
  e.rate (.key t) h

/-- Near-additivity on cold joint tickets by stabilization and peeling. -/
theorem joint {j} (hj : j ∈ B.joints) (cold : j.v = none) (n : s.Near x) :
    j.Adds p := by
  have b := j.size
  cases j; cases cold
  rename_i list _ _ _ _
  have a i : list.slot i ∈ B.atoms none := B.joint_atom hj i
  change list.size ≤ _ at b
  change |p.cost none (.pi list.slot) - ∑ i, p.cost none (list.slot i)| ≤ _
  rw [e _ (B.small hj),Finset.sum_congr rfl (fun i _ => e _ (B.atom (a i)).toSmall)]
  exact (n.atoms a (show list.size ≤ _ by pay [b])).trans (by pay)

include n

theorem rate_err (u : P.C.tokens.Slot) (h : u.All B.Visible) :
    |p.rate u - wrate (s.mask.play.slot u)| ≤ 1 / (P.s.T : ℝ)^500 := by
  rw [e.rate u h]
  exact (x.sound.rate_range _ (n.ready.has (Cabinet.small_single h).fits
    (by rw [SlotList.size_single]; pay))).trans (n.ready.slot_err u h)

theorem fresh (a : P.C.Slot) :
    |p.rate (P.C.offer.slot a) - P.rate a| ≤ (P.s.M : ℝ)⁻¹ := by
  have b := e.rate_err n _ (B.visible_offer a)
  rw [s.mask.offer] at b
  cases a <;> exact b.trans (by pay)

theorem tag_err {t} (h : B.Visible t) :
    |p.rkey t - (s.mask.tag t).rate| ≤ 1 / (P.s.T : ℝ)^500 :=
  e.rate_err n (.key t) h

/-- Summed key prices match portfolio rate up to small error. -/
theorem wr_err (a : Bundle P.C.tokens α) (h : B.Small a.slots) :
    |a.l.total p.rkey - wr (s.mask.portfolio a)| ≤ 1 / (P.s.T : ℝ)^400 :=
  (total_err (l := a.l) (g := fun t => (s.mask.tag t).rate)
    (fun i => e.tag_err n (h.fits i))).trans
      (by change (a.slots.size : ℝ) * _ ≤ _; pay [h.size])

theorem cap {t} (h : B.Visible t) : p.rkey t ≤ t.shape.vol := by
  rw [e.rkey h]; exact n.ready.cap h

theorem diag {t} (h : B.Visible t) :
    p.diff (.single P.C.tokens t) (.single P.C.tokens t) ≤ p.rkey t + P.s.slack t.shape.vol := by
  have g := (Cabinet.small_key h).fits
  rw [e.diff (.single P.C.tokens t) (.single P.C.tokens t)
    ⟨by simp only [slot_simp]; pay, by simpa only [slot_simp] using g.prod g⟩]
  exact (n.ready.diag h).trans (by pay [e.tag_err n h,t.shape.vol_nonneg])

/-- Cut tickets via split witnesses in the snapshot. -/
theorem cut {f} (hf : B.Knows f) : Cut p f := by
  have hk : B.Visible f.k := .inl hf
  have hi : B.Visible f.i := .inl (hf.child true)
  have k := n.ready.witness hf false
  have i := n.ready.witness hf true
  have kr := k.rate
  have ir := i.rate
  rw [ite_eq_right Bool.false_ne_true] at kr
  rw [ite_eq_left rfl] at ir
  have ek := e.tag_err n hk
  have ei := e.tag_err n hi
  have en := e.wr_err n _ hf.small
  change |f.src.total p.rkey - _| ≤ _ at en
  have v := f.shape.vol_nonneg
  have size : f.input.slots.size ≤ _ := hf.good.size
  refine ⟨?_,?_,?_,?_⟩
  · rw [e.proj _ hf.small]
    pay [ir,ei]
  · pay [en,ek,ei,kr,ir]
  · rw [e.minusK]
    · exact (k.kernel rfl).trans (by pay [en,v, Shape.vol_eq_of_iso f.e])
    · refine ⟨?_,hf.small.fits.prod (Cabinet.small_key hk).fits⟩
      change (f.input.slots.prod (.single (.key f.k))).size ≤ _
      rw [SlotList.size_prod,SlotList.size_single]
      pay [size]
  · rw [e.minusI]
    · exact (i.image rfl).trans (by pay [ei,v, Shape.vol_eq_of_iso f.e])
    · refine ⟨?_,(Cabinet.small_key hi).fits.prod hf.small.fits⟩
      rw [SlotList.size_prod]
      change (SlotList.single (.key f.i : P.C.tokens.Slot)).size + _ ≤ _
      rw [SlotList.size_single]
      pay [size]

theorem upper (c : Ctx P.C.tokens.Sym) (small : B.Small c.toSlotList)
    {r : c.I → ℝ} (h : ∀ i, |r i| ≤ 1) :
    p ⟨c, none, r, 0⟩ ≤ (∑ i, r i * p.rate (c.slot i)) + (P.s.M : ℝ)⁻¹ := by
  let a := s.mask.play.ctx c
  refine (e ⟨c,r,0⟩ small).le.trans ((x.sound.blank_bound a
    (n.ready.has small.fits (by pay [small.size])) r h).trans ?_)
  change ∑ i, (r i * wrate (s.mask.play.slot (c.slot i)) + werr (s.mask.play.slot (c.slot i))) ≤ _
  refine (sum_add_err (g := fun i => r i * p.rate (c.slot i)) (r := 1 / (P.s.T : ℝ)^400) ?_).trans
    (add_le_add le_rfl (by change (c.toSlotList.size : ℝ) * _ ≤ _; pay [small.size]))
  intro i
  pay (products := 2) [e.rate_err n _ (small.fits i),h i,n.ready.slot_err _ (small.fits i)]

end Aligned
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

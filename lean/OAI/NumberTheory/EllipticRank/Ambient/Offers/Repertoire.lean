module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Headliner
public import OAI.NumberTheory.EllipticRank.Rebase.Budget

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable (z : Playhouse) {s : Slot} {x : ℝˢ} {A : z.Col}

theorem width_size (v : View) (hx : (z.raw v).Width x) : z.Size x := by
  trop only [hx,(z.raw v).gaps_d]

theorem cheap_handy (v : View) (ha : (z.raw v).CheapB A) : z.Handy A := by
  change (z.raw v).priceB A ≤ _
  trop only [ha,(z.raw v).gaps_d]

theorem live_spot (v : View) (h : (z.raw v).Live s) : z.Spot s := by
  trop only [h,(z.raw v).gaps_d]

theorem extra_spot (v : View) (h : (z.raw v).Extra s) : z.Spot s := by
  unfold Params.Extra at h
  trop only [h,(z.raw v).gaps_bigger]

-- `ticketNo` and `seat` here are just for the column indexing (not
-- indexing menu items or aperture seats).
@[internal] def ticketNo : z.Pod ⟶ᵢ Quota :=
  ★[P := z.p, e := z.pad](Fin.cast e)

@[internal] def seat : Quota ⟶ᵢ z.Pod :=
  ★[P := z.p, e := z.pad](Fin.cast e.symm)

@[simp] theorem ticket_seat (j) : z.ticketNo (z.seat j) = j := by pstd; simp
@[simp] theorem seat_ticket (j) : z.seat (z.ticketNo j) = j := by pstd; simp

variable (c : Quote) (a : z.high.Cart)

@[internal] def cart : Advert z :=
  ★[P := z.p, t := z.ticketNo](⟨fun _ => c.x,c.y,c.s,fun j => a (t j)⟩)

@[simp] theorem cart_x (j) : (z.cart c a).x j = c.x := by pstd; rfl
@[simp] theorem cart_y : (z.cart c a).y = c.y := by pstd; rfl
@[simp] theorem cart_s : (z.cart c a).s = c.s := by pstd; rfl
@[simp] theorem cart_A (j) : (z.cart c a).A j = a (z.ticketNo j) := by pstd; rfl

variable {c a}

theorem cart_fit (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).Fit := by
  simp only [Advert.Fit, cart_x, cart_y, cart_s, cart_A]
  have s := z.live_spot .high hc.live
  obtain ⟨x,y⟩ := hc.wide rfl
  have sy := z.width_size .high y.1
  exact ⟨fun _ => z.width_size .high x.1, sy.1,sy.2,s.1,s.2.1,s.2.2,
    fun _ => z.cheap_handy .high ((ha _).cheap hc y)⟩

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting

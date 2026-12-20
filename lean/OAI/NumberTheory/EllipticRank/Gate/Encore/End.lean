module
public import OAI.NumberTheory.EllipticRank.Gate.Encore.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Arrow Housing

namespace Chorus
variable {q} {p : t.Price r} {F : t.Frame r} (k : q.Chorus p F)

open Mark

abbrev Lot (q : Play t r) (c : Ctx (Names t r)) :=
  (t.lab r).Batch (fun i : c.I => Kit.st (q.cast.packet (.key (.mark (c.slot i)))).desk.2)

section
open Lyric (Col ctx)

variable {a b c d : t.stock.Table}

include k

/-- Echo from response estimate: choose fresh seats, play the issues,
apply report bound. -/
lemma echo (L : Lyric (t.S r)) (X Y : t.Mark)
    (ha : Gate t.stock a) (hb : Gate t.stock b) (hc : Gate t.stock c) (hd : Gate t.stock d)
    (err : ℝ) (play : ∀ s (dis : Disjoint F.τ.roots s)
      (x : q.roleSeat X) (y : q.roleSeat Y) (hx : x.root ∈ s) (hy : y.root ∈ s),
      (k.sing dis Y y hy + (k.band dis).response L a b c d (k.sing dis X x hx)).H +
        6*t.s^5 ≤ (t.lyr r p).rate Y + err) :
    L.Echo (t.lyr r p) err X Y (gate a) (gate b) (gate c) (gate d) := by
  let row := ctx (t.S r) (Col.tuple X Y (gate a) (gate b) (gate c) (gate d))
  obtain ⟨z,dis⟩ : ∃ z : Lot q row, Disjoint F.τ.roots z.roots := Batch.exists_fresh _ _
  let w (i) := k.sing dis (row.slot i) (z.seat i) (z.mem i)
  have len : row.size ≤ t.I.M^5 := by
    change Fintype.card Col ≤ _
    rw [show Fintype.card Col = 6 by decide]
    gpay t
  unfold Lyric.Echo Lyric.ent
  rw [k.ent row len z dis]
  change (Band.render L (w .x) (w .y) (w .a) (w .b) (w .c) (w .d)).H ≤ _
  let g (a) (i) := (k.band dis).graph a (w i).fst
  rw [show w .a = g a .a from k.sing_graph dis ha (z.seat .a) _,
      show w .b = g b .b from k.sing_graph dis hb (z.seat .b) _,
      show w .c = g c .c from k.sing_graph dis hc (z.seat .c) _,
      show w .d = g d .d from k.sing_graph dis hd (z.seat .d) _]
  apply ((k.band dis).render_cap L ha hb hc hd _ _ _ _ _ _).trans
  rw [add_assoc,add_assoc]
  exact add_le_add le_rfl (play _ dis (z.seat .x) (z.seat .y) (z.mem .x) (z.mem .y))

lemma quiet (L : Lyric (t.S r)) (X Y : t.Mark)
    (ha : Gate t.stock a) (hb : Gate t.stock b) (hc : Gate t.stock c) (hd : Gate t.stock d)
    (play : ∀ {F : t.Frame r} (o : F.Band), o.Quiet L a b c d) :
    L.Echo (t.lyr r p) t.s X Y (gate a) (gate b) (gate c) (gate d) := by
  apply k.echo L X Y ha hb hc hd
  intro s dis x y hx hy
  rw [← k.rate dis Y y hy]
  apply (add_le_add ((Track.triangle ..).trans
    (add_le_add le_rfl (play (k.band dis) _))) le_rfl).trans
  rw [add_assoc]
  exact add_le_add le_rfl (by gpay t)

end

include k

/-- Chorus gives ARROW commitments. -/
theorem voice [WAPI] [PrismAPI] (h : t.toTheater.House) : t.Voice r p where
  graph _ := k.graph
  active _ _ := k.active (h.atSpace _)
  playAdd _ _ a b c := k.quiet _ _ _ a b c a (fun o => o.quiet_add)
  lane _ L a := k.quiet _ _ _ a a a a (fun o => o.quiet_lane L)
  post _ _ s a b := k.quiet _ _ _ a b a a (fun o => o.quiet_post s)
  pre _ _ s b a := k.quiet _ _ _ a b a a (fun o => o.quiet_pre s)
  missing _ a m := k.quiet _ _ _ a a a a (fun o => o.quiet_missing m)
  square _ _ _ _ a b c d eq := k.quiet _ _ _ a b c d (fun o => o.quiet_square a b c d eq)
  keeps _ a u _ lim := by
    apply k.echo _ _ _ a a a a
    intro s dis x y hx hy
    rw [Band.response_mask,← add_assoc,add_sub_cancel]
    apply (add_le_add (Poster.fee h.estate
      (poster_play h.estate (k.sealed dis h.estate u x hx) (k.band dis) a)
      (k.sealed dis h.estate u y hy) lim) le_rfl).trans
    rw [add_assoc]
    exact add_le_add le_rfl (by gpay geometry t)
  keepsSlot s hs u b lim := by
    let c := Ctx.single (Names t r) (mask (some u))
    have len : (c.prod c).size ≤ t.I.M^5 := by
      change Fintype.card (Unit ⊕ Unit) ≤ _
      rw [Fintype.card_sum,Fintype.card_unit]
      gpay t
    obtain ⟨z,d⟩ : ∃ z : Lot q (c.prod c), Disjoint F.τ.roots z.roots :=
      Batch.exists_fresh _ _
    dsimp only [PlainSum]
    rw [k.ent _ len z d]
    exact (Poster.fee h.estate
      (poster_slot (k.sealed d h.estate u (z.seat (.inl ())) (z.mem _)) hs)
      (k.sealed d h.estate u (z.seat (.inr ())) (z.mem _)) lim).trans
        (add_le_add le_rfl (by gpay geometry t))

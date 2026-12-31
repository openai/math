module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Cover
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Bracket

/-!
# Lease clauses

A lease allows a bag to act as a passive pad during lower-priced campaigns.
An exposed bag needs additionally a report on its size modulo baggage.
We also ask that its port be sandwiched in the ambient anchor range.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab _root_.Filter Grant

variable {d : Drum} {A T R : Line} {σ : ℝ}

def Thin (r : Seats d A) :=
  ∃ u, home.M 0.4031 u ∧ ∀ᶠ k in home.f, (d.P k).Fine (r k) (u k)

structure Quiet (t : ℝ) (r : Seats d A) : Prop where
  thin : Thin r
  low : home.N t (fun k => (d.P k).fee (r k))

abbrev nodes (x : Carton d A) : Seats d (fun k => (x k).slots) := fun k => (x k).node

abbrev duoSeat (r : Seats d A) (q : Seats d T) : Seats d (fun k => wire (A k × T k)) :=
  fun k => tandem (r k) (q k)

/-- Literal: quiet at price t. -/
abbrev Care (t : ℝ) (x : Carton d A) := Quiet t (nodes x)

variable {r : Seats d A} {q : Seats d T}

lemma Thin.pair (hr : Thin r) (hq : Thin q) : Thin (duoSeat r q) :=
  let ⟨_,a,b⟩ := hr
  let ⟨_,c,e⟩ := hq
  ⟨_,a.add c,(b.and e).mono fun k ⟨x,y⟩ => (d.rules k).tens x y⟩

lemma Thin.zero : Thin (d := d) (A := A) (fun _ => 0) :=
  ⟨_,.const 0,.of_forall fun k => (d.rules k).zero _⟩

lemma Thin.fine (hr : Thin r) (h : 0.4031 < σ) :
    ∀ᶠ k in home.f, (d.P k).Fine (r k) (yard σ k 1) :=
  let ⟨_,a,b⟩ := hr
  (b.and (a.fits_yard (by norm_num) h)).mono fun k ⟨b,a⟩ => (d.rules k).widen b a

lemma Thin.studio (hr : Thin r) (h : 0.4031 < σ)
    {b a : Bands d} {w : Belts b a} (hw : Valid w (yard σ)) {v : Grant home}
    (hv : v.Pays fun k => yard σ k (-100)) :
    Studio v w (yard σ) r where
  floor := hv
  rates := (hw.and (hr.fine h)).mono fun k ⟨b,a⟩ =>
    (d.rules k).rates b ((d.rules k).widen a (le_mul_of_one_le_left ((yard _ _).nn _) (by norm_num)))

lemma Covers.sends {v : Grant home} {x : Carton d A} {y : Carton d T} {z : Carton d R}
    {b a : Bands d} {w : Belts b a} {f : Cells b A T}
    (c : Covers v w x y z (fun k i => f k ((w k).l i)))
    (hx : Thin (nodes x)) (hy : Thin (nodes y)) (hz : Thin (nodes z))
    (s : 0.4031 < σ) (hw : Valid w (yard σ)) (hv : v.Pays fun k => yard σ k (-100))
    (e : ∀ᶠ k in home.f, (w k).Reverse (yard σ k)) :
    Sounds v x y b f :=
  c.back (p := nodes x) ((hx.pair (hx.pair (hy.pair hz))).studio s hw hv) e

namespace Quiet

lemma zero : Quiet (d := d) (A := A) σ (fun _ => 0) where
  thin := .zero
  low := Run.N.zero.congr (.of_forall fun k => ((d.rules k).fee_zero _).symm)

lemma pair (hr : Quiet σ r) (hq : Quiet σ q) : Quiet σ (duoSeat r q) where
  thin := hr.thin.pair hq.thin
  low :=
    let ⟨_,_,a⟩ := hr.thin
    let ⟨_,_,b⟩ := hq.thin
    (hr.low.add hq.low).congr ((a.and b).mono fun k ⟨x,y⟩ => ((d.rules k).fee_tens x y).symm)

lemma weaken (hr : Quiet σ r) {t} (h : t ≤ σ) : Quiet t r :=
  ⟨hr.thin,hr.low.weaken h⟩

lemma cheap (hr : Quiet σ r) (h : 0.4031 < σ) :
    ∀ᶠ k in home.f, (d.P k).Fine (r k) (yard σ k 1) ∧ (d.P k).fee (r k) ≤ yard σ k (-2000) :=
  (hr.thin.fine h).and (hr.low.fits_yard _)

end Quiet

abbrev hush := small home 0.402

section Caps

variable {Y : Geo finiteKit} {A' T' : Bus} (x : Bag Y A') (u : ℝ)

/-- Hot reference. -/
abbrev high (Y : Geo finiteKit) (A : Bus) (u : ℝ) :=
  Bag.bare A (temp Y A u)

abbrev low (Y : Geo finiteKit) (A : Bus) := Bag.bare A (0 : Node Y A)

/-- Raw cap costs testing only exposure. -/
abbrev sendLow := x.give (low Y A') (clearFog Y) (.id _)

abbrev getHigh := (high Y A' u).give x (clearFog Y) (.id _)

lemma give_hot (f : T' →+ A') :
    (high Y T' u).give x (clearFog Y) f ≤ 2 * getHigh x u := by
  have h := Bag.give_chain (high Y T' u) (high Y A' u) x (clearFog Y) f (.id _)
  unfold high at h
  rw [Bag.give_bare,Fog.feed_temp _ le_rfl,zero_add] at h
  exact h

lemma give_zero (f : A' →+ T') :
    x.give (low Y T') (clearFog Y) f ≤ 2 * sendLow x := by
  have h := Bag.give_chain x (low Y A') (low Y T') (clearFog Y) (.id _) f
  have e : (low Y A').give (low Y T') (clearFog Y) f = 0 := by
    rw [low,low,Bag.give_bare]
    simpa only [temp,anchor_zero] using! (clearFog Y).feed_temp (le_refl 0) f
  rw [e,add_zero] at h
  exact h

variable {X : Geo finiteKit} (e : Y.Embed X) (d' : Fog Y)

lemma sendLow_embed : sendLow (x.embed e) = sendLow x := by
  have h := x.give_emb (low Y A') (.id _) e
  unfold low at h
  rw [Bag.embed_bare,e.map_zero] at h
  exact h

lemma low_out (f : A' →+ T') :
    d'.feed x.node (0 : Node Y T') (fun i => f i.1) ≤ 2 * sendLow x :=
  (d'.le ..).trans (le_trans
    (x.give_pack_r (C := wire Unit) (clearFog _) f 0 0).symm.le (give_zero ..))

lemma high_in (z : Node Y T') (f : T' →+ A') :
    (Bag.bare T' z).give x d' f ≤
      2 * getHigh (x.embed e) u + 2 * dist (e z) (temp X T' u) := by
  refine (cost_clear ..).trans ?_
  change (Bag.bare T' z).give x (clearFog _) f ≤ _
  rw [← Bag.give_emb (e := e),Bag.embed_bare]
  exact (Bag.pay_bare_l _ _ f _ _).trans (add_le_add (give_hot ..) le_rfl)

lemma high_test (z : Node Y A') :
    getHigh (x.embed e) u ≤
      (Bag.bare A' z).give x (clearFog _) (.id _) + 2 * dist (e z) (temp X A' u) := by
  rw [← Bag.give_emb (e := e),Bag.embed_bare,dist_comm]
  exact Bag.pay_bare_l ..

end Caps

/-- A passive receiver at rate. -/
structure Hear (t : ℝ) (x : Carton d A) : Prop where
  care : Care t x
  receives : hush.Pays (fun k => getHigh ((x k).embed (d.e k)) (d.u k))

/-- Budget for exposed size modulo baggage. -/
def Shortage (x : Carton d A) :=
  ∃ q : Seats d (fun k => (x k).tail),
    (linear home).Pays (fun k => dist (x k).node (tandem 0 (q k)))

/-- A lease, usable in particular as driver for any rate < the lease rate. -/
structure Lease (r : ℝ) (x : Carton d A) : Prop where
  care : ∀ t, t < r → Care t x
  receives : hush.Pays (fun k => getHigh ((x k).embed (d.e k)) (d.u k))
  sends : hush.Pays (fun k => sendLow (x k))
  short : Shortage x
  even k : (x k).Even

lemma Lease.hear {x : Carton d A} (h : Lease σ x) {t} (l : t < σ) : Hear t x :=
  ⟨h.care _ l,h.receives⟩

lemma Lease.thin {x : Carton d A} (h : Lease σ x) : Thin (nodes x) :=
  (h.care (σ-1) (by linarith)).thin

abbrev loose (r : Seats d A) : Carton d A := fun k => .bare (A k) (r k)

lemma Quiet.bare (h : Quiet σ r) : Care σ (loose r) :=
  h.pair (Quiet.zero (A := fun _ => wire Unit))

abbrev silent (d : Drum) (A : Line) := loose (d := d) (A := A) (fun _ => 0)

lemma hears_zero : Hear σ (silent d A) where
  care := Quiet.zero.bare
  receives := Pays.zero.congr (.of_forall fun k => by
    dsimp only [silent,loose]
    rw [Bag.embed_bare,(d.e k).map_zero,getHigh,high,Bag.give_bare]
    symm
    simpa only [temp,anchor_zero] using!
      (clearFog (d.X k)).feed_temp (d.pos k)
        (AddMonoidHom.id (A k)))

/-- Shadowing anchor. -/
structure Center (σ : ℝ) (r : Seats d A) : Prop where
  quiet : Quiet σ r
  size : (linear home).Pays (fun k => dist (r k) 0)
  error : hush.Pays (fun k => dist ((d.e k) (r k)) (temp (d.X k) (A k) (d.u k)))
  fixed : ∀ᶠ k in home.f, ∀ g, sendBy g (r k) = r k

lemma Center.hear (h : Center σ r) : Hear σ (loose r) where
  care := h.quiet.bare
  receives := (h.error.times 2).pay (.of_forall fun k => by
    dsimp only [loose]
    rw [Bag.embed_bare,getHigh]
    refine (Bag.pay_bare_r _ _ _ _ (temp _ _ (d.u k))).trans ?_
    rw [high,Bag.give_bare,Fog.feed_temp _ le_rfl,zero_add])


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit

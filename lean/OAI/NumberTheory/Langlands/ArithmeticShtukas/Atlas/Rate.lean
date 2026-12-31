module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.BookRoom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency.Circulation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Paid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink

/-!
# Rated journeys between Cups

A rate is supplied by a pin and upgraded to a Paid lift. We price deterministically:
at input position z+x we target z. Thus the T portfolio clears as soon as each journey
has tiny displacement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply Galley Laureate

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}
    {z : Galley.Bow x} {w : Galley.Bow y}
    {F : Face} {L : Layout S}
    {r : Derby z w F L}

omit [Serre.Available] in
lemma zone_tube {F : Face} (z : Zone F) : z.val ∈ (Lab.orthant F).tube :=
  fun i => one_pos.trans_le (z.2 i)

variable {c : Cup r}

namespace Resolve
scoped instance (priority := 30) cupA (c : Cup r) : Stable c.venue.A := show Stable r.a.D from inferInstance
scoped instance (priority := 30) cupO (c : Cup r) : Stable c.venue.O := show Stable r.o.D from inferInstance
end Resolve

open Resolve

lemma menu (h : c.Clear) : Menu c.venue c.priceP c.priceC :=
  ⟨h.fits,h.pin,h.completeC,h.completeP,h.closeP⟩

lemma sale [SealLaw] [Price.MultiPullAPI]
    (a : r.a.Open) (o : r.o.Open) (ad : r.a.mode.up) (od : r.o.mode.up)
    (h : c.Clear) {x : Book c.venue} (hx : x.Fits) (t : Zone F) :
    ∃ l, Stop.Fare x (r.a.price t.val) (r.o.price t.val) l :=
  discount hx
    ((a.ready.complete _ (zone_tube t)).direct ad)
    ((o.ready.complete _ (zone_tube t)).direct od)
    (h.plain t) (h.upgrade t) (h.pin t) (h.completeC t) (h.completeP t)

section

variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
    {p : SSP.Prize Λ g base core}
    [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

lemma buffer [Price.Brody] [Probe.PricingAPI]
    {l : Lift c.venue (turret p d)} {s : Lab.Stencil σ F}
    (money : Currency p)
    (arr : Arrival l s) (cover : s.Covers (Lab.orthant F)) :
    ∃ δ, 0 < δ ∧ Margin c.priceP δ :=
  margin s cover _ _ _ (fun t _ => arr.pin money t) (probe_slip d money.pin)

end

omit [Serre.Available] in
lemma pace_dash {A B : DGCat.{0}} [Stable A] [Stable B]
    {P : Price A.triCat} {Q : Price B.triCat} {F : Enh A B} {k : ℝ}
    (h : Pace P Q k F) : Dash P Q F 0 0 := by
  have v : P.Strict Q F.h 0 :=
    ⟨fun t X ht => by rw [sub_zero]; exact h.high ht,
     fun t X ht => by rw [add_zero]; exact h.low ht⟩
  exact ⟨v.high,v.low,⟨_,v.sends⟩,_,fun X => (h.mass X).le⟩

variable {z' : Galley.Bow x} {w' : Galley.Bow y} {L' : Layout S}
    {r' : Derby z' w' F L'} {c' : Cup r'}

def Quote (f : Leg r.pier r'.pier) (k : ℝ) (s : F → ℝ) : Prop :=
  ∀ t : Zone F, Pace (r.o.price (plus t s).val) (r'.o.price t.val) k f.o

structure Rated (f : Passport c.venue c'.venue) (k : ℝ) (s : F → ℝ) : Prop where
  fits : f.Fits
  color (t) : Pace (c.priceC (plus t s)) (c'.priceC t) k f.c
  pin (t) : Pace (c.priceP (plus t s)) (c'.priceP t) k f.p

variable {s : F → ℝ} {k : ℝ}

lemma Quote.fund {f : Leg r.pier r'.pier} (q : Quote f k s) : Funded f k := by
  intro t
  have v := q (plus t (-s))
  rw [plus_neg] at v
  exact ⟨_,v⟩

lemma Quote.rate {f : Leg r.pier r'.pier} {l : Lift c.venue c'.venue}
    (q : Quote f k s) (fit : (l.withLeg f).Fits) (p : Paid f k l) :
    Rated (l.withLeg f) k s :=
  ⟨fit,fun t => (p _ _ (q t)).1, fun t => (p _ _ (q t)).2⟩

variable {f : Passport c.venue c'.venue}

lemma Rated.run (h : Rated f k 0) (t : Zone F) :
    Pace (c.priceC t) (c'.priceC t) k f.c := by
  have v := h.color t
  rw [plus_zero] at v
  exact v

lemma Rated.then_trip {z'' : Galley.Bow x} {w'' : Galley.Bow y} {L'' : Layout S}
    {r'' : Derby z'' w'' F L''} {c'' : Cup r''}
    {g : Passport c'.venue c''.venue} {k' : ℝ} {s' : F → ℝ}
    (h : Rated f k s) (j : Rated g k' s') :
    Rated (g.comp f) (k*k') (s'+s) where
  fits := j.fits.comp h.fits
  color t := by rw [← plus_plus]; exact (h.color _).trans (j.color t)
  pin t := by rw [← plus_plus]; exact (h.pin _).trans (j.pin t)

theorem static [Price.MultiPullAPI] {R : Type}
    {L : R → Passport c.venue c'.venue}
    (rx : Ready c.venue c.priceP c.priceC)
    (y : c'.Clear)
    {δ : ℝ}
    (m : Margin c.priceP δ)
    (paid : ∀ r, ∃ s, ‖s‖ < δ ∧ ∃ k, Rated (L r) k s) :
    Qualified L := by
  choose s hs w using paid
  choose k hk using w
  exact rx.qualify (menu y) (fun i => (hk i).fits)
    (m.static s hs (fun i t => pace_dash ((hk i).pin t)))
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

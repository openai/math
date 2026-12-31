module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Fiddle

/-!
# Comparing two benches on a suitable route

A duet goes on a route (a Passage) if all cutoffs are good,
board/nodes meet requirements, fares are priced as needed.
Build peer isomorphisms for its socket spots and show they know
all the bench arrows used in the Rack.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Studio CMP FIN ENV Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

variable {A : Stage K} {S : Finset VPlace} {y p p' : ℕ}
  [Fact p.Prime] [Fact p'.Prime] {T : Tier A p} {T' : Tier A p'}
  {Z : Zoom A.E} {R : Rungs K y}

abbrev seat (u : Route) (T : Tier A p) : Bench A p Unit := ⟨u,T⟩

def Covered (R : Rungs K y) (J : Finset ℕ) (d : Holes) : Prop :=
  ∀ x : ↥J, -drip K x d ∈ R.widths

def Paid (u : Route) (g : Duet Z u.S R T T') (d d' : Holes) : Prop :=
  u.b.Priced g.left.coat u.J u.S d d' ∧ u.b.Priced g.right.coat u.J u.S d d'

structure Passage (u : Route) (g : Duet Z u.S R T T') : Prop where
  out : y ∉ u.J
  nimble : u.b.Nimble p
  a : u.b.a ∉ g.bad
  c : u.b.C ∉ g.bad
  b : u.b.B ∉ g.bad
  cold : Paid u g u.cold u.cold

structure Spot (u : Route) (g : Duet Z u.S R T T') (x : ↥u.J) (b : Boom K)
    (c : ℝ) (L : Set (Paint K)) : Prop where
  port : Port (deck A) y g.bad b x c L

variable {u : Route} {g : Duet Z u.S R T T'} {d d' : Holes}

namespace Spot

variable {x : ↥u.J} {b : Boom K} {a c : ℝ} {L : Set (Paint K)}
  (s : Spot u g x b c L)

include s

lemma base (h : Covered R u.J d) :
    Base (deck A) y g.bad R.widths b x c L (-drip K x d) :=
  ⟨s.port, h x⟩

def peer (h : Covered R u.J d) :
    Peer Z p p' (((seat u T).socket x c L).slot d) (((seat u T').socket x c L).slot d) :=
  g.pages.peer u.b.C (s.base h)

lemma up (h : Covered R u.J d) (h' : Covered R u.J d') (le : d' ≤ d) :
    (s.peer h).Knows (s.peer h')
      (((seat u T).socket x c L).up le).slot (((seat u T').socket x c L).up le).slot :=
  g.pages.up _ (s.base h) (s.base h') (((seat u T).socket x c L).anti le)

lemma jump (r : Spot u g x b a L) (h : Covered R u.J d) (le : a ≤ c) :
    (r.peer h).Knows (s.peer h)
      ((seat u T).jump x a c L d).slot ((seat u T').jump x a c L d).slot :=
  g.pages.raise _ _ (r.base h) (s.base h) le

end Spot

namespace Passage

variable (f : Passage u g) (e : Edge u.J)

abbrev berthX (u : Route) (g : Duet Z u.S R T T') (e : Edge u.J) (c : ℝ) :=
  Spot u g e.x (dock (deck A) e.y (u.b.ribbon K e)) c (u.b.rim K e)

abbrev berthY (u : Route) (g : Duet Z u.S R T T') (e : Edge u.J) (c : ℝ) :=
  Spot u g e.y (dock (deck A) e.x (u.b.ribbon K e).flip) c (u.b.rim K e)

include f

lemma ready : u.b.Ready := f.nimble.toReady

lemma ne (i : ↥u.J) : (i : ℕ) ≠ y :=
  fun h => f.out (h ▸ i.prop)

lemma vm (i : ↥u.J) : Spot u g i .nil u.b.a ∅ :=
  ⟨Port.vertex _ (f.ne i) f.ready.aPos f.a⟩

lemma berth : Berth (u.b.ribbon K e) :=
  price_berth (f.cold.1 e) (f.nimble.span e).le

lemma spotX {c} (pos : 0 < c) (h : c ∉ g.bad) : berthX u g e c :=
  ⟨(f.berth e).edge _ e.val_ne (f.ne _) (f.ne _) pos h⟩

lemma spotY {c} (pos : 0 < c) (h : c ∉ g.bad) : berthY u g e c :=
  ⟨(f.berth e).back _ e.val_ne (f.ne _) (f.ne _) pos h⟩

lemma mx : berthX u g e u.b.a := f.spotX e f.ready.aPos f.a
lemma my : berthY u g e u.b.a := f.spotY e f.ready.aPos f.a
lemma xx : berthX u g e u.b.C := f.spotX e f.ready.cPos f.c
lemma xy : berthY u g e u.b.C := f.spotY e f.ready.cPos f.c

lemma goal : berthX u g e u.b.B :=
  f.spotX e (f.ready.cPos.trans f.ready.c_lt_B) f.b

variable (h : Covered R u.J d) (h' : Covered R u.J d')

lemma left :
    ((f.vm e.x).peer h).Knows ((f.mx e).peer h)
      ((seat u T).left e d).slot ((seat u T').left e d).slot :=
  g.pages.res _ ((f.vm e.x).base h) ((f.mx e).base h)

lemma right :
    ((f.vm e.y).peer h).Knows ((f.my e).peer h)
      ((seat u T).right e d).slot ((seat u T').right e d).slot :=
  g.pages.res _ ((f.vm e.y).base h) ((f.my e).base h)

lemma travel (pay : Paid u g d d') :
    ((f.xy e).peer h).Knows ((f.goal e).peer h')
      ((seat u T).travel e d d').slot ((seat u T').travel e d d').slot := by
  have visa := price_visa (k := g.k) (pay.1 e) (f.nimble.span e).le g.left.active
  exact g.pages.move ((f.xy e).base h) ((f.goal e).base h') visa
    (g.left.crossing (pay.1 e) visa g.left_le)
    (g.right.crossing (pay.2 e) visa g.right_le)
    (fare_le ..)

lemma east :
    ((f.mx e).peer h).Knows ((f.goal e).peer h)
      ((seat u T).east e d).slot ((seat u T').east e d).slot :=
  ((f.goal e).jump (f.xx e) h f.ready.c_lt_B.le).comp
    ((f.xx e).jump (f.mx e) h f.ready.a_lt_C.le)

lemma west (pay : Paid u g d d') :
    ((f.my e).peer h).Knows ((f.goal e).peer h')
      ((seat u T).west e d d').slot ((seat u T').west e d d').slot :=
  (f.travel e h h' pay).comp ((f.xy e).jump (f.my e) h f.ready.a_lt_C.le)

end Passage

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

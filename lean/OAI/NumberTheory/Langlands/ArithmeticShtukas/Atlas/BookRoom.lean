module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Heard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Altitude
public import OAI.NumberTheory.Langlands.Price.MultiPullAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Flight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.VenueDiagram

/-!
# Stage books, Fare discounts, and Ready portfolios

For a Venue, to be Ready for a palette is to have an itinerary using only
those prices. One can then qualify a portfolio by budgeting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open Laureate

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {V : Venue I}
    [Stable V.C] [Stable V.P]

section

variable [Price.MultiPullAPI] [Stable V.O]

theorem lodging (h : V.Fits) : ∃ x : Book V, x.Fits := by
  obtain ⟨s⟩ : Nonempty (Stage V.u V.d) := Price.MultiPullAPI.hub V.u (fun _ => V.d)
  obtain ⟨_,_,_,f⟩ := h.book s
  exact ⟨_,f⟩

variable [Stable V.A]

theorem discount {x : Book V} (h : x.Fits)
    {pa : Price V.A.triCat} {po : Price V.O.triCat}
    {pc : Price V.C.triCat} {pp : Price V.P.triCat}
    (a : pa.DirectComplete) (o : po.DirectComplete)
    (j : pa.Display pc V.j.h) (d : po.Display pp V.d.h)
    (u : ∀ i, pc.Display pp (V.u i).h)
    (c : pc.Complete) (p : pp.Complete) :
    ∃ l, Stop.Fare x pa po l := by
  obtain ⟨l,s,q,k⟩ := Price.MultiPullAPI.pull x.H u (fun _ => d)
  refine ⟨l,a,o,k c.directComplete (fun _ => o) (fun _ => p.directComplete), ?_,q⟩
  have s' : Pace l pc 1 x.p := Pace.one.mpr s
  exact Pace.one.mp (s'.reflect ((Pace.one.mpr j).iso h.left.iso.symm))

end

structure Menu (V : Venue I) [Stable V.C] [Stable V.P] {Z : Type}
    (q : Z → Price V.P.triCat) (c : Z → Price V.C.triCat) : Prop where
  fits : V.Fits
  pin (z i) : (c z).Display (q z) (V.u i).h
  lounge (z) : (c z).Complete
  vault (z) : (q z).Complete
  band (z z') : ∃ e, (q z).Close (q z') e

structure Ready (V : Venue I) [Stable V.C] [Stable V.P] {Z : Type}
    (q : Z → Price V.P.triCat) (c : Z → Price V.C.triCat)
    : Prop extends Menu V q c where
  plan : ∃ s : Schedule V, s.Runs ∧
    Set.range s.c.price ⊆ Set.range c ∧ Set.range s.p.price ⊆ Set.range q

lemma Ready.qualify [Price.MultiPullAPI] [Nonempty I] {W : Venue I}
    [Stable W.O] [Stable W.C] [Stable W.P] {r Z T : Type}
    {p : Z → Price V.P.triCat} {q : T → Price W.P.triCat}
    {a : Z → Price V.C.triCat} {b : T → Price W.C.triCat}
    (h : Ready V p a) (bill : Menu W q b)
    {L : r → Passport V W}
    (fits : ∀ k, (L k).Fits)
    (cost : Budgets p q (fun k => (L k).p)) :
    Qualified L := by
  obtain ⟨s,u,c,d⟩ := h.plan
  refine ⟨fits, lodging bill.fits, s, Set.range b, Set.range q, u, ?_⟩
  exact accepts h.pin bill.pin bill.lounge bill.vault bill.band c d fits cost

section

variable (W : Venue I) (K : Shape)

scoped instance upC [Stable W.C] : Stable (W.raise K).C :=
  inferInstanceAs (Stable (K ⤇ W.C))
scoped instance upP [Stable W.P] : Stable (W.raise K).P :=
  inferInstanceAs (Stable (K ⤇ W.P))
scoped instance upO [Stable W.O] : Stable (W.raise K).O :=
  inferInstanceAs (Stable (K ⤇ W.O))

end

namespace Menu

open Probe

abbrev Bundle (σ Z : Type) := Z × {x : σ → ℂ // Positive x}

variable {Z : Type} {p : Z → Price V.P.triCat} {a : Z → Price V.C.triCat}
  (m : Menu V p a)
variable {σ : Type} [Fintype σ] [PricingAPI]
    (d : σ → ℕ)

def air (z : Bundle σ Z) : Price (V.raise (shape ℚ d)).P.triCat :=
  price d ⟨_,m.vault z.1⟩ z.2.1

def cabin (z : Bundle σ Z) : Price (V.raise (shape ℚ d)).C.triCat :=
  price d ⟨_,m.lounge z.1⟩ z.2.1

lemma lift [Price.Brody] [ComparisonAPI] :
    Menu (V.raise (shape ℚ d)) (m.air d) (m.cabin d) where
  fits := m.fits.raise _
  pin z i := Pace.one.mp
    ((Pace.one.mpr (m.pin z.1 i)).air d (m.lounge z.1) (m.vault z.1) z.2.2)
  lounge _ := complete ..
  vault _ := complete ..
  band z w := ample_probe d z.2.2 w.2.2 _ _ (m.band z.1 w.1)

end Menu

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

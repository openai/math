module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Cards
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Budget

/-!
# Card for directed offers

Combining specialization and placement lemmas, encode a directed
offer (from any specialization and seating) as a job card which
works at all specializations and seatings. Grade of the offer is
controlled by grade of the entries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter
open scoped Ac NNReal

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable {S H : Type} {R : Label I}
variable {D : Tensor.OnStamp (Tensor.stamp C)} {k : Kit C} {k' : Kit D.cat}

/-- Panel kit with meter. -/
structure Handle (t : Timer I) (S : Type) (R : Label I) (d : Pole) (P : Ports C) where
  probe : Probe (Option S) d R (cable t P)
  meter : (P.pos → ℝ) →ₗ[ℝ] ℝ

variable {t : Timer I} {d : Pole} {P : Ports C}

namespace Handle

def Valid (k : Kit C) (x : Handle t S R d P) :=
  Panel t k P x.probe ∧ ∀ u, Panel t k (P.retime u) { x.probe with bill := x.meter u }

abbrev useAt (x : Handle t S R d P) (φ : Shift k k') (u) (p : ℝ≥0 → ℝ≥0) (m : Option S → H) :=
  { (x.probe.shift φ).place p m with bill := x.meter u }

abbrev hang {V : Type} (P : Ports V) (u : P.pos → ℝ) (p : ℝ≥0 → ℝ≥0) : Ports V :=
  (P.retime u).recolor (p ∘ P.color)

lemma Valid.panel {x : Handle t S R d P} (h : x.Valid k) (φ : Shift k k')
    (u p) (m : Option S → H) :
    Panel t k' (hang P u p) (x.useAt φ u p m) :=
  ((h.2 u).shift φ).paint p m

lemma extract [Zero H] [QLinear D.cat] (φ : Shift k k') (σ : Session t k' H)
    (P : Ports C) (u p) (m : Option S → H)
    {x : Probe (C := D.cat) H d R (cable (C := D.cat) t P)}
    (h : Panel t k' (hang P u p) x) :
    ∃ y : Handle t S R d P, y.Valid k ∧ x.Same σ.w (y.useAt φ u p m) := by
  obtain ⟨_,g,a⟩ := h.unshift (w := σ.w) φ
  obtain ⟨z,v,rfl⟩ := Panel.unpaint (P := P.retime u) g m
  obtain ⟨b,e,_,r⟩ := v.meter
  refine ⟨⟨{z with bill := b P.time},b⟩,⟨r P.time,r⟩,?_⟩
  change x.Same σ.w { ((z.place p m).shift φ) with bill := b (P.retime u).time }
  erw [e]
  exact a

end Handle

variable {L : Type} [Finite L] {Q : Ports C}
variable {f : L → Mor P.obj Q.obj}

abbrev placedJob [QLinear D.cat] [Zero H] (φ : Shift k k') (σ : Session t k' H)
    (P Q : Ports C) (f : L → Mor P.obj Q.obj) (s : Seating P.pos Q.pos S H) :=
  job σ.w (s.portsIn P) (s.portsOut Q) (φ.map ∘ f)

/-- Card for a job. -/
structure JobCard (t : Timer I) (k : Kit C)
    (P Q : Ports C) (f : L → Mor P.obj Q.obj)
    (x : Card C P.pos Q.pos S (R ×ₗ words t L)) : Prop where
  firm : x.Firm t k
  bare [IsEmpty P.pos] [IsEmpty Q.pos] : x.offer.src.Bare ∧ x.offer.tgt.Bare
  grade (g : Grade k) (h : ∀ l, g.atN 1 (f l)) :
    ∀ᶠ i in t.fl, ∀ l, g.atN (t.n i) (x.offer.run i l)
  replay {D : Tensor.OnStamp (Tensor.stamp C)} [QLinear D.cat] {k' : Kit D.cat}
      (φ : Shift k k') {H : Type} [Zero H] (σ : Session t k' H)
      (s : Seating P.pos Q.pos S H) :
    (placedJob φ σ P Q f s).permits (x.readout φ s)

namespace JobCard

abbrev make (f : L → Mor P.obj Q.obj)
    (x : Handle t S R .send P) (y : Handle t S R .take Q) :
    Card C P.pos Q.pos S (R ×ₗ words t L) :=
  ⟨parcel t P Q f x.probe y.probe,
   x.meter.comp (.fst ..) + y.meter.comp ((LinearMap.fst ..).comp (.snd ..))⟩

lemma shift_make (φ : Shift k k') (f : L → Mor P.obj Q.obj)
    (x : Handle t S R .send P) (y : Handle t S R .take Q) :
    (make f x y).shift φ =
      ⟨parcel (C := D.cat) t P Q (φ.map ∘ f) (x.probe.shift φ) (y.probe.shift φ),
       (make f x y).meter⟩ :=
  congrArg (Card.mk · _) (shift_parcel ..)

lemma of_handles (f : L → Mor P.obj Q.obj)
    {x : Handle t S R .send P} {y : Handle t S R .take Q}
    (a : x.Valid k) (b : y.Valid k) :
    JobCard t k P Q f (make f x y) where
  firm := by
    intro _ _ _ φ
    rw [shift_make]
    exact legal_parcel _ _ _ _ (a.1.shift φ) (b.1.shift φ)
  bare := ⟨⟨a.1.bare.1,b.1.bare.1⟩,⟨a.1.bare.2,b.1.bare.2⟩⟩
  grade g h := by
    filter_upwards [a.1.legal.free,b.1.legal.free] with i p q l
    exact Bookkeeping.attach g (Bookkeeping.powered g t P Q f h i l.2) (p _) (q _)
  replay φ _ _ σ s := by
    rw [Card.readout,shift_make]
    exact parcel_permits (w := σ.w) _ (a.panel φ _ _ s.across0) (b.panel φ _ _ s.across0)

lemma extract [QLinear D.cat] [Zero H] (φ : Shift k k') (σ : Session t k' H)
    (s : Seating P.pos Q.pos S H) {o : Offer D.cat H (R ×ₗ words t L)}
    (h : (placedJob φ σ P Q f s).permits o) :
    ∃ x, JobCard t k P Q f x ∧ o.Twin σ.w (x.readout φ s) := by
  obtain ⟨_,_,p,q,rfl⟩ := h
  obtain ⟨_,a,u⟩ := Handle.extract φ σ P s.times.1 s.paint s.across0 p
  obtain ⟨_,b,v⟩ := Handle.extract φ σ Q s.times.2.1 s.paint s.across0 q
  refine ⟨_,of_handles f a b,?_⟩
  rw [Card.readout,shift_make]
  exact (u.pull _).attach (v.pull _) _

end JobCard

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
## Neutral voucher

Combining job and desk cards, extract a voucher from a click;
it will certify a click at the same slack at every other placement
and specialization whenever its call is positive. No tariff
accounted yet.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter
open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable {S L H : Type} [Finite L] [Zero H]
variable {D : Tensor.OnStamp (Tensor.stamp C)} {k : Kit C} {k' : Kit D.cat}
variable {t : Timer I}

abbrev game [QLinear D.cat] (φ : Shift k k') (σ : Session t k' H)
    (P Q : Ports C) (f : L → Mor P.obj Q.obj) (s : Seating P.pos Q.pos S H)
    (E : Desk (Option S) (words t L)) :=
  placedJob φ σ P Q f s * (E.place (location s)).play σ.w

structure Neutral (t : Timer I) (k : Kit C)
    (P Q : Ports C) (f : L → Mor P.obj Q.obj)
    (E : Desk (Option S) (words t L)) (δ : ℝ)
    (v : Voucher C I P.pos Q.pos S) : Prop where
  bare [IsEmpty P.pos] [IsEmpty Q.pos] : v.src.Bare ∧ v.tgt.Bare
  grade (g : Grade k) (h : ∀ l, g.atN 1 (f l)) :
    ∀ᶠ i in t.fl, g.atN (t.n i) (v.run i)
  safe {D : Tensor.OnStamp (Tensor.stamp C)} [QLinear D.cat] {k' : Kit D.cat} (φ : Shift k k') :
    (v.shift φ).safe t k'
  replay {D : Tensor.OnStamp (Tensor.stamp C)} [QLinear D.cat] {k' : Kit D.cat}
      (φ : Shift k k') {H : Type} [Zero H] (σ : Session t k' H)
      (s : Seating P.pos Q.pos S H) (z : ℝ)
      (h : 0 < (v.shift φ).call σ.b s z) :
    (game φ σ P Q f s E).Click δ z

namespace Neutral

variable {P Q : Ports C} {f : L → Mor P.obj Q.obj}
variable {E : Desk (Option S) (words t L)} {δ z : ℝ} {v : Voucher C I P.pos Q.pos S}
variable {R : Label I} {x y : Card C P.pos Q.pos S (R ×ₗ words t L)}

lemma root_safe [q : QLinear C] (h : Neutral t k P Q f E δ v) : v.safe t k := by
  let : QLinear (Tensor.onStamp C).cat := q
  exact h.safe (Shift.refl k)

lemma permits [QLinear D.cat] (a : JobCard t k P Q f x) (b : DeskCard t k E y)
    (φ : Shift k k') (σ : Session t k' H) (s : Seating P.pos Q.pos S H) :
    (game φ σ P Q f s E).permits ((x.pair y).readout φ s) := by
  rw [Card.readout_pair]
  exact (a.replay φ σ s).mul (b.replay φ σ s)

lemma of_cards (a : JobCard t k P Q f x) (b : DeskCard t k E y)
    (bal : (x.pair y).offer.Balance) (r : Slack t R δ) :
    Neutral t k P Q f E δ (x.pair y).voucher where
  bare := ⟨⟨a.bare.1,b.bare.1⟩,⟨a.bare.2,b.bare.2⟩⟩
  grade g h := (a.grade g h).mono fun _ p =>
    Bookkeeping.finsum g fun _ => Bookkeeping.tensor g (p _) (b.free ..)
  safe φ := by
    rw [Card.voucher_shift]
    exact (a.firm.pair b.firm φ).safe bal
  replay φ _ _ σ s _ h := by
    rw [Card.voucher_shift] at h
    exact ⟨_,r,_,permits a b φ σ s,bal,h⟩

lemma extract [QLinear C] [QLinear D.cat]
    (φ : Shift k k') (σ : Session t k' H) (s : Seating P.pos Q.pos S H)
    (h : (game φ σ P Q f s E).Click δ z) :
    ∃ v, Neutral t k P Q f E δ v ∧ 0 < (v.shift φ).call σ.b s z := by
  obtain ⟨R,r,o,h,wo⟩ := h
  have lo := (game φ σ P Q f s E).legal h
  obtain ⟨u,_,p,q,rfl⟩ := h
  obtain ⟨x,a,twin⟩ := JobCard.extract φ σ s p
  obtain ⟨y,b,rfl⟩ := DeskCard.extract φ σ s E q
  have twin' : (u.pair (y.readout φ s)).Twin σ.w ((x.pair y).readout φ s) := by
    rw [Card.readout_pair]
    exact twin.pair (((E.place _).play σ.w).legal q).twin
  have win := twin'.win lo ((game φ σ P Q f s E).legal (permits a b φ σ s)) wo
  refine ⟨_,of_cards a b win.balance r,?_⟩
  rw [Card.voucher_shift]
  exact win.pos

end Neutral

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

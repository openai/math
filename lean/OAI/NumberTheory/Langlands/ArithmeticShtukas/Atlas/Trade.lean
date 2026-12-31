module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Lot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Feedback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Arch.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Chord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fledge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Print
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Scene
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Clothes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Altitude
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pitch

/-!
# Atlas trade

The slot already has arch, crew, crown, binder. At an arbitrary
positive rate, the stamped offer yields a duplex, with raw
clapper feedback on the pin. This includes, in the movie case,
turning capsule reports into the full Replay movie requirement.

None of this asserts that the offer is obtained or paid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply PIT Galley Podium Pelican Glyph Sweep UpperHalfPlane

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {g : SSP.Gate a.br.W o.br.W}
    {Λ : Type} [Db.Law]

/-- Traded slot. -/
structure Market (u : Arc e g) (p : SSP.Prize Λ g e.b.base (core r))
    (s : ℕ → ℕ) (d : ℕ) (x : Podium.Panel) where
  arch : u.Arch s d x
  crew : u.Crew x.F
  crown : Win e p s d x
  lot : Lot crown

variable {u : Arc e g} {p : SSP.Prize Λ g e.b.base (core r)}
    [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x y : Podium.Panel}

namespace Market

variable (X : Market u p s d x)

abbrev leg := X.arch.leg X.crew

abbrev cast : Bill.Cast := X.lot.cast X.leg (stroke r)

structure Stock : Prop where
  paso : X.arch.Paso
  prize : X.arch.Prize X.crew X.crown
  glists : X.lot.Glists X.leg (stroke r)

abbrev mate (h : X.crown.lyre.Tuned) (f : ℝ) : Replay.Partner X.cast.C f :=
  (typeface X.crown X.leg).mate X.crown.lyre (stroke r) h f

abbrev dial := X.cast.base.toDial

/-- Permissions for a dress at positive rate, including its
effect on the cell fees. -/
structure Wages (fx : X.dial.C ⟶ X.dial.C) (ρ : ℝ) : Prop where
  shows : X.dial.Shows X.dial fx ρ
  scalary : Mountain.Scalary (Mountain.heights X.dial) fx.h ρ
  fees (v) (w) : ∃ w', Nonempty (fx.obj ((o.dock x.F (big r)).cell v w) ≅
      (o.dock x.F (big r)).cell v w')

end Market

/-- Bias as in Vernier. -/
abbrev pixelBias (x : Podium.Panel) (t : ℚ) : Unit ⊕ x.F → ℚ :=
  Sum.elim (fun _ => t) 0

variable (X : Market u p s d x) (Y : Market u p s d y)
    {M : Type} [GeneralizedBooleanAlgebra M]
    (G : Grid)
    (b : Booking M e x y)
    (h : Offer M e g s d x y)

/-- Hear the clapper on a mask. -/
abbrev clapper (tap : M → (h.slip.κ.tgt ⟶ h.slip.κ.tgt)) :
    Clapper M h.slip.K :=
  ⟨_,_,h.slip.κ.cash b.Ω,tap⟩

/-- Movie clause, with explicit center, pixels and clocks. -/
def Audition : (n : ℕ) → Bill.Duplex M X.cast Y.cast (G.label n) → Prop
  | 0, D =>
    d ≤ G.d → (∑ i : x.F, s i.val.1) ≤ G.d →
    h.Reports b X.arch Y.arch X.crew Y.crew →
    b.crate.Core (Camera.center G x.F) →
    (∀ t : Camera.Pixel G, b.ystop ≤ pixelBias y t) →
    ((X.cast.H.P I).MapBounded (Y.cast.C.P I) D.last.S) →
    ∀ q : ℕ → Finpartition b.Ω,
    Camera.Press a.port a.recd x.F y.F (big r) b.left.lx b.left.ly b.left.recipe q →
    ∀ z f, Stitch.Floor f → D.Movie (Y.mate z f) (fun i => (q i).parts) id
  | _ + 1, _ => True

abbrev HeardBack {t : ℚ} (D : Bill.Duplex M X.cast Y.cast t)
    (fx : X.dial.C ⟶ X.dial.C) (fy : Y.dial.C ⟶ Y.dial.C) : Prop :=
  ∃ tap, Taps b.Ω h.slip.κ tap ∧
    Feedback (X := X.cast) (Y := Y.cast)
      (clapper b h tap) h.wingT.bodyO h.wingS.bodyO (Y.crew.lead b.main).o.h fx.h fy.h D

/-- The raw sale. -/
structure Sale (ρ : ℝ) (n : ℕ) (D : Bill.Duplex M X.cast Y.cast (G.label n))
    (fx : X.dial.C ⟶ X.dial.C) (fy : Y.dial.C ⟶ Y.dial.C) : Prop where
  matched : D.Matched b.Ω
  exact : TriCat.Exact D.pin.L
  xpay : X.Wages fx ρ
  ypay : Y.Wages fy ρ
  feedback : HeardBack X Y b h D fx fy
  audition : Audition X Y G b h n D

def Shop (δ : ℝ) : Prop :=
  ∀ {M : Type} [GeneralizedBooleanAlgebra M] (k : X.crew.Key),
    k.Good → ∀ (G : Grid) n (b : Booking M e x y) (h : Offer M e g s d x y),
      b.xstop = pixelBias x (G.label n) →
      h.Stamped b X.arch X.crew k Y.crew δ →
      ∀ ρ : ℝ, 0 < ρ → ∃ D fx fy, Sale X Y G b h ρ n D fx fy

class TradeLaw : Prop where
  trade {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {g : SSP.Gate a.br.W o.br.W}
    {Λ : Type} [Db.Law]
    {u : Arc e g} {p : SSP.Prize Λ g e.b.base (core r)}
    [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x y : Podium.Panel}
    [S.Pulls] [a.U.CI] [o.U.CI]
    {X : Market u p s d x} {Y : Market u p s d y} :
    X.Stock → Y.Stock → ∃ δ > 0, Shop X Y δ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

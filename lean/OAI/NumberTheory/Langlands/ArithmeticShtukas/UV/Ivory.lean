module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Catalog
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Display
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Sample
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Outlet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Rate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Room
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
# Era law for UV horizontal promotion

* The pose bundles and their publicity guarantees at hero rooms.
* Bundle transfer and motion at the rooms/deck careers.
* Catalog and sampling access.

This is a Prop interface, not an assumption promoted as a theorem.
Expected closure for HalfDay.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open _root_.Filter Supply Stereo Cuisine Tide Emission Anchor
open Regional Gig

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}
variable (W : Hanger g) (L : Daylight g.setup)

section
variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {X : WireSys W.bg.N}
  (P : Seat W.toPalace X U)
  (z : Booking W.toPallas (fun _ => X) U V)
  (s : Sign) (fc : Col → g.clock.Color) (j : ℚ) (ρ : ℝ)

abbrev Exhibition : Prop :=
  Display L (W.act z.q z.hq).ask (z.dial s fc j) ρ
    (P.career s.pair.face) z.run z.t
    (rate g.clock s fc j)
    (P.claimHigh z.office (z.tune s fc) j (rate g.clock s fc j))

abbrev Copy := Bundle (z.dial s fc j) ρ (P.career s.pair.face) z.run

end

structure Ivory : Prop extends Catalog W L where
  coast : Coast
  /-- Priming for sample motion (`Origin.Lit.sample` with `coast`). -/
  primed {I : Type} {U : UFrame I} {c x} {d : Deck U} {m s j} {D : Face} :
    RRoom W c x d m s j → D.Nonempty → D ⊆ s.pair.face →
    Primed U (W.rSeat c x d m).buttons (Seat.dim g.setup) D m
  /-- Transfer at a fixed unary face (regular, literal rising station). -/
  rise {I : Type} {U : UFrame I} {c x} {d d' : Deck U} {m m' s j} {D : Face} :
    RRoom W c x d m s j → RRoom W c x d' m' s j →
    D.Nonempty → D ⊆ s.pair.face → Tide.Rise U D m D m' →
    ∀ {o : Outpost W.bg} {l : g.setup.Scope o.p} {a : g.setup.QuakeShape}
      {z : Origin l a} {run i} {B : Bay D} {f R R'},
      z.Lit ((W.rSeat c x d m).career s.pair.face) (o := o) run i B f R →
      z.Lit ((W.rSeat c x d' m').career s.pair.face) (o := o) run i B f R' →
      RiseCross (W.rSeat c x d m).years D m m' B.Wide R R'
  /-- Issue publicity at a regular hero room. -/
  r {I : Type} {U : UFrame I}
    {c x} {d : Deck U} {m} {p : Pass g W.T.K I} {hq t s fc j} {ρ : ℝ} :
    RRoom W c x d m s j →
    p.Books W.toPallas hq U x t L c s fc →
    p.d = 0 → 0 < ρ →
    (∀ᶠ i in U.f, g.clock.shift (-p.v.lag i) (x.colors i s.left) = fc s.left) →
    TagSynch ρ (Cradle.residual _ _) (t.venue.tag s.pair.x) →
    Exhibition W L (W.rSeat c x d m) (p.book W.toPallas hq U x t) s fc j ρ
  /-- Transfer book-to-book in a generic hero room (different angle campaigns). -/
  switch {I J J' : Type} {U : UFrame I} {V : UFrame J} {V' : UFrame J'}
    {S r x} {d : Deck U} {m} {a : Glade g W.T.K} {hq}
    {b : U.Branch V} {b' : U.Branch V'} {k t k' t' s fc j} {ρ : ℝ} :
    GRoom W S r x d m s j →
    a.Books W.toPallas S r hq x b k t L s fc →
    a.Books W.toPallas S r hq x b' k' t' L s fc →
    0 < ρ →
    (∀ᶠ i in U.f, x.colors i s.left = fc s.left) →
    TagSynch ρ (Cradle.residual _ _) (t.venue.tag s.pair.x) →
    TagSynch ρ (Cradle.residual _ _) (t'.venue.tag s.pair.x) →
    ∀ {Q},
    Copy W (W.gSeat S r x d m) (a.book W.toPallas S r (W.τ r) hq x b k t) s fc j ρ Q →
    Copy W (W.gSeat S r x d m) (a.book W.toPallas S r (W.τ r) hq x b' k' t') s fc j ρ Q
  /-- Fly one pose receipt (same pose through appointments; no validity requirement,
  given literal-issued receipts there). -/
  fly {I J : Type} {U : UFrame I} {V : UFrame J}
    {S r x c y} {d : Deck U} {d' : Deck V} {m m'}
    {a : Glade g W.T.K} {hq} {b : U.Branch V} {k t t' s fc j wind}
    {D : Face} :
    GRoom W S r x d m s j → RRoom W c y d' m' s j →
    a.Books W.toPallas S r hq x b k t L s fc →
    (a.shadow k).Books W.toPallas hq V y t' L c s fc →
    Landfall a x b k wind c y →
    W.hall.Done (W.gdress S r) b (fun _ => W.rlook)
      ((W.τ r).flight (W.lock S) wind) →
    D.Nonempty → D ⊆ s.pair.face →
    ((W.traffic S r).fly b wind).Air (W.gSeat S r x d m).buttons
      (W.rSeat c y d' m').buttons (Seat.dim g.setup) D m m' 1 →
    ∀ {z : Origin (W.scope a.d hq) (g.slot (W.scope a.d hq))}
      {i} {B : Bay D} {f R R'},
      z.Lit ((W.gSeat S r x d m).career s.pair.face)
        (a.book W.toPallas S r (W.τ r) hq x b k t).run i B f R →
      z.Lit ((W.rSeat c y d' m').career s.pair.face)
        ((a.shadow k).book W.toPallas hq V y t').run i B f R' →
      ∀ plug : (((W.traffic S r).fly b wind).calendar.harbor D m m').Plugged,
        Cross plug B.Wide R R'
  /-- Issue publicity at a generic hero room. -/
  g {I J : Type} {U : UFrame I} {V : UFrame J}
    {S r x} {d : Deck U} {m} {a : Glade g W.T.K} {hq} {b : U.Branch V} {k t s fc j} {ρ : ℝ} :
    GRoom W S r x d m s j →
    a.Books W.toPallas S r hq x b k t L s fc →
    0 < ρ →
    (∀ᶠ i in U.f, x.colors i s.left = fc s.left) →
    TagSynch ρ (Cradle.residual _ _) (t.venue.tag s.pair.x) →
    Exhibition W L (W.gSeat S r x d m)
      (a.book W.toPallas S r (W.τ r) hq x b k t) s fc j ρ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

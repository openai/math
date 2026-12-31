module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Carousel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day
public import OAI.NumberTheory.Langlands.Stay

/-!
# Bare Season activation interface

`Halfway` records the single-cabin Era credentials for the passenger crossing
proof at Thin width. The dim is the same at all three venues; choosing a sound
almanac is just for drawing actual tickets (`Tablet`), not for Era-wide
accounting, as the count depends only on `d`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac
open _root_.CategoryTheory DG Emission Lab Probe
open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}

/-- Spell out the intended Tablet design explicitly for vintage posting. -/
structure Program (S : FieldSetup F) (f : Face) where
  s : (⟨f, dims S⟩ : Cart.Design).Almanac
  sound : s.Sound

abbrev Program.tablet {S : FieldSetup F} {f : Face} (p : Program S f) : Tablet :=
  ⟨⟨f,dims S⟩,p.s,p.sound⟩

/-- Single-cabin inputs for activation (in addition to snowman, Sep,...). -/
structure Show [VelocityKit.{0}] (n : x.Fleet) (f : Face) (c : Cabin) where
  deck : Deck V
  stay : (x.rise c).Stay x.t f deck (n c)
  page (e : Bool) : (x.rise c).PageOK x.m e deck (x.finalPages c e)

namespace Cache

variable {f : Face} (z : Cache k n T) (p : Program x.S f) [Horizon]

abbrev Episode (f : Face) (c : Cabin) :=
  (e : Bool) → (w : x.spin c) →
  (z.seat f (x.epi e w) ⟶ (hall (x.horn f c e)).C)

/-- Single-cabin outputs for activation. For last field see
`Patron.refrain`: enough to find `s : z.Estate f c`, `r : s.Royal e w`,
`UnitPrice (a e w)`, `(Patron.tune h m s r).Played (a e w)`. -/
structure Halfway (a : z.Episode f c) : Prop where
  verdant : Verdant n f c
  day (w : x.ways c) : z.ClearDay p.tablet w
  small (w : x.ways c) : (z.carriage f w).Small
  ep : z.Splendor p.tablet → Vault z →
    ∀ (m : z.Patron f) (e : Bool) (w : x.spin c),
      m.Refrain (z.carriage f (x.epi e w)) e (a e w)

end Cache

namespace Show

variable {f : Face}
variable [VelocityKit.{0}] (s : Show n f c)
variable [JacketKit] {Fl : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet B.rates x.p} (day : x.t.DayRights x.s x.l x.y Fl)

abbrev thin := s.stay.thin day

abbrev manor (z : Cache k n T) : z.Estate f c where
  seen := (s.thin day).seen
  deck := s.deck
  raw := (s.thin day).raw
  page := s.page

lemma manor_arena (z : Cache k n T) : (s.manor day z).arena = s.thin day := rfl

abbrev trail (e : Bool) (w : x.spin c) : (s.thin day).Trail where
  e := e
  n := x.finalPages c e
  seen := s.page e
  spin := w

lemma manor_trail (z : Cache k n T) (e : Bool) (w : x.spin c) :
    (s.manor day z).tour e w = s.trail day e w := rfl

end Show

namespace Cache
namespace Carousel

variable {f : Face} {z : Cache k n T} [Horizon]

/-- Remaining credentials besides the single-cabin activations and vault. -/
structure Spring (q : Program x.S f) (r : z.Carousel f) (m : z.Patron f) (g : x.Crossing f) :
    Prop where
  resonance : Resonance k g
  taper : x.Taper
  bound : Bound z q.tablet
  dawn : Dawn (x := x) q.tablet
  recore {c d : Cabin} (ρ : d.Reindex c) (w : x.ways c) (v : x.ways d) (h) :
    m.Ripple (z.carriage f w) (z.carriage f v) (r.recore ρ w v h)

variable {r : z.Carousel f} {m : z.Patron f} {q : Program x.S f}
variable {g : x.Crossing f} (h : Spring q r m g)
variable (s : ∀ c, z.Halfway q (r.ep c))
include h s

lemma Spring.splendor : z.Splendor q.tablet where
  bound := h.bound
  dawn := h.dawn
  verdant c := (s c).verdant
  day c := (s c).day

lemma Spring.runs (v : Vault z) : Runs q.tablet r m g where
  splendor := h.splendor s
  taper := h.taper
  resonance := h.resonance
  recore := h.recore
  vault := v
  ep c := (s c).ep (h.splendor s) v m
  small c := (s c).small

end Carousel
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

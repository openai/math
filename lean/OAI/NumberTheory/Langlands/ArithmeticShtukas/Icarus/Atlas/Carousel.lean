module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Ripple
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cache.Lute.Ballad

/-!
# Raw Bronze certificate

This file extracts all three motion requirements
(adequate charge, Epic crossing, recore compatibility)
on raw Years. Still required for final Bronze: communicate the Years
to the client's (e.g. trimmed) venues, keeping a common picture
across adequately uniformly repeating Years.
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
variable {d : Cabin} {e : Bool} {f : Face}

abbrev Adept (x : Atlas F B U V) (c) :=
  {w : x.ways c // (x.rise c).Adept w}

abbrev adeptEp (x : Atlas F B U V) (e : Bool) (w : x.spin c) : x.Adept c :=
  ⟨x.epi e w,trivial⟩

abbrev Taper (x : Atlas F B U V) :=
  ∀ᶠ j in V.f, (x.z j).Span

lemma cooler (h : x.Taper) (ρ : d.Reindex c)
    (p : x.pack d)
    (hp : (x.rise c).Adept (.slot d ρ e p)) : x.Cool p :=
  ⟨hp.1,h.mono hp.2⟩

namespace Cache

abbrev carriage (z : Cache k n T) (f : Face) (w : x.ways c) : z.Chamber f c :=
  ⟨z.noonScene f w,.id _⟩

abbrev seat (z : Cache k n T) (f : Face) (w : x.ways c) :=
  (z.carriage f w).venue.C

structure Carousel (z : Cache k n T) (f) where
  ep (c : Cabin) (e : Bool) (w : x.spin c) : z.seat f (x.epi e w) ⟶ (hall (x.horn f c e)).C
  recore {c d : Cabin} (ρ : d.Reindex c) (w : x.ways c) (v : x.ways d) :
    Policy.Recore ρ w v → (z.seat f w ⟶ z.seat f v)

namespace Carousel

variable {z : Cache k n T}

structure Runs [Horizon] (b : Tablet)
    (r : z.Carousel b.d.f) (m : z.Patron b.d.f)
    (g : x.Crossing b.d.f) : Prop where
  resonance : Resonance k g
  taper : x.Taper
  vault : Vault z
  splendor : z.Splendor b
  small (c' : Cabin) (w : x.ways c') : (z.carriage b.d.f w).Small
  ep (c' : Cabin) (e : Bool) (w : x.spin c') : m.Refrain (z.carriage b.d.f (x.epi e w)) e (r.ep c' e w)
  recore {c' d' : Cabin} (ρ : d'.Reindex c') (w : x.ways c') (v : x.ways d') (h) :
    m.Ripple (z.carriage b.d.f w) (z.carriage b.d.f v) (r.recore ρ w v h)

abbrev Arrival (z : Cache k n T) (f) :=
  ∀ (c) (w : x.Adept c), (z.carriage f w.val).offer

abbrev card (z : Cache k n T) (f) (w : x.ways c) : Wedge.Picture (z.seeds f c) where
  C := z.seat f w
  gen := (z.carriage f w).gen

abbrev slit (x : Atlas F B U V) (f : Face) : Wedge.Picture (Wick.seeds x.old f) where
  C := (hall (x.east f)).C
  gen := tag _ (x.gate f)

structure Rides (r : z.Carousel f) (g : x.Crossing f) (p : Arrival z f) : Prop where
  padded : ((x.east f).gen .direct).Padded (x.gate f)
  passport (c : Cabin) (w : x.Adept c) :
    (hall (x.east f)).Passport (z.carriage f w.val).venue (.id _) 1 (p c w)
  pass (c : Cabin) : Wedge.Picture.Pass
    (fun _ => slit x f)
    (fun w : x.Adept c => card z f w.val) (p c)
  ep (c : Cabin) (e : Bool) (w : x.spin c) :
    p c (x.adeptEp e w) ≫ r.ep c e w = g e ≫ x.reed f c e
  recore {c d : Cabin} (ρ : d.Reindex c) (w : x.Adept c) (v : x.Adept d) (h) :
    p c w ≫ r.recore ρ w.val v.val h = p d v

variable [Horizon] [PricingAPI] [PrismLaw] [SealLaw] [MintLaw]
variable {b : Tablet} {r : z.Carousel b.d.f} {m : z.Patron b.d.f}
variable {g : x.Crossing b.d.f} (h : Runs b r m g)
include h

lemma Runs.launch (w : x.Adept c) : m.Heard (z.carriage b.d.f w.val) := by
  obtain ⟨w,a⟩ := w
  cases w with
  | ep e s => exact m.launch_epi h.vault h.splendor e s
  | slot d ρ e p =>
    let w : x.ways c := .slot d ρ e p
    let v := x.slot e p
    have hr : Policy.Recore ρ w v := .slot ..
    exact (h.recore ρ w v hr).reflect h.resonance
      (h.small _ _) (h.small _ _)
      (m.launch_slot h.vault h.splendor e p (cooler h.taper ρ p a))

theorem Runs.rides : ∃ p, Rides r g p := by
  let p : Arrival z b.d.f := fun _ w => (h.launch w).response
  have s (c) (w : x.Adept c) : m.Plays (z.carriage b.d.f w.val) (p c w) :=
    (h.launch w).plays
  exact ⟨p, {
    padded := h.resonance.prepared.padded
    passport c w := (s c w).passport h.resonance (h.small _ _)
    pass c := Wedge.Picture.pass_signal (m.signal c) ((m.pigeon c).full _)
      (fun w => (Broadcast.onGen (s c w)).some)
    ep c e w := (s c _).epic h.resonance (h.ep c e w)
    recore ρ w v a := (s _ w).across h.resonance (s _ v)
      (h.small _ _) (h.recore ρ w.val v.val a) }⟩

end Carousel

namespace Patron

variable [Horizon] {z : Cache k n T} {b : Tablet}
variable (h : z.Splendor b)
variable (m : z.Patron b.d.f) (s : z.Estate b.d.f c)
variable {w : x.spin c} (royal : s.Royal e w)

abbrev tune : z.Lute b.d.f c where
  b := b
  m := m
  h := h.bound.binding c
  s := s
  e := e
  w := w
  ep := royal
  y := folioA n b c e

lemma refrain (v : Vault z) (p : (tune h m s royal).Arrow)
    (unit : UnitPrice p)
    (hp : (tune h m s royal).Played p) :
    m.Refrain (z.carriage b.d.f (x.epi e w)) e p where
  unit := unit
  across u y := Lute.relay u y (h.verdant c) (l := tune h m s royal)
    ⟨v.ep c e w,h.bound.across c e⟩ hp
end Patron

end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

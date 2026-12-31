module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Pages
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wind

/-!
# Operational credentials

Here *fare* is the passport needed (and not a payment). Ignition
and fare are about films/campaigns without era age requirements.
We separate internal (`FerryFare`) and salt-water (`SeaFare`) traffic.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}

open Supply Emission

/-- A *static* passenger list for the era. -/
structure Roster (g : Config F) where
  face : Face
  colors : Col → g.clock.Color
  ne : face.Nonempty
  short (a) : g.d.Short g.clock (colors a)

namespace Roster

variable (p : Roster g) {I : Type} {L : Ac.{0}} [Tensor L]

abbrev ramp (I : Type) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I :=
  ⟨p.face, fun _ => p.colors⟩

/-- On a generic bureau. This is `workPatch` when using a spark. -/
abbrev patch (G : GGov g L) : (G.script.theme I).Patch :=
  fun _ => G.bureau.request () p.face p.colors

/-- On an actual film. -/
abbrev sites {s : Stage g.d.N} {Ang : Type} {q : Nat.Primes}
    (Q : Service g.setup L q) (y : s.Packet) (B : Vice.Book s Ang q I) :=
  fun i => g.coast Q.scope y (B.k i) (B.z i) p.colors

end Roster

variable [VelocityKit.{0}] [Reamp.{0}]

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

variable {I J K' : Type} {E : UFrame I} {R : UFrame J} {T : UFrame K'}

/-- A ferry between era chambers. -/
structure FerryFare (_ : Cumulus W S h hs)
    {x y : Ship W.store (W.gsys S (h.next hs)).op} {v : I → x.View} {w : J → y.View} {b : E.Branch R}
    (f : Ferry x v y w b) : Prop where
  sound : ∀ᶠ i in E.f, f.cruise.Sound (.still _ _) i
  fair : f.cruise.Fair W.shop
  ignited : (f.shift W.shop).Ignited (x.buttons W.shop v) (y.buttons W.shop w)
  goes (p : Roster g) :
    (f.shift W.shop).Goes (p.patch (W.G S (h.next hs))) (p.patch (W.G S (h.next hs)))
      p.face (fun _ => 1)

variable (e : Donor W.T.K) (he : e.p ∉ g.S₀) (ha : e.p ∉ S)

variable {x : Ship W.store (W.gsys S (h.next hs)).op} {v : I → x.View} {w : J → Multiplier} {b : E.Branch R}

/-- Conditions for one year of a cruise ending in actual port.
The `Guards` condition here is lane-specific since the two ships may use
different-sized stores. -/
structure SeaFine (B : Vice.Book (h.next hs) c.Ang e.p J)
    (k : Cruise x v (W.haven e he).ship w b) (i : I) : Prop where
  sound : k.Sound (c.dispatch e he ha B).head i
  fine : k.Fine W.shop i
  guards (l : Set ℕ) : l.Nonempty →
    (k.tour W.shop i).wind.Guards (b.over i) (x.loc (W.routes.place l))
      (fun _ => (W.road e he).place l)

/-- Across the sea, to actual port. -/
structure SeaFare (B : Vice.Book (h.next hs) c.Ang e.p J)
    (k : Cruise x v (W.haven e he).ship w b) : Prop where
  clear : (c.dispatch e he ha B).Clear b
  fair : k.Fair W.shop
  licensed : ∀ᶠ i in E.f, c.SeaFine e he ha B k i
  ignited : (k.shift W.shop).Ignited (x.buttons W.shop v) ((W.haven e he).ship.buttons W.shop w)
  goes (p : Roster g) :
    (k.shift W.shop).Goes (p.patch (W.G S (h.next hs)))
      ((W.Q e he).film.patch (p.sites (W.Q e he) (py h hs) B)) p.face (fun _ => 1)

/-- Dispatch readably lands in port, ferry connections share its fare,
and connections meet at each licensed year of their initial ferry. -/
structure Receipt (B : Vice.Book (h.next hs) c.Ang e.p J)
    (b : E.Branch R) (u : I → Multiplier) (w : J → Multiplier) : Prop where
  soundOver : Nub.SoundOver b (py h hs) B.k B.z
  row (i : I) : (c.dispatch e he ha B).Row b B.ζ u (realView w) i
  live : (c.dispatch e he ha B).Live b B.ζ u (realView w)
  fine (i : I) : c.SeaFine e he ha B (c.read e he ha B b u w) i
  fare : c.SeaFare e he ha B (c.read e he ha B b u w)
  board {K' : Type} {T : UFrame K'}
      {x : Ship W.store (W.gsys S (h.next hs)).op}
      {v : K' → x.View} {a : T.Branch E} {f : Ferry x v c.d.vert u a} :
    c.d.Crew x → f.OK → c.SeaFare e he ha B (c.board e he ha B f b w)
  meet {K' : Type} {T : UFrame K'}
      {x : Ship W.store (W.gsys S (h.next hs)).op}
      {v : K' → x.View} {a : T.Branch E} {f : Ferry x v c.d.vert u a}
      {i : K'} :
    c.d.Crew x → (f.leg i).SelfSafe (a.over i) →
    c.SeaFine e he ha B (c.board e he ha B f b w) i ∧
      f.cruise.Angle (c.read e he ha B b u w) (c.board e he ha B f b w) i

end Cumulus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

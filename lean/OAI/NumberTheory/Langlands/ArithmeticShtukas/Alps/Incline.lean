module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tilt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Relabel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Draught

/-!
# Posting upon growth of a deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

open Rise Rise.Season
variable [JacketKit]
variable {e : Deck U}

omit [JacketKit] in
lemma slope (c : t.DayRights s l y Flt) {r' : x.Forms t}
    (h : x.Stay t f d r) (h' : x.Stay t f e r')
    (le : d ⊆ e) (agr : Theme.Agree d r r') :
    ∀ᶠ i in U.f, Slope s r r' i :=
  let m := c.mood.charter
  (h.ok.enlarges h'.ok le agr).mono fun i k =>
    ⟨h.sound i,h'.sound i,k,m.ready.on,((t.charter _ m).key _).shiny.toReady⟩

variable [Dust.ChartKit]

namespace Maze

variable (M : Maze t w z L Q) (k : Floor z U)
variable {r r' : k.x.Forms t}

omit [JacketKit] in
lemma incline (e : Deck U) (i : I) (h : Slope s r r' i) (y b) (X)
    (sub : X ⊆ trayWords r i) (p : X.Plain) :
    (M.plates k r y b).cut i X ≍ (M.plates {k with deck := e} r' y b).cut i X :=
  Issuer.relabel (i := k.issuer t) h.ready h.prev h.next h.enlarges
    (M.dye k (M.sales k) y b i) sub p

end Maze


namespace Prairie
variable (P : Prairie μ c)
include P

lemma thin_incl {r' : x.Forms t}
    (h : x.Stay t f d r) (h' : x.Stay t f e r')
    (u : x.Reads) (le : d ⊆ e) (agr : Theme.Agree d r r') :
    (h.thin c).Posts (h'.thin c) (x.inclBridge s r r' U) u u :=
  Vase.Tilt.post (P.thin h).buoyant (P.thin h').buoyant
    (Vase.tilt_flat _ _ (slope c h h' le agr) (P.flat h) (P.flat h')) u

variable {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)

lemma paid_incl (k : Maze.Floor z U)
    {r r' : k.x.Forms t} (e : Deck U)
    (h : k.Tower μ f r)
    (h' : Maze.Floor.Tower {k with deck := e} μ f r')
    (u : k.x.Reads) (le : k.deck ⊆ e) (agr : Theme.Agree k.deck r r') :
    (pay.paid k h).Posts (pay.paid _ h') (k.x.inclBridge s r r' U) u u :=
  Vase.Tilt.post (P.paid pay h).buoyant (P.paid pay h').buoyant
    (Vase.tilt_paid _ _ (slope c h.stay h'.stay le agr)
      (P.plates pay h) (P.plates pay h') (M.incline k e)) u

end Prairie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

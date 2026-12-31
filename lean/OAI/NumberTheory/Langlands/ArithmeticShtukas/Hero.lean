module

public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Altimeter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arches
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

/-!
# Epic payment

We require a spoke over the epic map into the visit's legacy booth.
We ask it at prescribed height, thus with clearance for the EP page.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Alps.Rise

open Tyrol

variable {x : Rise l y I} {d : Deck U} {r : x.Forms t}

/-- Bare Route eligibility gives Stay. -/
lemma Port.stay (ox : Oxygen t hp s l y f) (h : x.Port t f d r) :
    x.Stay t f d r where
  toStatus := h.toStatus
  pages := h.snow.page_exists ox
  span := h.spans.mono fun _ a => a.wide

omit [QLinear B.N] in
/-- Paid Bay eligibility gives Tower. -/
lemma TallPort.tower {μ : Mist l y t} {H}
    (h : x.TallPort μ f d r H) : x.Tower μ f d r H where
  toStatus := h.toStatus
  toTall := h.toTall
  span := h.spans.mono fun _ a => a.wide

end Alps.Rise

open Mitten Lander Custodian Epic Mirror Teller Wall Cabinet

variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Flt : Fleet B.rates p} {w : m.Warranty s l Flt}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {z : Island l y}

namespace Alps.Maze

/-- The visit's booth as a stall on the direct legacy theater. -/
abbrev epStall (ma : Maze t w z L Q) (k : Floor z U)
    (e : Bool) (n : k.x.Pages m) (u : (k.epRun w).Lit) :
    Tyrol.Stall Q (k.x.theater w.polished s U f n) :=
  (ma.epTill k e n u).deposit.asStall

end Alps.Maze

namespace Tyrol

open Alps

def Bay.Speaks {M : Model t w.polished s l y} (Y : Bay M Q z)
    (μ : Mist l y t) (ma : Maze t w z L Q) : Prop :=
  ∀ {I : Type} {U : UFrame I} (k : Maze.Floor z U) {r e n},
    k.x.TallPort μ f k.deck r k.H →
    k.x.Clear μ f k.deck r k.H e n →
    ∀ u τ,
      (Y.stall U k.cabin r k.H k.deck (k.x.ep e τ)).Spoke
        (ma.epStall k e n u)
        (M.epic U k.x f r e τ n)

/-- Having the required movement in both regimes (bare and paid).
Given a mist by Q and a unary face, desired result of F construction. -/
def Transit (w : m.Warranty s l Flt) (v : t.Valid)
    (M : Model t w.polished s l y) (μ : Mist l y t) (f : Face) : Prop :=
  ∃ T : Rail M f, ∃ n, T.Valid n ∧
    ∀ {z : Island l y}, Climbs μ f z →
    ∀ {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      (ma : Maze t w z L Q),
        ma.Finance v → ∃ Y : Bay M Q z, Y.Valid μ T n ∧ Y.Speaks μ ma

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas

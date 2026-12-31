module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Baton
public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.DisplayAPI

/-!
# Couloir: simple direct movements in D

The horizontal routes addressed here are all `Direct`: a token-level
transported arrow and corresponding scene motion, which also preserves
the fares (scale one).

We formulate these on an activated mist. Bare departs from and arrives at
stations using possibly wider guards than their sleeves (but with a Tale,
i.e. at each width if not the exact base width we have at hand
legitimate paid mechanics too). Paid uses a common legend and plan
throughout. The moves here never change the palette or the living cabin.

* Incl: deck growth, thus record changes too
* Height: can always shrink heights
* Replay: literal reindexing of records. A switched slot reading policy
  is allowed as well.

A separate class of routes will address change of cabin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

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


variable [JacketKit] {Flt : Fleet B.rates p}
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)

open Wall

variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

namespace Maze.Finance

variable {μ} {w : m.Warranty s l Flt} {M : Maze t w z L Q}
variable (pay : M.Finance v) (k : Maze.Floor z U) {r : k.x.Forms t}

abbrev station (h : k.Tower μ f r) (u : k.x.Reads) :=
  ((pay.paid k h).platform u).full.scene Q.footing.cone

end Maze.Finance

def Drains (H K : I → ℝ) : Prop :=
  ∀ i, Cloud.normalize (K i) ≤ Cloud.normalize (H i)

structure CornicePaid {M : Maze t c.mood z L Q}
    (pay : M.Finance c.amber.valid) : Prop where
  climb {I : Type} {U : UFrame I} (k : Maze.Floor z U)
      {r r' : k.x.Forms t} {d : Deck U}
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower {k with deck := d} μ f r') (u : k.x.Reads)
      (inc : (pay.paid k h).rd.climbs (pay.paid _ h').rd c.amber.valid U f k.H) :
    k.deck ⊆ d → Theme.Agree k.deck r r' →
    ∃ a, Direct (pay.station k h u) (pay.station _ h' u) (inc.seeds _) a
  drain {I : Type} {U : UFrame I} (k : Maze.Floor z U)
      {r : k.x.Forms t} {H : I → ℝ}
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower {k with H := H} μ f r)
      (n : Drains k.H H) (u : k.x.Reads) :
    ∃ a, Direct (pay.station k h u) (pay.station _ h' u)
      ((Hedge.widen (H := (pay.paid _ h').hedge)
        ((pay.paid k h).rd.sheds c.amber.valid U n)).box (.id _)) a
  retrace {I J : Type} {U : UFrame I} {V : UFrame J} (π : V.Reindex U)
      (k : Maze.Floor z U) {r : k.x.Forms t} {d : Deck V}
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower ⟨d,k.cabin,k.H ∘ π⟩ μ f (fun j => r (π j)))
      {u : _} {w : _} :
    Policy.Replay π u w →
    ∃ a, Direct (pay.station k h u) (pay.station _ h' w)
      (((pay.paid k h).rd.reprise c.amber.valid f k.H π).seeds _) a


/-- Incidence across decks. No mist/Tale needed. -/
structure Belay : Prop where
  incl {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face}
      {r r' : x.Forms t} {d e : Deck U}
      (rd : x.RawD s r) (rd' : x.RawD s r') (H : I → ℝ) :
    x.Status t f d r → x.Status t f e r' →
    d ⊆ e → Theme.Agree d r r' →
    rd.climbs rd' c.amber.valid U f H ∧ rd.likes rd' c.amber.valid U f H

structure Cornice : Prop extends Belay c where
  climb {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face}
      {r r' : x.Forms t} {d e : Deck U} {H : I → ℝ}
      (h : x.Stay t f d r) (h' : x.Stay t f e r') (u : x.Reads) :
    Tale μ c (h.bare c H) → Tale μ c (h'.bare c H) →
    d ⊆ e → Theme.Agree d r r' →
    ((h.bare c H).rd.climbPtr (h'.bare c H).rd c.amber.valid U f H u).Ray
  drain {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face}
      {r : x.Forms t} {d : Deck U} {H K : I → ℝ}
      (h : x.Stay t f d r) (u : x.Reads) :
    Tale μ c (h.bare c H) → Tale μ c (h.bare c K) →
    Drains H K →
    ((h.bare c H).rd.drainPtr c.amber.valid U f H K u).Ray
  retrace {I J : Type} {U : UFrame I} {V : UFrame J} {x : Rise l y I} {f : Face}
      {r : x.Forms t} {d : Deck U} {e : Deck V} {H : I → ℝ} (π : V.Reindex U)
      (h : x.Stay t f d r)
      (h' : (x.pre π).Stay t f e (fun j => r (π j))) {u : _} {w : _} :
    Tale μ c (h.bare c H) → Tale μ c (h'.bare c (H ∘ π)) →
    Policy.Replay π u w →
    ((h.bare c H).rd.retracePtr c.amber.valid f H π u w).Ray
  paid {f : Face} {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      {R : Roster} {K : Wall.Shape R} {Q : Counter K f} {M : Maze t c.mood z L Q}
      (pay : M.Finance c.amber.valid) :
    CornicePaid μ c pay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

end
end

/-! Closure interface, given base era ambient qualifications. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply

class CorniceKit : Prop where
  cornice [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {m : Actual B p} {t : Timbral m}
      {g : Foundry B S} {s : g.Shop}
      {Flt : Fleet B.rates p} {μ : Mist l y t} {c : t.DayRights s l y Flt} :
    Snowman c μ → (∀ a, Display.Separable a t.pod) → Cornice μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Bridges
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Canopy

/-!
# Post across Rise pairs (inclination, replay, narrowing); canopies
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

variable {J : Type} {V : UFrame J}
variable {x' : Rise l y J}
variable [JacketKit]

namespace Arena

/-- Whatever the markers, a level posting exists. -/
def Posts (a : Arena x t s U f D ι) (b : Arena x' t s V f D ι)
    (B : Cart.Bridge a.engine b.engine) (u : x.Reads) (w : x'.Reads) : Prop :=
  ∀ m n, ∃ P : Cart.Post B (a.vase.desk a.rd a.v u m) (b.vase.desk b.rd b.v w n), P.Level

end Arena

open Wall

variable {Flt : Fleet B.rates p}
  (μ : Mist l y t) (c : t.DayRights s l y Flt)

structure DrydockPaid {Z : Finset ℕ} {σ : Type}
    {z : Island l y} {L : Legend l y Z σ}
    {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
    {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid) : Prop where
  canopy {I : Type} {U : UFrame I} (k : Maze.Floor z U) {r : k.x.Forms t}
      (h : k.Tower μ f r) (u : k.x.Reads) :
    Nonempty (pay.Canopy k h u)
  narrow {I : Type} {U : UFrame I} (k : Maze.Floor z U) {r : k.x.Forms t}
      (H : I → ℝ)
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower {k with H := H} μ f r) (u : k.x.Reads) :
    (∀ i, Cloud.normalize (H i) ≤ Cloud.normalize (k.H i)) →
    (pay.paid k h).Posts (pay.paid _ h') (k.x.selfBridge s r U) u u
  replay {I J : Type} {U : UFrame I} {V : UFrame J} (π : V.Reindex U)
      (k : Maze.Floor z U) {r : k.x.Forms t} (d : Deck V)
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower ⟨d,k.cabin,k.H ∘ π⟩ μ f (fun j => r (π j))) {u : _} {w : _} :
    Policy.Replay π u w →
    (pay.paid k h).Posts (pay.paid _ h') (k.x.replayBridge s r π) u w
  incl {I : Type} {U : UFrame I} (k : Maze.Floor z U)
      {r r' : k.x.Forms t} (d : Deck U)
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower {k with deck := d} μ f r') (u : k.x.Reads) :
    k.deck ⊆ d → Theme.Agree k.deck r r' →
    (pay.paid k h).Posts (pay.paid _ h') (k.x.inclBridge s r r' U) u u

/-- Existence of the postings offered here, and Canopy. -/
structure Drydock : Prop where
  incl {I : Type} {U : UFrame I} {x : Rise l y I} {r r' : x.Forms t}
      {d e : Deck U} {f : Face} (h : x.Stay t f d r)
      (h' : x.Stay t f e r') (u : x.Reads) :
    d ⊆ e → Theme.Agree d r r' →
    (h.thin c).Posts (h'.thin c) (x.inclBridge s r r' U) u u
  replay {I J : Type} {U : UFrame I} {V : UFrame J} (π : V.Reindex U)
      {x : Rise l y I} {r : x.Forms t} {f : Face} {d : Deck U} {e : Deck V}
      (h : x.Stay t f d r)
      (h' : (x.pre π).Stay t f e (fun j => r (π j))) {u : _} {w : _} :
    Policy.Replay π u w →
    (h.thin c).Posts (h'.thin c) (x.replayBridge s r π) u w
  paid {f : Face} {Z : Finset ℕ} {σ : Type}
      {z : Island l y} {L : Legend l y Z σ}
      {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid) :
    DrydockPaid μ c pay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

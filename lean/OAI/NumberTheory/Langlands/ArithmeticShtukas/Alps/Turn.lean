module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanBox
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice

/-!
# Reversibility of two paid direct motions

We include also horizontal resolution (even jointly through yaws).
For `climb`, we ask a cofinality condition. These are criteria to reverse
already-earned direct motions, not existence of such motions.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
variable {Flt : Fleet B.rates p} (μ : Mist l y t) (c : t.DayRights s l y Flt)
variable {z : Island l y} {R : Wall.Roster} {K : Wall.Shape R} {Q : Wall.Counter K f}
variable {Z : Finset ℕ} {τ : Type} {L : Legend l y Z τ}
variable {M : Maze t c.mood z L Q}

structure Aligner (pay : M.Finance c.amber.valid) : Prop where
  climb {I : Type} {U : UFrame I} (k : Maze.Floor z U)
      {r r' : k.x.Forms t} {d : Deck U}
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower {k with deck := d} μ f r') (u : k.x.Reads)
      (inc : (pay.paid k h).rd.climbs (pay.paid _ h').rd c.amber.valid U f k.H) :
    k.deck ⊆ d → Theme.Agree k.deck r r' →
    (∃ a ∈ k.deck, ∀ b ∈ d, b.tempo ≤ a.tempo) →
    ∀ a, Direct (pay.station k h u) (pay.station _ h' u) (inc.seeds _) a →
      IsIso a ∧ ∃ q, ((gens (pay.station _ h' u)).curry q).Resolves inc.graph
  drain {I : Type} {U : UFrame I} (k : Maze.Floor z U)
      {r : k.x.Forms t} {H : I → ℝ}
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower {k with H := H} μ f r)
      (n : Drains k.H H) (u : k.x.Reads) :
    let j := Hedge.widen (H := (pay.paid _ h').hedge)
      ((pay.paid k h).rd.sheds c.amber.valid U n)
    ∀ a, Direct (pay.station k h u) (pay.station _ h' u) (j.box (.id _)) a →
      IsIso a ∧ ∃ q, ((gens (pay.station _ h' u)).curry q).Resolves j

end

class AlignerKit : Prop where
  align
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
    {Flt : Fleet B.rates p} {c : t.DayRights s l y Flt} {μ : Mist l y t}
    {z : Island l y} {R : Wall.Roster} {K : Wall.Shape R} {Q : Wall.Counter K f}
    {Z : Finset ℕ} {τ : Type} {L : Legend l y Z τ}
    {M : Maze t c.mood z L Q}
    (sep : ∀ z, Display.Separable z t.pod)
    (snow : Snowman c μ)
    (pay : M.Finance c.amber.valid) :
    Aligner μ c pay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

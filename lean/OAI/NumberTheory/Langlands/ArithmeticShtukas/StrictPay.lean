module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CablePay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cairn

/-!
# The remaining strict salary spokes

The seed motion on groves commutes strictly with sending the
same seed to a hedge with fewer guard conditions. Factors of
this calculation are written once for arbitrary hedges (to
avoid repeating expensive definitional equalities).
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SendsTo

open LatticeModifications PIT

variable {I J : Type} {M N : Machine I} {k k' : Hedge M}

lemma incl_sq {R : M.Revision} {l l' : Hedge (M.revise R)}
    (i : k.Includes l) (j : k'.Includes l') (u : SendsTo k' k) (v : SendsTo l' l) :
    u.graph.comp i.graph = j.graph.comp v.graph := rfl

lemma reprise_sq {π : J → I} {l l' : Hedge (M.retake π)}
    (i : k.Reprise π l) (j : k'.Reprise π l') (u : SendsTo k' k) (v : SendsTo l' l) :
    u.graph.comp i.graph = j.graph.comp v.graph := rfl

lemma duct_sq {l l' : Hedge N} {X} {d : Duct M N X}
    (i : d.Clear k l) (j : d.Clear k' l') (u : SendsTo k' k) (v : SendsTo l' l) :
    u.graph.comp i.graph = j.graph.comp v.graph := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SendsTo

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freight

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {f : Face}
variable {μ : Mist l y t} {c : t.DayRights s l y Flt}
variable [JacketKit]
variable (snow : Snowman c μ) (sep : ∀ a, Display.Separable a t.pod)
open Mitten Cabinet Teller Wall
variable {z : Island l y}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {M : Maze t c.mood z L Q}

variable [CanvasLaw] [CastLaw] [Chord.PlayLaw]
variable (he : Hearth c μ) (co : Cornice μ c)
variable (d : Freight c μ M U)
include he co

omit [Chord.PlayLaw] in
theorem up_strict {d' : Deck U} {r'}
    (h : Maze.Floor.Tower { d.k with deck := d' } μ f r')
    (hi : d.k.deck ⊆ d') (ag : Theme.Agree d.k.deck d.r r') (α) :
    let e := d.redock h
    ∃ j : d.wide.rd.climbs e.wide.rd c.amber.valid U f d.k.H,
      (d.twin α).StrictSpoke (e.twin α) (d.cable α) (e.cable α) j.graph
        (d.thin.rd.climb e.thin.rd c.amber.valid U f d.k.x.W₀ α) := by
  let e := d.redock h
  have thin := co.climb _ _ α d.taleThin e.taleThin hi ag
  have wide := co.climb _ _ α d.taleWide e.taleWide hi ag
  have i : d.thin.rd.climbs e.thin.rd c.amber.valid U f d.k.x.W₀ := thin.ok
  have j : d.wide.rd.climbs e.wide.rd c.amber.valid U f d.k.H := wide.ok
  obtain ⟨_,paid⟩ := (co.paid d.fin).climb d.k d.tower h α j hi ag
  exact ⟨j, strictSpoke (d.cable_paid α he co) (e.cable_paid α he co)
    (i := i.graph) (j := j.graph) thin.direct wide.direct paid (SendsTo.incl_sq i j)⟩

theorem up {d' : Deck U} {r'}
    (h : Maze.Floor.Tower { d.k with deck := d' } μ f r')
    (hi : d.k.deck ⊆ d') (ag : Theme.Agree d.k.deck d.r r') (α) :
    (d.shop α).Spoke ((d.redock h).shop α)
      (d.thin.rd.climb (d.redock h).thin.rd c.amber.valid U f d.k.x.W₀ α) := by
  obtain ⟨_,l⟩ := d.up_strict he co h hi ag α
  exact l.spoke

theorem back {J : Type} {V : UFrame J} (π : V.Reindex U) {d' : Deck V}
    (h : Maze.Floor.Tower ⟨d', d.k.cabin, d.k.H ∘ π⟩ μ f (fun j => d.r (π j)))
    {α β} (pol : Policy.Replay π α β) :
    (d.shop α).Spoke ((d.redock h).shop β)
      (d.thin.rd.retrace c.amber.valid f d.k.x.W₀ π α β) := by
  let e := d.redock h
  have thin := co.retrace π _ _ d.taleThin e.taleThin pol
  have wide := co.retrace π _ _ d.taleWide e.taleWide pol
  have i := d.thin.rd.reprise c.amber.valid f d.k.x.W₀ π
  have j := d.wide.rd.reprise c.amber.valid f d.k.H π
  obtain ⟨_,paid⟩ := (co.paid d.fin).retrace π d.k d.tower h pol
  exact (strictSpoke (d.cable_paid α he co) (e.cable_paid β he co)
    (i := i.graph) (j := j.graph) thin.direct wide.direct paid (SendsTo.reprise_sq i j)).spoke

theorem curve (ca : Cairn μ c) {k'} (ρ : Cabin.Reindex k' d.k.cabin)
    (h : Maze.Floor.Tower { d.k with cabin := k' } μ f
      (d.k.x.paint c.amber.valid ρ d.r))
    {α β} (pol : Policy.Recore ρ α β) :
    (d.shop α).Spoke ((d.redock h).shop β)
      (d.thin.rd.bend c.amber.valid ρ (d.redock h).thin.rd U f d.k.x.W₀ α β) := by
  let e := d.redock h
  have thin := ca.bend (x := d.k.x) (r := d.r) ρ _ _ d.taleThin e.taleThin pol
  have wide := ca.bend (x := d.k.x) (r := d.r) ρ _ _ d.taleWide e.taleWide pol
  have i := d.thin.rd.clear c.amber.valid ρ e.thin.rd thin.ok U f d.k.x.W₀
  have j := d.wide.rd.clear c.amber.valid ρ e.wide.rd thin.ok U f d.k.H
  obtain ⟨_,paid⟩ := (ca.paid d.fin).bend d.k ρ d.tower h thin.ok pol
  exact (strictSpoke (d.cable_paid α he co) (e.cable_paid β he co)
    (i := i.graph) (j := j.graph) thin.direct wide.direct paid (SendsTo.duct_sq i j)).spoke

theorem curve_swirl (ca : Cairn μ c) {k'} (ρ : Cabin.Reindex k' d.k.cabin)
    {r'} (h : Maze.Floor.Tower { d.k with cabin := k' } μ f r')
    (eq : d.k.x.paint c.amber.valid ρ d.r = r')
    {α β} (pol : Policy.Recore ρ α β) :
    (d.shop α).Spoke ((d.redock h).shop β)
      (d.thin.rd.swirl ρ (d.redock h).thin.rd c.amber.valid U f d.k.x.W₀ α β) := by
  subst r'
  rw [Rise.RawD.swirl_exact]
  exact d.curve he co ca ρ h pol

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freight

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FreightCar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth

/-!
# Strict salary challenge: pay the discount

On a tower the salary discount itself is a strict motion on bare seeds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SendsTo

open LatticeModifications PIT

lemma widen {I : Type} {M : Machine I} (k : Hedge M) {g : Guard M}
    (h : g.Narrower k.guard k.st.U) :
    SendsTo (k.withGuard g) k where
  grown w := ⟨w.usage,w.width,w.bound⟩
  legal _ _ _ w := w.widen h

lemma sq {I : Type} {M : Machine I} {k m : Hedge M}
    {g : Guard M} (h : g.Narrower m.guard m.st.U)
    (u : SendsTo (m.withGuard g) k) (v : SendsTo m k) :
    u.graph.comp (.id _) = (PIT.Hedge.widen (H := m) h).comp v.graph := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SendsTo

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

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

section
variable {H : I → ℝ} {d : Deck U}

omit [VelocityKit] [GenericKit] [Blend] [Brew] [Serre.Available]
  [JacketKit] [Wires.ExtensionKit] in
lemma Base.High.zero_lt {b : Base l y I} (h : b.High U d H) (i) : 0 < H i :=
  lt_of_lt_of_le (b.window i).property (h.tall i)

end

namespace Freight

variable (d : Freight c μ M U) (α : d.k.x.Reads)

omit [JacketKit] in
lemma downhi : Drains d.k.H d.k.x.W₀ := by
  intro i
  rw [Cloud.normalize_pos (d.tower.high.zero_lt i)]
  exact d.tower.high.tall i

omit [JacketKit] in
lemma highdrain {G} (le : d.k.H ≤ G) : Drains G d.k.H := by
  intro i
  have w := d.tower.high.zero_lt i
  rw [Cloud.normalize_pos w, Cloud.normalize_pos (w.trans_le (le i))]
  exact le i

abbrev cable : d.FareDown α :=
  d.wide.rd.drain c.amber.valid U f d.k.H d.k.x.W₀ α

abbrev shop := d.stall (d.cable α)

lemma cable_paid (he : Hearth c μ) (co : Cornice μ c) :
    d.Paid (d.cable α) (f.light (dims S)) where
  discount := by
    have w := co.drain _ α d.taleWide d.taleThin d.downhi
    exact ⟨SendsTo.widen d.thin.hedge w.ok, w.direct⟩
  trim := (he.thyme d.tower.stay d.taleThin).trim α
  valid := he.booth d.fin d.k d.tower α

abbrev redock {J : Type} {V : UFrame J} {k' : Maze.Floor z V} {r'}
    (h : k'.Tower μ f r') : Freight c μ M V :=
  ⟨d.fin,k',r',h⟩

variable [CanvasLaw] [CastLaw] [Chord.PlayLaw]
variable (he : Hearth c μ) (co : Cornice μ c)
include he co

omit [Chord.PlayLaw] in
lemma shorten_strict {H} (h : Maze.Floor.Tower { d.k with H := H } μ f d.r)
    (dr : Drains d.k.H H) :
    let e := d.redock h
    (d.twin α).StrictSpoke (e.twin α) (d.cable α) (e.cable α)
      (Hedge.widen (H := e.paid.hedge) (d.paid.rd.sheds c.amber.valid U dr)) (𝟙 _) := by
  let e := d.redock h
  have wide := co.drain _ α d.taleWide e.taleWide dr
  obtain ⟨_,paid⟩ := (co.paid d.fin).drain d.k d.tower h dr α
  exact strictSpoke (d.cable_paid α he co) (e.cable_paid α he co)
    (d.refl α) (j := Hedge.widen (H := e.wide.hedge) wide.ok) wide.direct paid
    (SendsTo.sq (k := d.thin.hedge) (m := e.wide.hedge) (g := d.wide.hedge.guard) wide.ok)

lemma shorten {H} (h : Maze.Floor.Tower { d.k with H := H } μ f d.r)
    (le : H ≤ d.k.H) :
    (d.shop α).Spoke ((d.redock h).shop α) (𝟙 _) :=
  (d.shorten_strict α he co h ((d.redock h).highdrain le)).spoke

end Freight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

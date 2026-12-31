module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Boating
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freight.FerryWage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CablePay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Booster

/-!
# EP transportation (paid)

Interpret sale for a second billing season: same invoices in
the bare world.
-/

public section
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

variable (d : Freight c μ M U) (k : d.paid.Trail)
variable [CanvasLaw] [CastLaw]

open Lab

lemma joint (bare : d.thin.Mall) (paid : d.paid.Mall)
    (cash : ∃ n, (d.wake k).platform.full.Production (orthant f) n)
    (prod : ∃ n, k.platform.full.Production Q.footing.cone n) :
    d.Joint k (paid.sells k).honors := by
  obtain ⟨s,v,p⟩ := k.shelf paid prod
  obtain ⟨_,q⟩ := cash
  refine ⟨s,v,⟨fun f => paid.narrow k (v.good f),fun f u => ?_⟩⟩
  exact Emporium.Turns.paid (bare.turns (d.wake k) q.toStocked) q
    (paid.pivots k (p f)) _ _

variable [Forge.DialLaw] [SailLaw] [SundayKit] [FlorinLaw] [PorcelainSummons]
include snow sep

omit [CanvasLaw] [CastLaw] in
lemma supply (p) :
    k.Supply p (.id _) Q.footing.cone := by
  have w := (FlorinLaw.bank sep snow).gold d.fin d.k d.tower EventuallyEq.rfl
  exact Arena.Trail.Rigging.summon snow sep d.talePaid
    (.of_wire (w.epic k _) (fun _ => rfl) (k.admit_acceptsD _) (k.admit_acceptsEP _))

theorem paid_pass [Chord.PlayLaw] [MallKit] {a} {n}
    (left : (d.twin k.policy).both.Valid n)
    (right : (d.target k).both.Valid n)
    (drain : d.Discount (α := k.policy) a) :
    (d.stall a).Spoke (d.target k).both.stall (d.thin.rd.ferry c U f k.e k.spin k.n) := by
  have bare := MallKit.mall sep snow d.taleThin.story
  have paid := MallKit.mall sep snow d.talePaid.story
  have s := d.supply snow sep k (paid.sells k).honors
  have t := d.tower.stay.supply snow sep d.taleThin (d.wake k) (bare.sells _).honors
  have j := d.joint k bare paid t.there s.there
  obtain ⟨b,v,z⟩ := j
  exact d.ferry_wage k (boating snow sep) left right s.basic drain ⟨b,v,z⟩
    (s.depart ⟨b,v⟩).2

theorem to_endcap [Chord.PlayLaw] [MallKit]
    [Custodian.Period.TillKit] [DayLaw] [DepositLaw]
    (he : Hearth c μ) (co : Cornice μ c) {e n}
    (hn : d.k.x.Clear μ f d.k.deck d.r d.k.H e n) (τ) :
    (d.shop (d.k.x.ep e τ)).Spoke (M.endcap d.k e n).asStall
      (d.thin.rd.ferry c U f e τ n) := by
  let t : d.paid.Trail := ⟨e,n,hn,τ⟩
  have w := d.cable_paid t.policy he co
  have right := d.fin.endcap_valid (d.fin.visits d.tower.toArea hn.toPageOK d.tower.high)
  exact d.paid_pass snow sep t w.valid right w.discount

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freight

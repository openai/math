module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball.Pathway.Snowball
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Dispatch.Snowstairs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Plateau
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Clap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.MallKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Booster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Assembly
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Latch

/-! # The express samples -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p} [JacketKit]

variable {μ : Mist l y t} {c : t.DayRights s l y Flt} {f : Face}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Cart Rise

open Snowball Lab Venue Emission Emporium
namespace Tyrol

namespace Dispatch

variable {x : Rise l y I} {d : Deck U} {r : x.Forms t}
variable (pact : Dispatch μ c f) (h : x.Stay t f d r) (k : (h.thin c).Trail)

include pact

lemma mall [MallKit] : (h.thin c).Mall :=
  MallKit.mall pact.sep pact.snow (Tale.thin h).story

lemma plays_EP [LatchKit] : k.platform.full.Production f.cone (f.light (dims S)) :=
  ((LatchKit.latch pact.sep pact.snow).polished_ep h k).toProduction

lemma pay [MallKit] [LatchKit] [CanvasLaw] [CastLaw] (p : k.portage)
    {a b : Sparse k.pier.hedge} {e : (sparse k.pier.hedge).graph.edge a b}
    {v : Cart.Invoice Sigma.fst k.saleHedge e}
    (hv : v.Pivots k.office.lamp) (d) :
    v.Paid p ((k.platform.win f.cone).row d) := by
  have w := pact.plays_EP h k
  exact Turns.paid ((pact.mall h).turns k w.toStocked) w hv p d


end Dispatch

variable (μ c f U V) in
/-- A scanning problem at the epic. -/
structure Plunge (x : Rise l y (Σ _ : I, J)) where
  pact : Dispatch μ c f
  d : Deck (U.bindConst V)
  di : I → Deck V
  r : x.Forms t
  e : Bool
  σ : x.Orbit
  n : x.Pages m
  hum : x.Hum t f d di r
  hn : x.PageOK m e d n
  rows : ∀ᶠ i in U.f, (x.row i).PageOK m e (di i) (x.leaf n i)
  choir : (x.burstYears c.mood.polished s).Choir (x.foyer U V)
    (x.burstButtons c.mood.polished s) (dims S) f n

namespace Plunge

variable {x : Rise l y (Σ _ : I, J)}
variable (q : Plunge μ c f U V x)


abbrev h := q.hum.flat
abbrev rd := (q.h.thin c).rd
abbrev α := x.ep q.e q.σ

abbrev sled := q.rd.sled c U V f q.α
abbrev D := q.sled.clip
abbrev A := (x.burstYears c.mood.polished s).clips (x.foyer U V) f q.n

abbrev src := q.sled.front f.cone
abbrev tgt := x.theater c.mood.polished s (U.bindConst V) f q.n
abbrev u := q.rd.ferry c (U.bindConst V) f q.e q.σ q.n

abbrev X := q.rd.chairs c U V f q.α
abbrev Y := x.ushers c.mood.polished s V f q.n
abbrev v := fun i => (q.rd.sprig i).ferry c V f q.e (q.σ ∘ rowIn J i) (x.leaf q.n i)

abbrev L := q.rd.sing c U V f q.α
abbrev R := x.burstScan c.mood.polished s U V f q.n

def Square : Prop := q.L ≫ mixMap U q.X q.Y q.v = q.u ≫ q.R

abbrev φ := q.sled.eff

abbrev showRep := ((x.burstYears c.mood.polished s).scene (x.burst (U.bindConst V)) f q.n).gen .direct

abbrev lines := fun i => gens (q.sled.rear f.cone i)
abbrev acts := (x.burstYears c.mood.polished s).clipRows (x.foyer U V) f q.n .direct

lemma sings : q.sled.Sings f.cone :=
  q.pact.sings q.rd q.hum q.α

lemma D_valid : q.D.Valid := q.sings.valid

lemma A_valid [ClapLaw] : q.A.Valid := q.choir.clips_valid

lemma left : q.D.Emulates (eff := q.φ) (center q.src) (Catalog.family U q.X)
    (gens q.src) q.lines q.L := q.sings.echo

lemma right [BareLaw] : q.A.Emulates (eff := q.φ) q.tgt (Catalog.family U q.Y)
    q.showRep q.acts q.R := by
  have w := (BareLaw.valid _ .direct).sampled q.choir
  exact w

lemma X_crew : Venue.Crew U q.X := ⟨q.hum.ci, inferInstance, q.sings.bounded⟩

lemma Y_crew [BareLaw] : Venue.Crew U q.Y := by
  refine ⟨q.hum.ci, inferInstance, f.light (dims S), ?_⟩
  filter_upwards [q.choir.rows] with i hi
  have w := (bareLaw _ .direct).base.bench hi
  exact w

lemma tgt_bounded [BareLaw] : ∃ n, q.tgt.P.Bench n := by
  have w := (bareLaw _ .direct).base.bench q.choir.full
  exact ⟨_,w⟩


abbrev pins : Pins q.D := ⟨q.D.Pin, fun p => ⟨p.v,p.w,p.eligible⟩⟩

lemma dense : q.src.Dense .direct ((Pathway.feed q.pins q.φ).comp
    ((q.D.forget q.φ).comp (.id _))) :=
  (q.pact.rings q.rd q.hum).pinned q.α

/-! ## Good rows -/

structure Good (i : I) : Prop where
  h : (x.row i).Stay t f (q.di i) (x.form q.r (rowIn J i))
  hn : (x.row i).PageOK m q.e (q.di i) (x.leaf q.n i)

lemma good : ∀ᶠ i in U.f, q.Good i :=
  (q.hum.rows.and q.rows).mono fun _ v => ⟨v.1,v.2⟩

abbrev chute := q.h.trail c q.e q.σ q.n q.hn
abbrev chuteRow {i} (k : q.Good i) :=
  k.h.trail (x := x.row i) c q.e (q.σ ∘ rowIn J i) (x.leaf q.n i) k.hn

lemma fare : Fare (center q.src) q.tgt q.u :=
  q.pact.ferry_fare q.rd q.σ q.h q.hn

lemma fares : ∀ᶠ i in U.f, Fare (q.X i) (q.Y i) (q.v i) := by
  filter_upwards [q.good] with i k
  have w := q.pact.ferry_fare (q.rd.sprig i) (q.σ ∘ rowIn J i) k.h k.hn
  exact w

end Plunge
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas

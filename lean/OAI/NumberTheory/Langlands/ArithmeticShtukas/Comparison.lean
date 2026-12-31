module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Balances
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Tranquil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Light.Passes
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Tide.Winter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Light.Sound

/-!
# Two-donor comparison; successor agreement from balances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}
variable (c : Cumulus W S h hs)

open Ketch
variable {I J M : Type} {Y : UFrame I} {V : UFrame J} {R : UFrame M}

variable {c}
variable [BareLaw] [TicketKit] [CableKit]

namespace Balances
variable {x : Estate W.street}
variable {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {ha : d.p ∉ S}
variable {e : Donor W.T.K} {he : e.p ∉ g.S₀} {hb : e.p ∉ S}
variable (l : c.Light) (charter : c.big.bureau.GCharter (h.next hs))
  (u : c.Balances x d hd ha) (u' : c.Balances x e he hb)
include l charter u u'

lemma equitable [Theme.GrowLaw]
    (agree : (x.tips S h d hd).Same (x.tips S h e he))
    (w : Winter Y V R) (thin : w.Thin) :
    (c.gratuity x d hd ha).Equitable (c.gratuity x e he hb)
      (d := w.voyage.d) w.voyage.ν (c.easterly w).shift := by
  have s := (c.easterly w).shares (c.westerly w) (c.turn _)
    (u.shadows w thin) (u'.shadows w thin)
    (l.pass_east thin) (l.pass_west thin) (fun _ hp => l.knot hp _ _) agree
  apply s.equitable u.pays u'.pays charter
  intro p hp A hA
  exact l.east_channel thin hp hA

lemma equity [Theme.GrowLaw] (agree : (x.tips S h d hd).Same (x.tips S h e he)) :
    c.Equity (c.gratuity x d hd ha) (c.gratuity x e he hb) := by
  intro r hr ν
  let t := c.d.tide (B := W.bg) r
  exact equitable l charter u u' agree _ (t.winter_thin r.width ν hr)

lemma tips_same [RankQuotients.{0}]
    (peace : (c.gratuity x d hd ha).Peace (c.gratuity x e he hb)) :
    (x.tips S (h.next hs) d hd).Same (x.tips S (h.next hs) e he) := by
  intro I Y m p i hp hi
  have long := Voyage.summer_long Y m
  exact Dock.read_eq (c := c.southerly _) (σ := .direct) u.pays u'.pays charter peace
    (u.follows _ long) (u'.follows _ long) (l.pass_south long) hp hi

end Balances

variable [Lab.BookLaw] [RankQuotients.{0}]

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.ascends [Theme.GrowLaw]
    {x : Estate W.street}
    (weather : Weatherproof W) (light : Illumination W)
    (sun : W.street.Sunny)
    (polished : ∀ d hd, (W.act d hd).Polished)
    (gen : x.Generous) (trials : x.Trials) (course : x.Course)
    (tranquil : x.Tranquil) :
    x.Ascends := by
  intro S covers h hs agree d ha e hb
  obtain ⟨c, cap⟩ := weather S h hs covers
  have l := light S h hs c cap
  have wage := gen S h hs c cap l.sound
  have charter := (sun.gen covers (h.next hs)).gUp.charter
  have u := (wage d (at_base covers ha) ha).balances cap (polished _ _) trials course
  have u' := (wage e (at_base covers hb) hb).balances cap (polished _ _) trials course
  have equity := Balances.equity l charter u u' (agree d ha e hb)
  have peace := tranquil S h hs c cap d _ ha e _ hb equity
  intro I Y m p i hp hi
  exact Balances.tips_same l charter u u' peace m hp hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

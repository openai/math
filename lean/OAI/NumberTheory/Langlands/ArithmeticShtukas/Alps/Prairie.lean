module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Bow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetty
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabinet

/-!
# Health at a Palisade arena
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

namespace Arena
variable [AddCommGroup D] (a : Arena x t s U f D ι)

structure Tract : Prop where
  buoyant : a.vase.Buoyant
  hardy : a.Hardy
  aurora : a.Aurora
  calm (u : x.Reads) (p : a.vase.Cargo) :
    a.vase.value p →
      (a.rd.quay p.box).Protected (x.pose a.v u).ray ((x.pose a.v u).rises a.j U)

end Arena

structure Prairie (μ : Mist l y t) (c : t.DayRights s l y Flt) : Prop where
  printing : PrintingKit
  till : Period.TillKit
  fertile {I : Type} {U : UFrame I} {x : Rise l y I}
      {D ι : Type} [AddCommGroup D] [Module ℚ D] {f} {a : Arena x t s U f D ι} :
    Story μ c a → a.Tract

namespace Prairie
variable (P : Prairie μ c)
include P

variable (h : x.Stay t f d r)

lemma thin : (h.thin c).Tract := P.fertile (Tale.thin h).story

lemma bare_ridge {p} (v : (h.thin c).vase.value p) (b) :
    (h.thin c).vase.ridgeLine p b = if b then ⊥ else ⊤ :=
  Vase.sunrise_bare p ((P.thin h).aurora p v (Subsingleton.elim ..)) b

lemma flat : (h.thin c).vase.Sound Sounding.flat :=
  Vase.sound_flat (fun _ v => P.bare_ridge h v false) (fun _ v => P.bare_ridge h v true)

variable {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
    {k : Maze.Floor z U} {r : k.x.Forms t} (h : k.Tower μ f r)

lemma paid : (pay.paid k h).Tract := P.fertile (.paid _ pay k h)

lemma docket (C)
    (e : Cabinet.Earned C (M.era k r (pay.earns h.toStatus h.high).lit)) :
    (pay.paid k h).vase.Sound (Sounding.paid (M.docket k r C)) := by
  let := P.printing
  let := P.till
  exact Vase.sound_paid (P.paid pay h).buoyant.taut (pay.honest h (P.paid pay h).hardy C e)

lemma plates : (pay.paid k h).vase.Sound (Sounding.paid (M.plates k r)) :=
  P.docket pay h _ (pay.earns h.toStatus h.high).earned

end Prairie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

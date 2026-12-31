module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Bank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Chime
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor

/-! Lower layer input for Era minting. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable {r : x.Forms t} {hp : m.Polished} {n : x.Pages m}
  {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
  {Flt : Fleet B.rates p} {d : Deck U}

variable [JacketKit]
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {M : Maze t c.mood z L Q}
open Florin


namespace Arena

variable [AddCommGroup D] (a : Arena x t s U f D ι)

/-- Authority for desk motions, left and EP. -/
structure Backing (K : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι) : Prop where
  ages : a.Ages
  d_ok (reader) : ∃ n, (a.platform reader).full.Polished K n
  d_clutch (reader) : Clutch (a.platform reader).full a.acceptsD
  ep_ok (j : a.Trail) : ∃ n, j.platform.full.Polished K n
  ep_clutch (j : a.Trail) : Clutch j.platform.full j.acceptsEP

variable (a : Arena x t s U f Idle f)

/-- Authority for silver inks (including EP echo). -/
structure SilverBacking : Prop extends a.Backing f.cone where
  nickel : a.Nickel a.beta
  kin (k : a.Trail) u :
    ∀ᶠ w in U.f, (k.passer.enamel w).Kin (a.table.K w).tokens
      ((a.silver u).ink w)
      (fun j => (k.silver (u ∘ Sigma.fst)).ink ⟨w,j⟩)

end Arena

namespace Florin

/-- Authority for gold inks (including EP echo). -/
structure GoldBacking (pay : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r} (h : k.Tower μ f r) : Prop
    extends (pay.paid k h).Backing Q.footing.cone where
  powered : pay.Powered k h (pay.paid k h).beta
  kin (j : (pay.paid k h).Trail) u :
    ∀ᶠ w in U.f, (j.passer.enamel w).Kin ((pay.paid k h).table.K w).tokens
      (((pay.paid k h).gold Q (M.sparkle k r) u).ink w)
      (fun i => (j.gold Q (M.twinkle k j.n j.turns) (u ∘ Sigma.fst)).ink ⟨w,i⟩)

/-- Authority at all arenas needed for minting. -/
structure Backer : Prop where
  silver {I : Type} {U : UFrame I} {x : Rise l y I} {r : x.Forms t}
      {f : Face} {d : Deck U} (h : x.Stay t f d r)
      (H) (run : Tale μ c (h.bare c H)) :
    (h.bare c H).SilverBacking
  gold {I : Type} {U : UFrame I} {f : Face} {R : Roster}
      {K : Wall.Shape R} {Q : Counter K f}
      {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      {M : Maze t c.mood z L Q}
      (pay : M.Finance c.amber.valid)
      (k : Maze.Floor z U) {r} (h : k.Tower μ f r) :
    GoldBacking μ c pay k h

end Florin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

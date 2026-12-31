module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Mint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Platform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Bridges
public import OAI.NumberTheory.Langlands.Passer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Podium
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman

/-! Era minting ABI for samples, inclusion, replay, narrowing and EP. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p₀ : Nat.Primes}
variable {l : S.Scope p₀} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p₀} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable {r : x.Forms t} {hp : m.Polished} {n : x.Pages m}
  {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
  {Flt : Fleet B.rates p₀} {d : Deck U}

variable [JacketKit]
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {M : Maze t c.mood z L Q}

namespace Florin

/-- One left endpoint for bare motions. -/
structure Silver (h : x.Stay t f d r) (H : I → ℝ) (u : I → Print) : Prop where
  cash (p) :
    let +zeta a := h.bare c H
    (a.silver u).Open (a.platform p).full f.cone (f.window f)
  epic (k : (h.bare c H).Trail) (p) :
    let +zeta a := h.bare c H
    (a.silver u).Wire (k.silver (u ∘ Sigma.fst)) k.passer
      (a.platform p).full k.platform.full f.cone False
  incl {d' : Deck U} {r' : x.Forms t}
      (h' : x.Stay t f d' r') (H') (run : Tale μ c (h'.bare c H'))
      (sub : d ⊆ d') (ag : Theme.Agree d r r') (p p') :
    let +zeta a := h.bare c H
    let +zeta b := h'.bare c H'
    (a.silver u).Wire (b.silver u) (x.inclBridge s r r' U)
      (a.platform p).full (b.platform p').full f.cone True
  replay {J : Type} {V : UFrame J} (π : V.Reindex U)
      {d' : Deck V} (h' : (x.pre π).Stay t f d' (fun j => r (π j))) (H')
      (run : Tale μ c (h'.bare c H')) (p) (p') :
    let +zeta a := h.bare c H
    let +zeta b := h'.bare c H'
    (a.silver u).Wire (b.silver (u ∘ π)) (x.replayBridge s r π)
      (a.platform p).full (b.platform p').full f.cone False

/-- One left endpoint for paid motions. -/
structure Gold (pay : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r)
    (u : I → Print) : Prop where
  cash (p) :
    let +zeta a := pay.paid k h
    (a.gold Q (M.sparkle k r) u).Open (a.platform p).full Q.footing.cone Q.footing.stencil
  epic (j : (pay.paid k h).Trail) (p) :
    let +zeta a := pay.paid k h
    (a.gold Q (M.sparkle k r) u).Wire
      (j.gold Q (M.twinkle k j.n j.turns) (u ∘ Sigma.fst)) j.passer
      (a.platform p).full j.platform.full Q.footing.cone False
  incl {r' : k.x.Forms t} (d' : Deck U)
      (h' : Maze.Floor.Tower {k with deck := d'} μ f r')
      (sub : k.deck ⊆ d') (ag : Theme.Agree k.deck r r') (p p') :
    let +zeta a := pay.paid k h
    let +zeta b := pay.paid {k with deck := d'} h'
    (a.gold Q (M.sparkle k r) u).Wire (b.gold Q (M.sparkle {k with deck := d'} r') u)
      (k.x.inclBridge s r r' U)
      (a.platform p).full (b.platform p').full Q.footing.cone True
  replay {J : Type} {V : UFrame J} (π : V.Reindex U) (d' : Deck V)
      (h' : Maze.Floor.Tower ⟨d',k.cabin,k.H ∘ π⟩ μ f (fun j => r (π j))) (p) (p') :
    let +zeta k' : Maze.Floor z V := ⟨d',k.cabin,k.H ∘ π⟩
    let +zeta a := pay.paid k h
    let +zeta b := pay.paid k' h'
    (a.gold Q (M.sparkle k r) u).Wire
      (b.gold Q (M.sparkle k' (fun j => r (π j))) (u ∘ π)) (k.x.replayBridge s r π)
      (a.platform p).full (b.platform p').full Q.footing.cone False
  narrow (H) (h' : Maze.Floor.Tower {k with H := H} μ f r)
      (le : ∀ i, Cloud.normalize (H i) ≤ Cloud.normalize (k.H i)) (p p') :
    let +zeta a := pay.paid k h
    let +zeta b := pay.paid _ h'
    (a.gold Q (M.sparkle k r) u).Wire (b.gold Q (M.sparkle k r) u)
      (k.x.selfBridge s r U)
      (a.platform p).full (b.platform p').full Q.footing.cone False

/-- The duties of the bank in all usable arenas (except recoring). -/
structure Bank : Prop where
  silver {I : Type} {U : UFrame I} {x : Rise l y I} {r : x.Forms t}
      {f : Face} {d : Deck U} (h : x.Stay t f d r)
      (H) (run : Tale μ c (h.bare c H)) {u} (agree : u =ᶠ[U.f] note r f) :
    Silver μ c h H u
  gold {I : Type} {U : UFrame I} {f : Face} {R : Roster}
      {K : Wall.Shape R} {Q : Counter K f}
      {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      {M : Maze t c.mood z L Q}
      (pay : M.Finance c.amber.valid)
      (k : Maze.Floor z U) {r} (h : k.Tower μ f r)
      {u} (agree : u =ᶠ[U.f] note r f) :
    Gold μ c pay k h u

end Florin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place

class FlorinLaw : Prop where
  bank [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {m : Actual B p} {t : Timbral m}
      {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}
      {μ : Mist l y t} {c : t.DayRights s l y Flt}
      (sep : ∀ a, Display.Separable a t.pod) (σ : Snowman c μ) :
    Florin.Bank μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

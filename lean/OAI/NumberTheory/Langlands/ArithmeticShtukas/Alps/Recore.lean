module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Bank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tack

/-! Recore wire API. Binders parallel to `Haul`. -/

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
variable {m : Actual B p₀} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p₀}
variable [JacketKit]
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)

namespace Florin

structure Recore : Prop where
  silver {f : Face} {I : Type} {U : UFrame I} {x : Rise l y I} {r : x.Forms t}
      {d d' : Deck U} {k : Cabin} (ρ : k.Reindex x.cabin)
      (b : x.Tack s c.amber.valid ρ r)
      (h : x.Stay t f d r)
      (h' : (x.recore k).Stay t f d' (x.paint c.amber.valid ρ r))
      (H H') (run : Tale μ c (h.bare c H)) (run' : Tale μ c (h'.bare c H'))
      {u} (agree : u =ᶠ[U.f] note r f) (p p') :
    let +zeta a := h.bare c H
    let +zeta a' := h'.bare c H'
    (a.silver u).Wire (a'.silver u) (b.bridge U)
      (a.platform p).full (a'.platform p').full f.cone False
  gold {f : Face} {Z : Finset ℕ} {σ : Type}
      {z : Island l y} {L : Legend l y Z σ}
      {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
      {I : Type} {U : UFrame I} (k : Maze.Floor z U) {r : k.x.Forms t}
      {k' : Cabin} (ρ : k'.Reindex k.cabin)
      (b : k.x.Tack s c.amber.valid ρ r)
      (d : Deck U)
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower ⟨d,k',k.H⟩ μ f (k.x.paint c.amber.valid ρ r))
      {u} (agree : u =ᶠ[U.f] note r f) (p p') :
    let +zeta k₂ : Maze.Floor z U := ⟨d,k',k.H⟩
    let +zeta r' := k.x.paint c.amber.valid ρ r
    let +zeta a := pay.paid k h
    let +zeta a' := pay.paid k₂ h'
    (a.gold Q (M.sparkle k r) u).Wire
      (a'.gold Q (M.ferry k₂ r' c.amber.valid (fun _ => k.cabin) (fun _ => ρ)) u)
      (b.bridge U) (a.platform p).full (a'.platform p').full Q.footing.cone False

end Florin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place

class FlorinPorchLaw : Prop where
  recore [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {m : Actual B p} {t : Timbral m}
      {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}
      {μ : Mist l y t} {c : t.DayRights s l y Flt}
      (sep : ∀ a, Display.Separable a t.pod) (σ : Snowman c μ) :
    Florin.Recore μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

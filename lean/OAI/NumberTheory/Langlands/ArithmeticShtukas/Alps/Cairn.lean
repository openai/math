module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice

/-!
# Direct motions via bend

A slot policy sees exactly one specializing field even when
changing the cabin. Here are commitments to direct motions then.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Dust Cart Yard
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable [JacketKit]

variable {Flt : Fleet B.rates p}
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)

open Wall
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

structure CairnPaid {M : Maze t c.mood z L Q}
    (pay : M.Finance c.amber.valid) : Prop where
  bend {I : Type} {U : UFrame I} (k : Maze.Floor z U)
      {r : k.x.Forms t} {k' : Cabin} (ρ : k'.Reindex k.cabin)
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower {k with cabin := k'} μ f (k.x.paint c.amber.valid ρ r))
      (j : k.x.Charted s r) {u : _} {w : _} :
    Policy.Recore ρ u w →
    ∃ a, Direct (pay.station k h u) (pay.station _ h' w)
      (((pay.paid k h).rd.clear c.amber.valid ρ (pay.paid _ h').rd j U f k.H).seeds _) a

structure Cairn : Prop where
  bend {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face}
      {r : x.Forms t} {d : Deck U} {H : I → ℝ}
      {k : Cabin} (ρ : k.Reindex x.cabin)
      (h : x.Stay t f d r)
      (h' : (x.recore k).Stay t f d (x.paint c.amber.valid ρ r)) {u : _} {w : _} :
    Tale μ c (h.bare c H) → Tale μ c (h'.bare c H) →
    Policy.Recore ρ u w →
    ((h.bare c H).rd.bendPtr c.amber.valid ρ (h'.bare c H).rd U f H u w).Ray
  paid {f : Face} {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      {R : Roster} {K : Wall.Shape R} {Q : Counter K f} {M : Maze t c.mood z L Q}
      (pay : M.Finance c.amber.valid) :
    CairnPaid μ c pay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

end
end

/-! Closure interface. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open LatticeModifications Place Supply Dust

class CairnKit : Prop where
  cairn [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {m : Actual B p} {t : Timbral m}
      {g : Foundry B S} {s : g.Shop}
      {Flt : Fleet B.rates p} {μ : Mist l y t} {c : t.DayRights s l y Flt} :
    Snowman c μ → (∀ a, Display.Separable a t.pod) → Cairn μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

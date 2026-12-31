module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Solenoid
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.Windward
import OAI.NumberTheory.Langlands.Mesh
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-! Clearance kernel criterion, conditional on projection credentials. (PM1) -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


theorem Manor.promises
    {a : Arena x t s U f D ι} (h : a.Manor) {G : I → ℝ} (w : a.Wider G)
    (d : a.Passes G) {P : a.Blossom} (u : a.Solenoid G P) :
    a.Sprinkles G P := by
  have := openWater
  have := harborCore
  refine elevate h.key ?_ w d u
  intro z p
  refine z.misses h.key p (z.prevails h p) ?_
  filter_upwards [p.fresh] with i hi
  exact ⟨KSkiff.hitch _ _ _ _ _ _ hi (h.key.aboard.full i).toGood⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

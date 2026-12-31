module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Vial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Solenoid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dew
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Emboss
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CeramicClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CindersClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Ignition
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Manor.Promises
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Nowcast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Manor.Filing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.HiltClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners

/-!
PM composition, for Closing and Radish.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac

variable
  [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
  [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {m : Actual B p} {t : Timbral m}
  [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
  {Flt : Fleet B.rates p} {c : t.DayRights s l y Flt} {μ : Mist l y t}
  {x : Rise l y I} {D ι : Type} [AddCommGroup D] [Module ℚ D]
  {a : Arena x t s U f D ι}
  (sep : ∀ z, Display.Separable z t.pod)
  (σ : Snowman c μ)
include sep σ

attribute [local instance] agenSummons ceramicSummons cindersSummons hilt

theorem pmWet (run : Story μ c a)
    {G : I → ℝ}
    (wide : ∀ i, Cloud.normalize (a.H i) ≤ Cloud.normalize (G i)) (pass : a.Passes G) :
    a.Sprinkles G a.pollen ∧
    Booster a.old.st (a.rd.guard a.v G) a.pollen ∧
    Pollinates (a.edict a.beta) a.pollen ∧
    (Booster a.old.st a.paper.guard a.pollen → ∀ flat, (a.edict a.beta).Partners flat) := by
  have manor := AgenSummons.manor run
  have mat : Gyro.Material t := ⟨sep, c.mood.rent.supply⟩
  have w : a.Wider G := fun i => le_trans (manor.paper i) (wide i)
  obtain ⟨proj, boost⟩ := a.gyroscopy mat manor.key.aboard manor.key.floor w pass
  exact ⟨manor.promises w pass proj, boost, Arena.nowcast manor
    (CeramicSummons.vitrified σ run) (CindersSummons.greve sep σ run)⟩

theorem pmDischarge (run : Tale μ c a) :
    (a.edict a.beta).Turns False ∧
    ∃ d, NearZero (a.edict a.beta) d ∧ a.crew.Controls (a.edict a.beta) d False := by
  have manor := AgenSummons.manor run.story
  obtain ⟨sprinkle, boost, poll, partners⟩ :=
    pmWet sep σ run.story (fun _ => le_rfl) (Hilt.passes σ run)
  exact ⟨(partners boost False).turns, manor.filing sprinkle poll (partners boost False)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

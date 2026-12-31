module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hilt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Still
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chink

/-!
# Guard projection through Year shelter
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
variable [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι}
variable (sno : Snowman c μ)
include sno

lemma Story.still (run : Story μ c a) {Y d} (test : a.old.st.Subzero Y d) (e spin) :
    a.rd.Still (fun i => deg (Y i)) (a.pmLook e spin) a.j U
      (fun i => ⟨_,a.old.st.unit_pos d i⟩) := by
  obtain ⟨t,rfl,rfl⟩ := run.ground.has e spin
  obtain ⟨l,r⟩ := ((sno.ice run).frost t).hi test
  exact t.still _ _ l r

lemma Tale.passes (run : Tale μ c a) : a.Passes a.H := by
  cases run with
  | thin h =>
    intro w Y d test e spin
    exact ((Tale.thin h).story.still sno test e spin).chink (k := .bare) w
  | paid M p k h =>
    intro w Y d test e spin
    exact ((Story.paid M p k h).still sno test e spin).chink (k := k.paid) w
  | wide M p k h =>
    intro w Y d test e spin
    exact ((Story.paid M p k h).still sno test e spin).chink (k := .bare) w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

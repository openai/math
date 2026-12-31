module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Charge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse

/-!
# Era pulse accreditation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Gyro Yard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable (a : Arena x t s U f D ι)

abbrev dial (i : I) : Desk m :=
  ⟨t, a.v, x.dBand i, x.cabin⟩

abbrev canopy (i : I) (k : Grade) : (a.dial i).Cut (a.j.level i) ((a.sleeve.coat i).B.v k) :=
  Gyro.ceiling (a.office.lamp i).eye (a.sleeve.coat i) k

/-- Annual print of a pulse, in ambient car coordinates. -/
abbrev PulseLift (Y : I → Tokens) :=
  ∀ i, Car (a.sleeve.coat i).B (a.engine.bench i).A (deg (Y i)) (tUnit _) (tUnit _)

abbrev bareLift {Y} (b : a.PulseLift Y) (i) :=
  (b i).arr ≫ₐ (a.engine.bench i).F.map (tLUnit _).hom

def Printed {Y} (b : a.PulseLift Y) (v : Pulse a.engine Y) :=
  ∀ᶠ i in U.f, (a.sleeve.ink i).ok (b i).arr ∧
    (a.sleeve.coat i).Rep (Pulse.car v i ()) (b i)

open scoped _root_.Topology

def Cred {Y} (mark : I → Marker) (b : a.PulseLift Y) (e : Bool) (spin : x.Orbit) :=
  ∃ loss : I → ℝ, Tendsto
    (fun i => a.j.factor i * loss i / a.old.st.unit mark i) U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, (a.dial i).Charge (a.j.level i) (x.turns e spin i)
      (a.canopy i (deg (Y i))) (a.bareLift b i) (loss i)

def Charged (mark : I → Marker) (Y) (v : Pulse a.engine Y) :=
  ∃ b, a.Printed b v ∧ ∀ e spin, a.Cred mark b e spin

def pollen (mark : I → Marker) (Y) (v : Pulse a.engine Y) :=
  a.Charged mark Y v ∧
    Patient a.old.st a.office.lamp mark (Pulse.coin v a.office.toViewer)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

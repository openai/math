module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Vial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Solenoid
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dew

/-!
# Sharing an issuer

Deterministic version of `gyroscopy`. Compare `Ignition`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Gyro Yard
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable (a : Arena x t s U f D ι)

/-- Issue once per annual desk, width, target cut and support region.
Thus applications with different yaw data can share a choice. -/
structure CommonIssuer (m : Actual B p) where
  shoot (d : Desk m) (w : Height) (X : d.N)
    (cut : d.Cut w X) (r : d.D.B.S.Region) : Coin d.D.B X

namespace CommonIssuer

variable {a}

def column (c : CommonIssuer m) {G} (b : a.Trigger G) : b.Column :=
  fun i => c.shoot (a.dial i) _ _ (b.cut i) (b.r i)

def boost (c : CommonIssuer m) (a : Arena x t s U f D ι)
    (G : I → ℝ) (r : Region a.engine) :
    PIT.Issuer a.engine :=
  fun i Y _ =>
    c.shoot (a.dial i) (Cloud.normalize (G i)) _ (a.pmCap i _ (deg Y)) (r i) ≫ₐ
      (a.Barrel i).F.map ((a.sleeve.coat i).π.app _ ≫ₐ (a.sleeve.coat i).ρ _)

/-- At each arena matching this prescription, we can exercise
`Solenoid` and `Booster` using this issuer. -/
structure Works (c : CommonIssuer m) (a : Arena x t s U f D ι) (G : I → ℝ) : Prop where
  solenoid (w : a.Wider G) (b : a.Trigger G) (lit : b.Lit w) :
    b.Clear (c.column b) ∧ a.pollen b.m b.Y (b.payload (c.column b))
  booster (r : Region a.engine) (bank : BankZone U r) (z Y m) (bud : Bud a.old.st z Y m) :
    let v := (c.boost a G r).pulse Y
    a.pollen m Y v ∧ (a.rd.guard a.v G).OK U (Pulse.shot v) ∧ (Pulse.shot v).Uses U r

end CommonIssuer

def HasCommonIssuer (x : Rise l y I) (t : Timbral m) (s : g.Shop) (U : UFrame I) :=
  ∃ c : CommonIssuer m, ∀ {f D ι} (a : Arena x t s U f D ι) {G},
    Material t → Aboard a.old.st a.office.lamp → unitFloor a.old.st a.office.lamp →
    a.Wider G → a.Passes G →
    c.Works a G

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

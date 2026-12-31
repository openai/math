module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Deficit
public import OAI.NumberTheory.Langlands.Stretched
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeOp

/-! Stretching at an EP pose. -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open LatticeModifications Place Cloud Display Yard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} (t : Timbral m) (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin)

def pmEPStretch (z : a.Ends c.J) (Z : (t.actor a c).op.N) :
    (t.epProbe v a c z).readout.PMStretch Z where
  T := Z
  e := AI.refl (tRight Z)
  rank := ((t.epProbe v a c z).readout.rank Z).trans
    (by rw [t.epProbe_scale, one_mul])
  whisk := (((v.valid a).holds c.V).ep_whisk z (Ac.Obj.unop Z)).op
    (((v.valid a).holds c.V).ep_scalar z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


def pmStretch (e : Bool) (spin : x.Orbit) (i) (Z : (a.Barrel i).N) :
    (a.pmProbe e spin i).readout.PMStretch Z :=
  t.pmEPStretch a.v (x.dBand i) x.cabin (x.turns e spin i) Z

omit [AddCommGroup D] in
lemma pmLeft {G : I → ℝ} (w : a.Wider G) (e : Bool) (spin : x.Orbit) :
    a.PMLeft w e spin :=
  fun i Z _ f => (a.pmProbe e spin i).pmBreak_left (w i) Z (a.pmStretch e spin i Z) f

variable {a} {G : I → ℝ} {P : a.Blossom}

/-- Reduction of annual clearance to negligible short-skiff misses. -/
lemma elevate (k : Keystone a.old a.office)
    (miss : ∀ z : a.Regatta, z.Alert → z.Misses)
    (w : a.Wider G) (d : a.Passes G) (s : a.Solenoid G P) :
    a.Sprinkles G P :=
  launch w s fun z h =>
    z.lit w k h (miss z h) (z.widens w (a.pmLeft w) k d h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

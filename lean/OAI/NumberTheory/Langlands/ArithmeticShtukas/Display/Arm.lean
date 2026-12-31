module

public import OAI.NumberTheory.Langlands.RXReading

/-!
# Rig arm

For an endpoint or slot reading on a rig, uniform notation
for the specialization on normalized wire systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
open scoped Ac

variable [Serre.Available.{0}] [Brew]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}

inductive Arm (S : Slots B D V) (a : Band D) (U : UFrame I)
| ep (z : a.Ends I)
| slot {K} (s : Shot S a U K)

namespace Arm
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {d : ℝ}

local notation "Low" => U.brew fun _ => B


/-- Center of an arm. -/
def z : Arm S a U → a.Ends I
  | .ep z => z
  | .slot s => s.z

/-- Slot thickness. Zero on endpoints. -/
def t : Arm S a U → I → ℝ
  | .ep _ => fun _ => 0
  | .slot s => s.t

variable [Blend] [Wires.ExtensionKit.{0,0}]

def target (b : Arm S a U) (hd : 0 < d) : WireSys (Low).N :=
  match b with
  | .ep _ => ((Low).R.port hd).sys
  | .slot s => (Rig.slotPort s hd).sys

variable [B.Central] {P : Pod B D} {R : Rig S a U}

def spec (b : Arm S a U) (h : R.Holds P) (hd : 0 < d) :
    (R.actor.R.port hd).sys.Spec (b.target hd) :=
  match b with
  | .ep z => R.epSpec h hd z
  | .slot s => R.slotSpec h hd s

theorem spec_ep (h : R.Holds P) (hd : 0 < d) (z : a.Ends I) :
    (Arm.ep z).spec h hd = R.epSpec h hd z := rfl

theorem spec_slot (h : R.Holds P) (hd : 0 < d) {K} (s : Shot S a U K) :
    (Arm.slot s).spec h hd = R.slotSpec h hd s := rfl

end Arm
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

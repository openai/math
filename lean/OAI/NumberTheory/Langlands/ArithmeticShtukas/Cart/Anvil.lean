module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Smith

/-!
# Bare stencil
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Probe
open scoped Ac

structure Design where
  f : Face
  s : ℕ → ℕ

@[ext]
structure Print where
  tray : Tray
  value : ℝ

namespace Design
variable (d : Design)

abbrev line := Line ℚ (d.f.degrees d.s)

def shape (a : d.f) : Blueprint :=
  ⟨d.f.degrees d.s a, d.f.rays a, none⟩

section
variable (t : Print)

abbrev mark := t.tray.mark d.f

def roles : Set ℕ := {n | n % 4 = 1}

abbrev plan := LoomPlan.hireFrom t.tray.last.lane roles

abbrev mold (a : d.f) : Mold :=
  .fit (plan t) (Encodable.encode a) d.f (d.shape a)

variable {B : Bench} {R : Graded B.N Grade} (x : Smith R)

abbrev capsule (a : d.f) :=
  (d.mold t a).capsule (d.shape a) x

end

variable {I : Type} {M : Machine I}

@[instance_reducible]
def forge (M : Machine I) (a : d.f) : Forge M where
  n := d.f.degrees d.s a
  x := d.f.rays a
  allow _ _ _ _ _ := True

variable (t : I → Print) (x : ∀ i, Smith (M.R i))

def wheel : Forge.Wheel (d.forge M) :=
  fun a i => d.capsule (t i) (x i) a

def stamp : Stamp M :=
  ⟨fun i => d.mark (t i), fun i => (x i).aux (t i).value⁻¹⟩

def anvil : Abacus M Idle d.line :=
  ⟨d.stamp t x, (d.wheel t x).ruler fun a => (d.f.rays a).path⟩

end Design

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

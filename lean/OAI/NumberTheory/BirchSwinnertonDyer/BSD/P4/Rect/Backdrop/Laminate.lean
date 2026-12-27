module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Meter

/-!
# Gauges at the base pole

For economic plate operations we allow two additional gauges at
the base twist itself (scalar; primary at the upper cutoff).
See Gear for the cases with axis-by-axis product gauges.

Here we fix the actual dressings for these purposes. The scalar
one gives `groundZ`, and we will use both for price calculations.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory

variable {C : Context} (D : Backdrop C) (Y : Primary) (n : ℕ)

/-- Cell at the unmodified backdrop. -/
@[expose, instance_reducible]
def floorCell (p : Packet) (w : Wrd ℝ) : TCell :=
  ⟨w,p.cuts n,D.rect⟩

theorem pocket_zero (p w) :
    (D.pocket n p w 0).cell = D.floorCell n p w := by
  rw [pocket_cell,Packet.pole_zero,add_zero]; rfl

/-- The underlying scalar gauge. -/
noncomputable def baseGauge (D : Backdrop C) (n : ℕ) (p : Packet) :
    Gauge ((D.floorCell n p 1).raw C (D.foot p.face)) := by
  exact Laminate.load.base D n p

/-- The underlying high-cutoff primary gauge. -/
noncomputable def hotGauge (D : Backdrop C) (Y : Primary) (p : Packet) :
    Gauge ((D.floorCell Y.height p (p.ins Y p.slab.hi)).raw C (D.foot p.face)) := by
  exact Laminate.load.hot D Y p

/-- Scalar packet dressing. -/
@[expose, instance_reducible]
def baseFloor (p : Packet) : Dress C :=
  ⟨_,_,D.baseGauge n p⟩

/-- High-cutoff primary packet dressing. -/
@[expose, instance_reducible]
def hot (p : Packet) : Dress C :=
  ⟨_,_,D.hotGauge Y p⟩


@[simp] theorem baseFloor_support (p) : (D.baseFloor n p).support = D.foot p.face := rfl

@[simp] theorem hot_support (p) : (D.hot Y p).support = D.foot p.face := rfl

theorem base_valid {p : Packet} (hp : Here C p.face) :
    (D.baseFloor n p).Valid := by
  exact Laminate.base_valid D n hp

theorem hot_valid {p : Packet} (hp : Here C p.face) :
    (D.hot Y p).Valid := by
  exact Laminate.hot_valid D Y hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

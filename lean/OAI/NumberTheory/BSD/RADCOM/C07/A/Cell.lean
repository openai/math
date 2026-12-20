module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cells for cone geometry

Band × age cells extending `Box` by a nonnegative lower age.
Binary splits horizontally or vertically. Half-open for integration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set MeasureTheory

namespace Band

/-- Closed log-frequency interval. -/
def cc (I : Band) : Set ℝ := Icc I.lo I.hi

variable {I J : Band}

theorem mem_cc {t : ℝ} : t ∈ I.cc ↔ I.lo ≤ t ∧ t ≤ I.hi := Iff.rfl
theorem compact_cc : IsCompact I.cc := isCompact_Icc
theorem cc_mono (h : I ≤ J) : I.cc ⊆ J.cc := Icc_subset_Icc h.1 h.2
theorem oc_subset_cc : I.oc ⊆ I.cc := Ioc_subset_Icc_self
theorem lo_mem_cc : I.lo ∈ I.cc := ⟨le_rfl, I.lo_lt_hi.le⟩
theorem hi_mem_cc : I.hi ∈ I.cc := ⟨I.lo_lt_hi.le, le_rfl⟩

/-- Split a band into two. -/
structure Bin (I L R : Band) : Prop where
  lo : L.lo = I.lo
  hi : R.hi = I.hi
  mid : L.hi = R.lo

variable {L R : Band}

theorem Bin.left (s : I.Bin L R) : L ≤ I :=
  ⟨s.lo.ge, s.mid.le.trans (R.lo_lt_hi.le.trans s.hi.le)⟩
theorem Bin.right (s : I.Bin L R) : R ≤ I :=
  ⟨s.lo.ge.trans (L.lo_lt_hi.le.trans s.mid.le), s.hi.le⟩
theorem Bin.disj (s : I.Bin L R) : L.Disj R := Or.inl s.mid.le

end Band

namespace Box

/-- Binary split along the band, same age range. -/
structure Bin (B L R : Box) : Prop where
  band : B.band.Bin L.band R.band
  h_left : L.h = B.h
  h_right : R.h = B.h

variable {B L R : Box}

theorem Bin.left (s : B.Bin L R) : L ≤ B := ⟨s.band.left, s.h_left.le⟩
theorem Bin.right (s : B.Bin L R) : R ≤ B := ⟨s.band.right, s.h_right.le⟩

theorem Bin.mass (s : B.Bin L R) : B.mass = L.mass + R.mass := by
  unfold Box.mass Band.ell
  rw [s.h_left, s.h_right, s.band.lo, s.band.hi, s.band.mid]
  ring

end Box

namespace Cones

/-- A band × age cell (allows empty age). -/
@[ext (flat := false)]
structure Cell extends box : Box where
  u : ℝ
  u_nonneg : 0 ≤ u
  u_le : u ≤ h

namespace Cell

variable (c : Cell)

def closed : Set (ℝ × ℝ) := c.cc ×ˢ Icc c.u c.h
def half : Set (ℝ × ℝ) := c.oc ×ˢ Ioc c.u c.h
def area : ℝ := c.ell * (c.h - c.u)
def integral (f : ℝ × ℝ → ℝ) : ℝ := ∫ x in c.half, f x

def floor : Box := ⟨c.band, c.u, c.u_nonneg⟩

def withBand (I : Band) : Cell := { c with band := I }

instance : PartialOrder Cell where
  le c d := c.box ≤ d.box ∧ d.u ≤ c.u
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, g.2.trans h.2⟩
  le_antisymm _ _ h g := Cell.ext (h.1.antisymm g.1) (g.2.antisymm h.2)

variable {c} {d : Cell}

theorem le_def : c ≤ d ↔ c.box ≤ d.box ∧ d.u ≤ c.u := Iff.rfl

theorem floor_le : c.floor ≤ c.box := ⟨le_rfl, c.u_le⟩

@[simp] theorem band_floor : c.floor.band = c.band := rfl
@[simp] theorem h_floor : c.floor.h = c.u := rfl

theorem area_eq : c.area = c.mass - c.floor.mass := by
  simp [area, Box.mass]
  ring

theorem area_nonneg (c : Cell) : 0 ≤ c.area :=
  mul_nonneg c.ell_pos.le (sub_nonneg.mpr c.u_le)

theorem compact_closed : IsCompact c.closed := Band.compact_cc.prod isCompact_Icc
theorem measurableSet_half : MeasurableSet c.half := measurableSet_Ioc.prod measurableSet_Ioc

theorem half_subset : c.half ⊆ c.closed :=
  prod_mono Band.oc_subset_cc Ioc_subset_Icc_self
theorem closed_mono (h : c ≤ d) : c.closed ⊆ d.closed :=
  prod_mono (Band.cc_mono h.1.1) (Icc_subset_Icc h.2 h.1.2)
theorem half_mono (h : c ≤ d) : c.half ⊆ d.half :=
  prod_mono (Band.oc_subset_oc.mpr h.1.1) (Ioc_subset_Ioc h.2 h.1.2)

@[gcongr] theorem box_mono (h : c ≤ d) : c.box ≤ d.box := h.1
@[gcongr] theorem u_anti (h : c ≤ d) : d.u ≤ c.u := h.2

variable {I J : Band}

@[simp] theorem box_withBand : (c.withBand I).box = c.box.withBand I := rfl
@[simp] theorem u_withBand : (c.withBand I).u = c.u := rfl
@[simp] theorem withBand_band : c.withBand c.band = c := rfl
@[simp] theorem withBand_withBand : (c.withBand I).withBand J = c.withBand J := rfl

theorem withBand_le (h : I ≤ c.band) : c.withBand I ≤ c := ⟨⟨h, le_rfl⟩, le_rfl⟩

theorem area_volume : volume.real c.half = c.area := by
  rw [Measure.real, Measure.volume_eq_prod, half, Band.oc, Measure.prod_prod,
    Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr c.lo_lt_hi.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr c.u_le)]
  rfl

/-- Split along band coordinate. -/
structure HSplit (c a b : Cell) : Prop where
  box : c.box.Bin a.box b.box
  u_left : a.u = c.u
  u_right : b.u = c.u

/-- Split along age coordinate. -/
structure VSplit (c a b : Cell) : Prop where
  bottom : a.floor = c.floor
  middle : b.floor = a.box
  top : b.box = c.box

def Split (c a b : Cell) : Prop := c.HSplit a b ∨ c.VSplit a b

variable {a b : Cell}

theorem hsplit_withBand (s : c.band.Bin I J) :
    c.HSplit (c.withBand I) (c.withBand J) := ⟨⟨s,rfl,rfl⟩, rfl, rfl⟩

namespace HSplit

theorem floor (s : c.HSplit a b) : c.floor.Bin a.floor b.floor :=
  ⟨s.box.band, s.u_left, s.u_right⟩

theorem left (s : c.HSplit a b) : a ≤ c := ⟨s.box.left, s.u_left.ge⟩
theorem right (s : c.HSplit a b) : b ≤ c := ⟨s.box.right, s.u_right.ge⟩

theorem split (s : c.HSplit a b) : c.Split a b := Or.inl s

theorem area (s : c.HSplit a b) : c.area = a.area + b.area := by
  rw [area_eq, s.box.mass, s.floor.mass, area_eq, area_eq]
  ring

end HSplit

namespace VSplit

theorem u_left (s : c.VSplit a b) : a.u = c.u := congrArg Box.h s.bottom
theorem u_right (s : c.VSplit a b) : b.u = a.h := congrArg Box.h s.middle
theorem band_left (s : c.VSplit a b) : a.band = c.band := (congrArg Box.band s.bottom : _)

theorem left (s : c.VSplit a b) : a ≤ c :=
  ⟨s.middle.ge.trans (floor_le.trans s.top.le), s.u_left.ge⟩

theorem right (s : c.VSplit a b) : b ≤ c :=
  ⟨s.top.le, s.u_left.ge.trans (a.u_le.trans s.u_right.ge)⟩

theorem split (s : c.VSplit a b) : c.Split a b := Or.inr s

theorem area (s : c.VSplit a b) : c.area = a.area + b.area := by
  rw [area_eq, area_eq, area_eq, s.bottom, s.top, s.middle]
  ring

end VSplit

namespace Split

theorem left (s : c.Split a b) : a ≤ c := s.elim HSplit.left VSplit.left
theorem right (s : c.Split a b) : b ≤ c := s.elim HSplit.right VSplit.right
theorem area (s : c.Split a b) : c.area = a.area + b.area :=
  s.elim HSplit.area VSplit.area

end Split

end Cell
end Cones

namespace Box
open Cones

/-- Box as cell (age from zero). -/
def cell (B : Box) : Cell := ⟨B, 0, le_rfl, B.h_nonneg⟩

@[simp] theorem box_cell (B : Box) : B.cell.box = B := rfl
@[simp] theorem u_cell (B : Box) : B.cell.u = 0 := rfl

theorem le_cell {c : Cell} {B : Box} : c ≤ B.cell ↔ c.box ≤ B :=
  ⟨fun h => h.1, fun h => ⟨h, c.u_nonneg⟩⟩

end Box
end OAI.NumberTheory.BSD.RADCOM

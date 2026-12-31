module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Infinitesimal laps

The actuator footprints can have scalloped boundaries where exact membership
would be brittle, or even ill-defined on representatives. On the other hand,
infinitesimal changes on the stencil's own scale do not matter.
This file is vocabulary and elementary rules for such infinitesimal tolerances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped KArith

open ZoomCalc

variable [Zoom]

/-- An inequality held up to an infinitesimal number of units `d`. -/
def Lap (d x y : K) : Prop :=
  ∀ r : ℝ, 0 < r → x ≤ y + K.real r * |d|

/-- Equality up to infinitesimals in the indicated unit. -/
def LapEq (d x y : K) : Prop :=
  ∀ r : ℝ, 0 < r → |x - y| ≤ K.real r * |d|

/-- Score at least a real threshold, up to an infinitesimal. -/
def AtLeast (x : K) (t : ℝ) : Prop :=
  ∀ r : ℝ, r < t → K.real r ≤ x

/-! ## The relation Lap -/

variable {d e x y z u v : K} {s t : ℝ}

namespace Lap

private theorem pos (h : 0 < t) : 0 < K.real t :=
  map_zero K.real ▸ K.real_strictMono h

theorem of_le (h : x ≤ y) : Lap d x y :=
  fun _ hr => h.trans (le_add_of_nonneg_right
    (mul_nonneg ((pos hr).le) (abs_nonneg _)))

theorem rfl : Lap d x x := of_le le_rfl

theorem mono (h : Lap d x y) (hde : |d| ≤ |e|) : Lap e x y :=
  fun r hr => (h r hr).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hde ((pos hr).le)))

theorem zero_iff : Lap 0 x y ↔ x ≤ y :=
  ⟨fun h => by simpa only [abs_zero, mul_zero, add_zero] using h 1 one_pos, of_le⟩

theorem add (h : Lap d x y) (g : Lap d u v) : Lap d (x+u) (y+v) := by
  intro r hr
  have b := add_le_add (h _ (half_pos hr)) (g _ (half_pos hr))
  rw [map_div₀, map_ofNat] at b
  karith [b]

theorem trans (h : Lap d x y) (g : Lap d y z) : Lap d x z := by
  intro r hr
  karith [h.add g r hr]

theorem neg (h : Lap d x y) : Lap d (-y) (-x) := by
  intro r hr
  karith [h r hr]

theorem sub (h : Lap d x y) (g : Lap d u v) : Lap d (x-v) (y-u) :=
  by simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Lap d x y) (hz : 0 ≤ z) :
    Lap (d*z) (x*z) (y*z) := by
  intro r hr
  rw [abs_mul, abs_of_nonneg hz]
  karith [h r hr * hz]

theorem sub_le_iff : Lap d (x-y) z ↔ Lap d x (z+y) := by
  constructor <;> intro h r hr <;> karith [h r hr]

theorem le_sub_iff : Lap d x (y-z) ↔ Lap d (x+z) y := by
  constructor <;> intro h r hr <;> karith [h r hr]

theorem of_not (h : ¬ Lap d x y) : y < x :=
  lt_of_not_ge fun g => h (of_le g)

theorem total (d x y : K) : Lap d x y ∨ Lap d y x :=
  (le_total ..).imp of_le of_le

theorem real_iff : Lap 1 (K.real s) (K.real t) ↔ s ≤ t := by
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun r hr => K.real_strictMono.le_iff_le.mp ?_
    rw [map_add]
    simpa only [abs_one, mul_one] using h r hr
  · exact fun h => of_le (K.real_strictMono.monotone h)

theorem unit_iff (hd : 0 ≤ d) :
    Lap d x y ↔ ∀ r : ℝ, 0 < r → x ≤ y + K.real r * d := by
  simp only [Lap, abs_of_nonneg hd]

theorem ratio_iff (hd : 0 < d) : Lap d x y ↔ Lap 1 (x/d) (y/d) := by
  rw [unit_iff hd.le, unit_iff zero_le_one]
  simp only [mul_one, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']

theorem change (h : Lap d x y) (bound : |d| ≤ K.real t * |e|) (ht : 0 < t) : Lap e x y := by
  intro r hr
  have hs := h _ (div_pos hr ht)
  have f : K.real (r/t) * K.real t = K.real r :=
    (map_mul ..).symm.trans (congrArg K.real (div_mul_cancel₀ _ ht.ne'))
  karith [hs, pos (div_pos hr ht) * bound, f * |e|]

theorem mul_real (h : Lap d x y) (ht : 0 < t) : Lap d (x * K.real t) (y * K.real t) :=
  (h.mul (pos ht).le).change (by rw [abs_mul, abs_of_pos (pos ht), mul_comm]) ht

theorem min_left (h : Lap d x y) : Lap d (min z x) (min z y) := by
  rcases le_total z y with f|f
  · rw [min_eq_left f]
    exact of_le (min_le_left ..)
  · rw [min_eq_right f]
    exact trans (of_le (min_le_right ..)) h

theorem max_left (h : Lap d x y) : Lap d (max z x) (max z y) := by
  rcases le_total z x with f|f
  · rw [max_eq_right f]
    exact h.trans (of_le (le_max_right ..))
  · rw [max_eq_left f]
    exact of_le (le_max_left ..)

end Lap

/-! ## LapEq -/

namespace LapEq

theorem pair : LapEq d x y ↔ Lap d x y ∧ Lap d y x := by
  constructor
  · intro h
    constructor <;> intro r hr <;> karith [abs_le.mp (h r hr)]
  · rintro ⟨h,g⟩ r hr
    rw [abs_le]
    constructor <;> karith [h r hr, g r hr]

theorem rfl : LapEq d x x := pair.mpr ⟨Lap.rfl, Lap.rfl⟩

theorem le (h : LapEq d x y) : Lap d x y := (pair.mp h).1

theorem symm (h : LapEq d x y) : LapEq d y x := pair.mpr (pair.mp h).symm

theorem trans (h : LapEq d x y) (g : LapEq d y z) : LapEq d x z :=
  pair.mpr ⟨h.le.trans g.le, g.symm.le.trans h.symm.le⟩

theorem add (h : LapEq d x y) (g : LapEq d u v) : LapEq d (x+u) (y+v) :=
  pair.mpr ⟨h.le.add g.le, h.symm.le.add g.symm.le⟩

theorem sub (h : LapEq d x y) (g : LapEq d u v) : LapEq d (x-u) (y-v) :=
  pair.mpr ⟨h.le.sub g.symm.le, h.symm.le.sub g.le⟩

theorem neg (h : LapEq d x y) : LapEq d (-x) (-y) :=
  pair.mpr ⟨h.symm.le.neg, h.le.neg⟩

theorem mul (h : LapEq d x y) (z : K) : LapEq (d*z) (x*z) (y*z) := by
  intro r hr
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h r hr) (abs_nonneg z)

theorem mono (h : LapEq d x y) (de : |d| ≤ |e|) : LapEq e x y :=
  pair.mpr ⟨h.le.mono de, h.symm.le.mono de⟩

theorem change (h : LapEq d x y) (bound : |d| ≤ K.real t * |e|) (ht : 0 < t) :
    LapEq e x y :=
  pair.mpr ⟨h.le.change bound ht, h.symm.le.change bound ht⟩

theorem abs_val (h : LapEq d x y) : LapEq d |x| |y| :=
  fun r hr => (abs_abs_sub_abs_le_abs_sub ..).trans (h r hr)

end LapEq

/-! ## Thresholds -/

namespace AtLeast

theorem lap_iff : AtLeast x s ↔ Lap 1 (K.real s) x := by
  rw [Lap.unit_iff zero_le_one]
  simp only [mul_one]
  constructor
  · intro h r hr
    have p := h _ (sub_lt_self s hr)
    rw [map_sub] at p
    karith [p]
  · intro h t ht
    have p := h _ (sub_pos.mpr ht)
    rw [map_sub] at p
    karith [p]

theorem real_iff : AtLeast (K.real t) s ↔ s ≤ t :=
  lap_iff.trans Lap.real_iff

theorem mono (h : AtLeast x s) (g : x ≤ y) : AtLeast y s :=
  fun _ ht => (h _ ht).trans g

theorem of_le (h : K.real s ≤ x) : AtLeast x s := (real_iff.mpr le_rfl).mono h

theorem trans (h : AtLeast x s) (g : Lap 1 x y) : AtLeast y s :=
  lap_iff.mpr ((lap_iff.mp h).trans g)

theorem weaken (h : AtLeast x s) (g : t ≤ s) : AtLeast x t :=
  fun _ hr => h _ (hr.trans_le g)

theorem strict (h : AtLeast x s) (g : t < s) : K.real t < x :=
  let ⟨_, l, u⟩ := exists_between g
  (K.real_strictMono l).trans_le (h _ u)

theorem not_of_lt (h : x ≤ K.real t) (g : t < s) : ¬ AtLeast x s :=
  fun f => (f.strict g).not_ge h

theorem max_iff : AtLeast (max x y) s ↔ AtLeast x s ∨ AtLeast y s := by
  refine ⟨?_, fun h => h.elim (fun g => g.mono (le_max_left ..)) (fun g => g.mono (le_max_right ..))⟩
  rcases le_total x y with g|g
  · rw [max_eq_right g]; exact Or.inr
  · rw [max_eq_left g]; exact Or.inl

theorem min_iff : AtLeast (min x y) s ↔ AtLeast x s ∧ AtLeast y s :=
  ⟨fun h => ⟨h.mono (min_le_left ..), h.mono (min_le_right ..)⟩,
    fun h r hr => le_min (h.1 r hr) (h.2 r hr)⟩

end AtLeast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

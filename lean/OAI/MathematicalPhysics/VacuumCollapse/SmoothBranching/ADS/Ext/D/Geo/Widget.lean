module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spindle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Slot vocabulary: ordinary short-chord packets

Request for the annulus part of the compact stage, cf. ADS `dann`. In
each year the geometry and allocation of its ordinary packets in the
first three layers can be specified already from annual arena/calendar
data, using also a crop boolean (for the shallower endpoints when pairing
different years). Those three layers are L (including the lip if present),
O and H. The `Widget` recipe requests these slots on the real side; as usual
we also take field readings. We include region scores here but not
programs or material for other layers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

/-- Footprint scores for the three layers' geometry. -/
structure Flags (R : Type) where
  /-- Score through layer j (the short-chord part). -/
  through : ℤ → (Fin 4 → R) → R
  /-- Auxiliary score, envelope instead of scallop. -/
  envelope : ℤ → (Fin 4 → R) → R

section
variable [Zoom]

structure Flags.Renders (f : Flags K) (r : Hy (Flags ℝ)) : Prop where
  through (j) : Models (f.through j) (r.through j)
  envelope (j) : Models (f.envelope j) (r.envelope j)

@[no_expose] def Flags.shadow (r : Hy (Flags ℝ)) : Flags K where
  through j := shadowExt (r.through j)
  envelope j := shadowExt (r.envelope j)

theorem Flags.shadow_congr {r t : Hy (Flags ℝ)} (h : Ev (r = t)) :
    Flags.shadow r = Flags.shadow t := by
  simp only [Flags.shadow]
  congr 1 <;> apply funext <;> intro j <;> apply shadowExt_congr <;>
    exact h.mono (by intro i e; rw [e])

theorem Flags.shadow_eq {r : Hy (Flags ℝ)} {f : Flags K} (h : f.Renders r) :
    Flags.shadow r = f := by
  cases f
  unfold Flags.shadow
  congr 1 <;> apply funext <;> intro j <;> apply funext <;> intro x
  · exact readExt_eq (h.through j (Set.mem_univ x) (Reads.rep x))
  · exact readExt_eq (h.envelope j (Set.mem_univ x) (Reads.rep x))

end

variable [Request] [Design]

/-- Total number of slots per flavor. -/
abbrev swatch : ℕ := 2 * c 48

def isLip (a : Year.Cell) : Bool :=
  decide (a.rank = 0 ∧ c 49 ≤ a.color.val)

/-- Within-flavor index. -/
def hue (a : Year.Cell) : ℕ :=
  if isLip a then a.color.val - c 49 else a.color.val

/-- Allocation for full year; crop uses only rank 2. -/
@[no_expose] def cells (lane : Stage.Lane) : Finset Year.Cell :=
  open Classical in
  Finset.univ.filter fun a =>
    a.rank.val < 3 ∧ hue a < swatch ∧ (isLip a → lane = .main)

theorem mem_cells {lane : Stage.Lane} {a : Year.Cell} :
    a ∈ cells lane ↔
    a.rank.val < 3 ∧ hue a < swatch ∧ (isLip a → lane = .main) := by
  rw [cells]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem cells_rank {lane : Stage.Lane} {a : Year.Cell}
    (ha : a ∈ cells lane) : a.rank.val < 3 :=
  (mem_cells.mp ha).1

theorem isLip_iff {a : Year.Cell} :
    isLip a ↔ a.rank = 0 ∧ c 49 ≤ a.color.val := decide_eq_true_iff

theorem lip_rank {a : Year.Cell} (h : isLip a) : a.rank = 0 :=
  (isLip_iff.mp h).1

theorem lip_main {lane : Stage.Lane} {a : Year.Cell}
    (ha : a ∈ cells lane) (h : isLip a) : lane = .main :=
  (mem_cells.mp ha).2.2 h

theorem cell_eq {a b : Year.Cell} (hr : a.rank = b.rank)
    (hl : isLip a = isLip b) (hh : hue a = hue b) : a = b := by
  apply Year.Cell.ext hr
  apply Fin.ext
  unfold hue at hh
  by_cases h : isLip a
  · have h' : isLip b := hl ▸ h
    rw [ite_eq_left h, ite_eq_left h'] at hh
    have := (isLip_iff.mp h).2
    have := (isLip_iff.mp h').2
    omega
  · rw [← hl, ite_eq_right h, ite_eq_right h] at hh
    exact hh

theorem swatch_pos : 0 < swatch :=
  Nat.mul_pos (by decide) (c_pos (by decide))

private theorem double_step {p q : ℚ}
    (hp : Slot.Coarse p) (hq : Slot.Coarse q) (h : p < q) : 2 * c p < c q := by
  have hp2 : 1 < c p := lt_of_le_of_lt (Nat.succ_le_of_lt Request.pos) <|
    (Slot.lt_step _).trans_le (c_start hp)
  calc 2 * c p
    _ ≤ c p * c p := Nat.mul_le_mul_right _ hp2
    _ ≤ c p ^ (c p + 2^4096) := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right (c_pos hp) (le_trans hp2 (Nat.le_add_right ..))
    _ < c q := (Slot.pow_step _).trans_le (c_step hp hq h)

theorem swatch_lt : swatch < c 49 :=
  double_step (by decide) (by decide) (by decide)

theorem offset_lt : c 49 + swatch < c 50 := by
  have h' : 2 * c 49 < c 50 := double_step (by decide) (by decide) (by decide)
  have h := swatch_lt
  omega

theorem regular_slot (lane : Stage.Lane) (r : Year.Rank) (hr : r.val < 3)
    (i : ℕ) (hi : i < swatch) :
    ∃ a ∈ cells lane, a.rank = r ∧ ¬isLip a ∧ hue a = i := by
  have ho := offset_lt
  let a : Year.Cell := ⟨r, ⟨i, by omega⟩⟩
  have hl : ¬isLip a := fun h =>
    (hi.trans swatch_lt).not_ge (isLip_iff.mp h).2
  have hh : hue a = i := by rw [hue, ite_eq_right hl]
  exact ⟨a, mem_cells.mpr ⟨hr, hh.trans_lt hi, (fun h => (hl h).elim)⟩, rfl, hl, hh⟩

theorem lip_slot (i : ℕ) (hi : i < swatch) :
    ∃ a ∈ cells .main, isLip a ∧ hue a = i := by
  let a : Year.Cell := ⟨0, ⟨c 49 + i, (Nat.add_lt_add_left hi _).trans offset_lt⟩⟩
  have hl : isLip a := isLip_iff.mpr ⟨rfl, Nat.le_add_right _ i⟩
  have hh : hue a = i := by rw [hue, ite_eq_left hl]; exact Nat.add_sub_cancel_left _ _
  have hr : a.rank.val < 3 := Nat.zero_lt_succ _
  exact ⟨a, mem_cells.mpr ⟨hr, hh.trans_lt hi, fun _ => rfl⟩, hl, hh⟩

/--
Actual annulus recipes. `stave` requested on `cells`; boolean argument
for crop (then only H, i.e. rank 2).
-/
class Widget [Forecast] where
  stave : Hall ℝ → Almanac ℝ → Bool → Year.Cell → Stave ℝ
  flags : Hall ℝ → Almanac ℝ → Flags ℝ

variable [Forecast]

/-- A speed band for optic exclusions (same for every annulus pen). -/
def band (y : Almanac ℝ) : ℝ := y.dial.pi ^ 3

variable [Zoom]

def bandK (s : Slip) : K := s.dial.pi ^ 3

namespace Widget
variable [Widget]

@[no_expose] def staveK (h : Hy (Hall ℝ)) (y : Hy (Almanac ℝ)) (crop : Bool)
    (a : Year.Cell) : Stave K :=
  staveShadow (stave h y crop a)

@[no_expose] def flagsK (h : Hy (Hall ℝ)) (y : Hy (Almanac ℝ)) : Flags K :=
  Flags.shadow (flags h y)

variable {h h' : Hy (Hall ℝ)} {y y' : Hy (Almanac ℝ)}

theorem staveK_congr (hh : Ev (h = h')) (hy : Ev (y = y')) :
    staveK h y = staveK h' y' := by
  funext crop a
  apply staveShadow_congr
  filter_upwards [hh, hy] with _ s t
  rw [s, t]

theorem flagsK_congr (hh : Ev (h = h')) (hy : Ev (y = y')) :
    flagsK h y = flagsK h' y' := by
  apply Flags.shadow_congr
  filter_upwards [hh, hy] with _ s t
  rw [s, t]

theorem staveK_eq {crop : Bool} {a : Year.Cell} {s : Stave K}
    (r : s.Renders (stave h y crop a)) : staveK h y crop a = s :=
  staveShadow_eq r

theorem flagsK_eq {f : Flags K} (r : f.Renders (flags h y)) :
    flagsK h y = f := Flags.shadow_eq r

end Widget

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack

/-!
# Costs and prefix geometry at a finite stage

A `Site` specifies axis and dyadic stage at a valid baseline.
The cut to be read at each place has depth `depth`, whereas
we use marker answers at the uniformly large depth `h`.
Thus `perch` uses the latter depth.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open Y Gait
open scoped Classical

structure Site (D : Cadre K) (S : Finset (Place ℚ)) where
  x : ℕ
  k : ℕ
  valid : (D.baseline S).Valid
  width : D.b x = 1

namespace Site

variable {D : Cadre K} {S : Finset (Place ℚ)} (c : Site D S)
local notation "d₀" => (D.baseline S)

abbrev page := (d₀).page c.x c.k
def h : ℝ := days c.k + 1
def depth (v : Place ℚ) : ℝ := days c.k + if v = firstPlace S then 1 else 0
def cut (v : Place ℚ) : Pole K := badge K v (c.depth v)
def extra (v : Place ℚ) : Pole K := badge K (berth v) (c.h - 1)
def perch (v : Place ℚ) := Finsupp.single c.x (c.extra v)

/-- Auxiliary pole away from the stamp. -/
def aux := (d₀).outlay ((d₀).run c.k)

/-- Roomy version of the page, restoring the header allowance. -/
def room := Finsupp.single c.x c.aux

/-- The rectangle for the difference at a cut. -/
def kernel (v : Place ℚ) :=
  c.room + c.perch v - Finsupp.single c.x (c.cut v)

abbrev header := (d₀).header c.x
def head := Finsupp.single c.x c.header

include c in
lemma first : firstPlace S ∈ S := by
  have w : (window S).Nonempty := c.valid.openWindow
  rw [firstPlace, dite_eq_left w]
  exact Finset.mem_of_mem_erase w.choose_spec

lemma header_eq : c.header = badge K (firstPlace S) 1 := by
  simp [header, Desk.header, Desk.width, c.width, badge]

lemma day_pos : 0 < days c.k := by simp only [days, dy]; positivity

lemma h_one : 1 ≤ c.h := le_add_of_nonneg_left c.day_pos.le

lemma depth_pos (v) : 0 < c.depth v :=
  add_pos_of_pos_of_nonneg c.day_pos (by split <;> simp)

lemma cut_nn (v) : 0 ≤ c.cut v :=
  badge_nonneg K v (c.depth_pos v).le

lemma perch_nn (v) : 0 ≤ c.perch v :=
  Finsupp.single_nonneg.mpr (badge_nonneg K _ (sub_nonneg.mpr c.h_one))

lemma header_nn : 0 ≤ c.header := c.valid.header_nonneg _

lemma head_nn : 0 ≤ c.head := Finsupp.single_nonneg.mpr c.header_nn

lemma aux_nn : 0 ≤ c.aux := (d₀).outlay_nonneg ((d₀).nice_run c.k).1

lemma room_nn : 0 ≤ c.room := Finsupp.single_nonneg.mpr c.aux_nn

lemma page_eq : c.page = c.room - c.head := by
  unfold page Desk.page Desk.pad Desk.zero
  change 0 - c.head + c.room = _
  abel

lemma page_le : c.page ≤ c.room := c.page_eq.le.trans (sub_le_self _ c.head_nn)

lemma head_le : c.header ≤ c.cut (firstPlace S) := by
  rw [c.header_eq, cut, depth, ite_eq_left rfl, badge, badge, add_smul]
  exact le_add_of_nonneg_left (badge_nonneg K _ c.day_pos.le)

lemma extra_cut (v) : c.extra v ⊓ c.cut v = 0 :=
  badge_inf K (berth_ne v).symm (sub_nonneg.mpr c.h_one) (c.depth_pos v).le

lemma header_extra : c.header ⊓ c.extra (firstPlace S) = 0 := by
  rw [c.header_eq]
  exact badge_inf K (berth_ne _) zero_le_one (sub_nonneg.mpr c.h_one)

lemma header_aux : c.header ⊓ c.aux = 0 := by
  rw [c.header_eq, aux, Desk.outlay, map_smul]
  have ne : firstPlace S ≠ sparePlace (d₀).S := fun e => (d₀).spare (e ▸ c.first)
  exact badge_inf K ne zero_le_one (Pole.width_nonneg ((d₀).nice_run c.k).1)

lemma page_inf :
    c.room ⊓ (c.room + c.perch (firstPlace S) - c.head) = c.page := by
  have z : c.head ⊓ c.perch (firstPlace S) = 0 := by
    ext i : 1
    by_cases b : c.x = i
    · simpa [← b, head, perch] using c.header_extra
    · simp [head, perch, b]
  rw [c.page_eq, ← add_left_inj c.head, inf_add, sub_add_cancel, sub_add_cancel,
    ← add_inf, z, add_zero]

lemma head_tack : c.head = ((1 : ℝ) • tack K c.x (firstPlace S)).1 := by
  rw [← poi_badge, Pad.poi_fst, head, c.header_eq]

lemma perch_tack (v) : c.perch v = ((c.h - 1) • tack K c.x (berth v)).1 := by
  rw [← poi_badge]
  rfl

def grid := S.image c.cut

lemma mem_grid {p} : p ∈ c.grid ↔ ∃ v ∈ S, c.cut v = p := Finset.mem_image

lemma cut_inf {v w} (h : v ≠ w) : c.cut v ⊓ c.cut w = 0 :=
  badge_inf K h (c.depth_pos v).le (c.depth_pos w).le

lemma cut_inj : Function.Injective c.cut := by
  intro v w e
  by_contra n
  have eq := c.cut_inf n
  rw [e, inf_idem] at eq
  apply (c.depth_pos w).ne
  simpa [cut, width_badge] using congrArg Pole.width eq.symm

lemma apart : Grid.Apart c.grid where
  nonneg _ h := by obtain ⟨_, _, rfl⟩ := c.mem_grid.mp h; exact c.cut_nn _
  pairwise _ hu _ hv h := by
    obtain ⟨_, _, rfl⟩ := c.mem_grid.mp hu
    obtain ⟨_, _, rfl⟩ := c.mem_grid.mp hv
    exact c.cut_inf (ne_of_apply_ne _ h)

lemma room_width : boxWidth D.b c.room c.x = 1 + S.card * days c.k := by
  rw [boxWidth, c.width, room, Finsupp.single_eq_same, aux, Desk.outlay_width, Desk.run_width]

lemma page_width : boxWidth D.b c.page c.x = S.card * days c.k :=
  ((d₀).pad_width ..).trans ((d₀).run_width ..)

lemma fee : Pole.width (Grid.whole c.grid) = boxWidth D.b c.room c.x := by
  rw [Grid.whole, grid, Finset.sum_image c.cut_inj.injOn, map_sum, c.room_width]
  simp [cut, width_badge, depth, Finset.sum_add_distrib, c.first, add_comm]

lemma rebate :
    Pole.width (Grid.whole {c.aux}) = boxWidth D.b c.page c.x := by
  rw [Grid.whole, Finset.sum_singleton, c.page_width, aux, Desk.outlay_width, Desk.run_width]

variable {d : ℕ →₀ Pole K}

lemma roomy (h : 0 ≤ d) : BoxHigh D.b d :=
  fun i => add_nonneg (D.pos i).le (Pole.width_nonneg (h i))

lemma room_high : BoxHigh D.b c.room := roomy c.room_nn

lemma page_high : BoxHigh D.b c.page := c.valid.pad_box _ ((d₀).nice_run c.k).1

private lemma vol (hi : BoxHigh D.b d) (h : ∀ i ≠ c.x, d i = 0) :
    boxVol D.b d = boxWidth D.b d c.x := by
  rw [boxVol, finprod_eq_single _ c.x, max_eq_left (hi _), c.width, div_one]
  intro i ne
  rw [max_eq_left (hi _), boxWidth, h _ ne, map_zero, add_zero, div_self (D.pos i).ne']

lemma room_vol : boxVol D.b c.room = 1 + S.card * days c.k := by
  rw [c.vol c.room_high, c.room_width]
  intro i ne; simp [room, ne.symm]

lemma page_vol : boxVol D.b c.page = S.card * days c.k := by
  rw [c.vol c.page_high, c.page_width]
  intro i ne; simp [c.page_eq, room, head, ne.symm]

end Site

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

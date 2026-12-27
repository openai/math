module
public import OAI.NumberTheory.BirchSwinnertonDyer.NonemptyInterval.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-- A frequency frame: as `q` ranges over `band`, the jump law shifts
exponents by `q` on short intervals; we mesh the marker by pieces of width
at most `e` so the shifted exponents stay in an interpolatable interval. -/
structure Ruler where
  m : ℕ
  s : ℝ
  e : ℝ
  m_pos : 0 < m
  e_pos : 0 < e
  e_le : e ≤ s/2

namespace Ruler
variable (r : Ruler)
local notation "Intv" => NonemptyInterval ℝ

lemma s_pos : 0 < r.s := by linarith [r.e_pos, r.e_le]

def top := (r.m + 1 : ℝ) * r.s

lemma s_le : 2 * r.s ≤ r.top := by
  unfold top
  gcongr
  · exact r.s_pos.le
  · have : (1 : ℝ) ≤ r.m := by exact_mod_cast r.m_pos
    linarith

def band : Intv :=
  ⟨(r.s, r.top - r.e), by dsimp; linarith [r.s_pos,r.s_le,r.e_le]⟩

lemma le_band {I : Intv} :
    I ≤ r.band ↔ r.s ≤ I.fst ∧ I.snd ≤ (r.m+1 : ℝ)*r.s - r.e := .rfl

/-- Intervals separated by at least the tolerance. -/
def Away (I J : Intv) : Prop := I.snd + r.e ≤ J.fst ∨ J.snd + r.e ≤ I.fst

lemma away_mono {I I' J J' : Intv} (h : r.Away I J) (hi : I' ≤ I) (hj : J' ≤ J) :
    r.Away I' J' := by
  rcases h with h | h
  · exact .inl (((add_le_add_left hi.2 _).trans h).trans hj.1)
  · exact .inr (((add_le_add_left hj.2 _).trans h).trans hi.1)

/-- Final rewrite expense (apart from arch binomial cost), at a place
where our interpolation point has log norm `x`. -/
def charge (I : Intv) (x : ℝ) : ℝ :=
  max ((I.fst - r.e) * x) ((I.snd + r.e) * x)

lemma lower_slope {I : Intv} (h : I ≤ r.band) : r.s/2 ≤ I.fst - r.e := by
  have hl : r.s ≤ I.fst := h.1
  linarith [r.e_le]

lemma slope_le (I : Intv) : I.fst - r.e ≤ I.snd + r.e := by
  linarith [I.fst_le_snd,r.e_pos]

lemma charge_mono {I : Intv} (h : I ≤ r.band) : Monotone (r.charge I) := by
  intro x y hxy
  have h₁ : 0 ≤ I.fst - r.e := by linarith [r.lower_slope h,r.s_pos]
  have h₂ := h₁.trans (r.slope_le I)
  unfold charge; gcongr

@[simp] lemma charge_zero (I : Intv) : r.charge I 0 = 0 := by simp [charge]

lemma charge_upper {I : Intv} (h : I ≤ r.band) {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ y) :
    r.charge I x ≤ (r.m+1 : ℝ) * r.s * y := by
  have hu : I.snd + r.e ≤ (r.m+1 : ℝ) * r.s := le_sub_iff_add_le.mp h.2
  exact (r.charge_mono h hxy).trans (max_le
    (mul_le_mul_of_nonneg_right ((r.slope_le I).trans hu) hy)
    (mul_le_mul_of_nonneg_right hu hy))

lemma charge_save {I : Intv} (h : I ≤ r.band) {x : ℝ} (hx : x ≤ 0) :
    r.charge I x ≤ (r.s/2) * x :=
  max_le (mul_le_mul_of_nonpos_right (r.lower_slope h) hx)
    (mul_le_mul_of_nonpos_right ((r.lower_slope h).trans (r.slope_le I)) hx)

lemma exists_marker : ∃ a : Marker, 2 * r.top ≤ (a.width : ℝ) ∧ (a.width : ℝ) ≤ 4 * r.top := by
  have h : 0 < r.top := by linarith [r.s_pos,r.s_le]
  obtain ⟨w, hw, hw'⟩ := exists_rat_btwn (by linarith : 2 * r.top < 4 * r.top)
  have hw0 : (0 : ℝ) < w := by linarith
  exact ⟨⟨w, by exact_mod_cast hw0, 0⟩, hw.le, hw'.le⟩

def marker := r.exists_marker.choose
def ori (b : Bool) : Marker.Ori := ⟨r.marker, b⟩

def w : ℝ := r.marker.width
lemma w_pos : 0 < r.w := (r.ori false).aperture_pos
lemma le_w : 2 * r.top ≤ r.w := r.exists_marker.choose_spec.1
lemma w_le : r.w ≤ 4 * r.top := r.exists_marker.choose_spec.2

def half : Intv := ⟨(0,r.w/2), by dsimp; linarith [r.w_pos]⟩
lemma half_le (b : Bool) : r.half ≤ (r.ori b).span :=
  ⟨le_rfl, show r.w/2 ≤ r.w by linarith [r.w_pos]⟩
lemma half_flip (b : Bool) : r.half.snd = ((r.ori b).flipI r.half).fst := by
  change r.w/2 = r.w - r.w/2; ring

def count := r.half.mesh r.e
lemma count_pos : 0 < r.count := r.half.mesh_pos _

section cell
variable (i : Fin r.count)

/-- A marker cell in either orientation. -/
def E : Intv := r.half.cell i

lemma E_le_half : r.E i ≤ r.half := r.half.cell_le i

lemma E_len : (r.E i).length ≤ r.e := r.half.length_cell_mesh r.e_pos i

lemma E_snd_le : (r.E i).snd ≤ (r.E i).fst + r.e := by
  have h := r.E_len i
  unfold NonemptyInterval.length at h
  linarith

lemma E_le (b : Bool) : r.E i ≤ (r.ori b).span :=
  (r.E_le_half i).trans (r.half_le b)

/-- Interval in which we interpolate from m samples of depth s. -/
def zone : Intv :=
  ⟨((r.E i).fst + r.s, (r.E i).fst + r.top),
   add_le_add_right (by linarith [r.s_pos,r.s_le]) _⟩

lemma zone_length : (r.zone i).length = r.m * r.s := by
  simp [zone, top, NonemptyInterval.length, add_mul]

lemma zone_le (b : Bool) : r.zone i ≤ (r.ori b).span := by
  have hl : 0 ≤ (r.E i).fst := (r.E_le_half i).1
  have hu : (r.E i).fst ≤ r.w/2 := (r.E i).fst_le_snd.trans (r.E_le_half i).2
  exact ⟨add_nonneg hl r.s_pos.le, show _ + _ ≤ r.w by linarith [r.le_w]⟩

lemma E_add_le_zone {I : Intv} (h : I ≤ r.band) : r.E i + I ≤ r.zone i := by
  have hl : r.s ≤ I.fst := h.1
  have hu : I.snd ≤ r.top - r.e := h.2
  exact ⟨add_le_add_right hl _, show (r.E i).snd + I.snd ≤ (r.E i).fst + r.top by
    linarith [r.E_snd_le i]⟩

lemma E_add_le (b : Bool) {I : Intv} (h : I ≤ r.band) :
    r.E i + I ≤ (r.ori b).span :=
  (r.E_add_le_zone i h).trans (r.zone_le i b)

lemma E_add_mono {I J : Intv} (h : I ≤ J) : r.E i + I ≤ r.E i + J :=
  ⟨add_le_add_right h.1 _, add_le_add_right h.2 _⟩

lemma E_add_disj {I J : Intv} (h : r.Away I J) :
    (r.E i + I).snd ≤ (r.E i + J).fst ∨ (r.E i + J).snd ≤ (r.E i + I).fst := by
  rw [NonemptyInterval.fst_add, NonemptyInterval.snd_add,
    NonemptyInterval.fst_add, NonemptyInterval.snd_add]
  rcases h with h|h
  · left; linarith [r.E_snd_le i]
  · right; linarith [r.E_snd_le i]

lemma E_add_length {I : Intv} (h : I.length ≤ r.s/2) :
    (r.E i + I).length ≤ r.s := by
  rw [NonemptyInterval.length_add]
  linarith [r.E_len i, r.e_le]

lemma charge_bound (I : Intv) (x : ℝ) {a b : ℝ} (ha : a ∈ r.E i + I) (hb : b ∈ r.E i) :
    (a-b)*x ≤ r.charge I x := by
  change (r.E i).fst + I.fst ≤ a ∧ a ≤ (r.E i).snd + I.snd at ha
  have hb' : (r.E i).fst ≤ b ∧ b ≤ (r.E i).snd := hb
  rcases le_total x 0 with h|h
  · exact (mul_le_mul_of_nonpos_right (by linarith [r.E_snd_le i] :
      I.fst-r.e ≤ a-b) h).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_right (by linarith [r.E_snd_le i] :
      a-b ≤ I.snd+r.e) h).trans (le_max_right _ _)

end cell
end Ruler

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

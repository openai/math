module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Optic.Bar

/-! Gains from marks and overlap of opposed facets. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

namespace Optic

open Filter Topology _root_.MeasureTheory Bose NNReal

variable {ι : Type}

def band (a : ℝ) : Set (Mom ι) := {x | a/2 < rad x}

def gain (a : ℝ) (B : Bundle ι) (c : ℝ≥0) (h : ℝ) :=
  (B.plot.region a).indicator fun x => max 0 (h - c * rad x - top B x)

variable [Fintype ι]

def changeMark (a : ℝ) (B : Bundle ι) (c : ℝ≥0) (h : ℝ) (n : ℕ) (x : Mom ι) :=
  z n * (cash a (raise B c h) n x - cash a (stock B) n x)

def overlap (a : ℝ) (B : Bundle ι) (d : Dir ι) (b : ℝ) (n : ℕ) (x : Mom ι) :=
  z n * (cash a (red B d b) n x + cash a (blue B d b) n x -
    cash a (stock B) n x - cash a (both B d b) n x)

private theorem diff (u v : ℝ) : max u v - u = max 0 (v-u) := by
  rcases le_total u v with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]

variable (a : ℝ) (B : Bundle ι) (c : ℝ≥0) (h : ℝ) (d : Dir ι) (b : ℝ)

theorem mark_eq (n x) : changeMark a B c h n x =
    max 0 (h - c * rad x - bar a (stock B) n x) := by
  calc
    _ = bar a (raise B c h) n x - bar a (stock B) n x := by unfold bar changeMark; ring
    _ = _ := by rw [raise,bar_cons,level,diff]

private theorem overlap_max (u v w : ℝ) :
    max u v + max u w - u - max (max u v) w = max 0 (min v w - u) := by
  rw [max_assoc]
  rcases le_total v w with h|h
  · rw [min_eq_left h,max_eq_right h,← diff]; ring
  · rw [min_eq_right h,max_eq_left h,← diff]; ring

theorem overlap_eq (n x) : overlap a B d b n x =
    max 0 (-(T n * |d.val x - b|) - bar a (stock B) n x) := by
  have neg : (-d).val x = -d.val x := by
    rcases d with ⟨ax,_|_⟩
    · exact (neg_neg _).symm
    · rfl
  have m (v : ℝ) : min (T n * v) (T n * -v) = -(T n * |v|) := by
    rw [mul_neg]
    rcases le_total v 0 with hv|hv
    · have h := mul_nonpos_of_nonneg_of_nonpos (T_pos n).le hv
      rw [abs_of_nonpos hv,mul_neg,neg_neg,min_eq_left (by linarith)]
    · have h := mul_nonneg (T_pos n).le hv
      rw [abs_of_nonneg hv,min_eq_right (by linarith)]
  calc
    _ = bar a (red B d b) n x + bar a (blue B d b) n x -
        bar a (stock B) n x - bar a (both B d b) n x := by unfold overlap bar; ring
    _ = _ := by
      rw [both, red, blue, bar_cons, bar_cons, bar_cons,bar_cons,
        overlap_max,level,level,neg,show -d.val x + b = -(d.val x - b) by ring,
        ← sub_eq_add_neg,m]

theorem mark_event {x} (reg : regular B.plot a x) :
    ∀ᶠ n in atTop, changeMark a B c h n x = gain a B c h x := by
  by_cases hx : x ∈ B.plot.region a
  · filter_upwards [bar_in B hx] with n hn
    rw [mark_eq,gain,Set.indicator_of_mem hx,hn]
  · filter_upwards [bar_out B reg hx (h - c * rad x)] with n hn
    rw [mark_eq,gain,Set.indicator_of_notMem hx,max_eq_left (sub_nonpos.mpr hn)]

theorem overlap_event {x} (ne : d.val x ≠ b) :
    ∀ᶠ n in atTop, overlap a B d b n x = 0 := by
  have t := T_lim.atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr ne))
  filter_upwards [t.eventually (eventually_ge_atTop (-B.base))] with n hn
  have le := (neg_le.mp hn).trans (under a B n x).1
  rw [overlap_eq,max_eq_left (sub_nonpos.mpr le)]

variable {a}

theorem overlap_bound (ha : 0 < a) (n x) :
    ‖overlap a B d b n x‖ ≤
      (band a).indicator (fun _ => max 0 (-B.base)) x := by
  rw [overlap_eq,Real.norm_eq_abs,abs_of_nonneg (le_max_left 0 _)]
  obtain ⟨l,r⟩ := under a B n x
  have t := mul_nonneg (T_pos n).le (abs_nonneg (d.val x - b))
  by_cases hx : x ∈ band a
  · rw [Set.indicator_of_mem hx]
    exact max_le_max le_rfl (by linarith)
  · rw [Set.indicator_of_notMem hx]
    have h : 0 ≤ a - rad x := by
      have : rad x ≤ a/2 := not_lt.mp hx
      linarith
    have := (mul_nonneg (z_pos n).le h).trans r
    exact max_le le_rfl (by linarith)

theorem mark_bound (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ x, ‖changeMark a B c h n x‖ ≤
      (band a).indicator (fun _ => max 0 (h-B.base)) x := by
  filter_upwards [z_lim.eventually (eventually_ge_atTop (c:ℝ)),
    (z_lim.atTop_mul_const (half_pos ha)).eventually (eventually_ge_atTop h)]
    with n hn gn x
  rw [mark_eq,Real.norm_eq_abs,abs_of_nonneg (le_max_left 0 _)]
  obtain ⟨l,r⟩ := under a B n x
  by_cases hx : x ∈ band a
  · rw [Set.indicator_of_mem hx]
    have t := mul_nonneg c.coe_nonneg ((half_pos ha).trans (show a/2 < rad x from hx)).le
    exact max_le_max le_rfl (by linarith)
  · rw [Set.indicator_of_notMem hx]
    have h1 := mul_nonneg (sub_nonneg.mpr hn)
      (sub_nonneg.mpr (show rad x ≤ a/2 from not_lt.mp hx))
    have h2 := mul_nonneg c.coe_nonneg (half_pos ha).le
    exact max_le le_rfl (by linarith)

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak

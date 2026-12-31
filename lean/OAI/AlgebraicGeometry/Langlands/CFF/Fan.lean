module

public import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! # Indexing directions on the line -/

@[expose] public section

noncomputable section
open Topology Set Filter
open OAI.NumberTheory.Langlands.BLine

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {K : Type} [NontriviallyNormedField K] {ι : Type}

variable (K ι) in
/-- Directions at the Gauss point labeled by an index set, with a
distinguished label (`pole`) for the direction at infinity. -/
structure Fan where
  pole : ι
  c : ι → K
  bound (w) : ‖c w‖ ≤ 1
  sep {w v} : w ≠ pole → v ≠ pole → w ≠ v → dist (c w) (c v) = 1
  cover (x : K) : ‖x‖ ≤ 1 → ∃ w ≠ pole, dist x (c w) < 1

namespace Fan

open NumberTheory.Langlands

open Classical

variable (D : Fan K ι) {w v : ι} {x : BLine K}

/-- The pole direction has depth measured via 1/t. -/
def r (w : ι) (x : BLine K) : ℝ :=
  if w = D.pole then (max 1 (x 0))⁻¹ else min 1 (x (D.c w))

theorem continuous_r (w) : Continuous (D.r w) := by
  unfold r
  by_cases h : w = D.pole
  · simp only [ite_eq_left h]
    exact (continuous_const.max (continuous_eval _)).inv₀
      (fun _ => (zero_lt_one.trans_le (le_max_left ..)).ne')
  · simp only [ite_eq_right h]
    exact continuous_const.min (continuous_eval _)

theorem r_pole (x) : D.r D.pole x = (max 1 (x 0))⁻¹ := ite_eq_left rfl
theorem r_ne (h : w ≠ D.pole) (x) : D.r w x = min 1 (x (D.c w)) := ite_eq_right h

theorem r_nonneg (w x) : 0 ≤ D.r w x := by
  unfold r
  split
  · positivity
  · exact le_min zero_le_one (x.nonneg _)

theorem r_le_one (w x) : D.r w x ≤ 1 := by
  unfold r
  split
  · exact inv_le_one_of_one_le₀ (le_max_left ..)
  · exact min_le_left ..

theorem r_pole_pos (x) : 0 < D.r D.pole x := by rw [D.r_pole]; positivity

theorem r_pole_lt : D.r D.pole x < 1 ↔ 1 < x 0 := by
  rw [D.r_pole, inv_lt_one₀ (by positivity)]
  simp

theorem r_ne_lt (h : w ≠ D.pole) : D.r w x < 1 ↔ x (D.c w) < 1 := by
  rw [D.r_ne h]
  simp

private theorem val_outside (w) (hx : 1 < x 0) : x (D.c w) = x 0 :=
  eval_of_dist_lt (by rw [dist_zero_left]; exact (D.bound _).trans_lt hx)

/-- A global formula, useful for matching harmonic functions to divisors. -/
theorem ratio (hw : w ≠ D.pole) (x : BLine K) :
    D.r w x / D.r D.pole x = x (D.c w) := by
  rw [D.r_ne hw, D.r_pole, div_inv_eq_mul]
  rcases lt_or_ge 1 (x 0) with h | h
  · rw [D.val_outside w h, min_eq_left h.le, max_eq_right h.le, one_mul]
  · have hw' : x (D.c w) ≤ 1 :=
      (x.le_max _ 0).trans (max_le h (by rw [dist_zero_left]; exact D.bound _))
    rw [min_eq_right hw', max_eq_left h, mul_one]

theorem eq_of_lt (hw : D.r w x < 1) (hv : D.r v x < 1) : w = v := by
  by_contra h
  have aux (hp : D.r D.pole x < 1) {v} (hv : D.r v x < 1)
      (hne : v ≠ D.pole) : False := by
    rw [D.r_pole_lt] at hp
    rw [D.r_ne_lt hne, D.val_outside v hp] at hv
    exact hp.not_gt hv
  by_cases hw' : w = D.pole
  · subst w; exact aux hw hv (Ne.symm h)
  by_cases hv' : v = D.pole
  · subst v; exact aux hv hw h
  rw [D.r_ne_lt hw'] at hw
  rw [D.r_ne_lt hv'] at hv
  exact (D.sep hw' hv' h).not_lt ((x.dist_le _ _).trans_lt (max_lt hw hv))

theorem r_other (hw : D.r w x < 1) (hne : v ≠ w) : D.r v x = 1 :=
  (D.r_le_one ..).eq_or_lt.resolve_right fun hv => hne (D.eq_of_lt hv hw)

def t (w : ι) (z : K) : K :=
  if w = D.pole then z⁻¹ else z - D.c w

def z (w : ι) (t : K) : K :=
  if w = D.pole then t⁻¹ else t + D.c w

theorem t_z (w t) : D.t w (D.z w t) = t := by unfold Fan.t z; split <;> simp

theorem z_t (w z) : D.z w (D.t w z) = z := by unfold Fan.z t; split <;> simp

variable [IsUltrametricDist K]

@[simp]
theorem r_center (w) : D.r w (gauss 0 1) = 1 := by
  unfold r
  split <;> simp

theorem exists_r_lt (hx : x ≠ gauss 0 1) : ∃ w, D.r w x < 1 := by
  rcases lt_or_ge 1 (x 0) with h | h
  · exact ⟨_, D.r_pole_lt.mpr h⟩
  have hr : x.rad < 1 := not_le.mp fun hr => hx (eq_gauss hr h)
  obtain ⟨a, ha⟩ := exists_eval_lt hr
  obtain ⟨w, hw, hw'⟩ := D.cover a
    (by rw [← dist_zero_right]; exact (x.dist_le _ _).trans (max_le ha.le h))
  exact ⟨w, (D.r_ne_lt hw).mpr ((x.le_max _ _).trans_lt (max_lt ha hw'))⟩

theorem center_iff : x = gauss 0 1 ↔ ∀ w, D.r w x = 1 := by
  constructor
  · rintro rfl; exact D.r_center
  intro h
  by_contra hx
  obtain ⟨w, hw⟩ := D.exists_r_lt hx
  exact hw.ne (h w)

theorem pt_not_center (z : K) : pt z ≠ gauss 0 1 := by
  intro he
  have := eq_pt_iff.mp he.symm
  rw [gauss_apply] at this
  exact (zero_lt_one.trans_le (le_max_right ..)).ne' this

def dir (z : K) : ι := (D.exists_r_lt (pt_not_center z)).choose

theorem r_dir (z) : D.r (D.dir z) (pt z) < 1 :=
  (D.exists_r_lt (pt_not_center z)).choose_spec

theorem dir_eq {z} : D.dir z = w ↔ D.r w (pt z) < 1 :=
  ⟨fun h => h ▸ D.r_dir _, fun h => D.eq_of_lt (D.r_dir z) h⟩

theorem norm_t {z} (h : D.r w (pt z) < 1) : ‖D.t w z‖ = D.r w (pt z) := by
  by_cases hw : w = D.pole
  · subst w
    rw [D.r_pole_lt, pt_apply, dist_zero_right] at h
    simp [t, D.r_pole, max_eq_right h.le]
  · rw [D.r_ne_lt hw] at h
    rw [D.r_ne hw, min_eq_right h.le, pt_apply, dist_eq_norm_sub]
    rw [t, ite_eq_right hw]

theorem r_z {t} (h : ‖t‖ < 1) (hp : w = D.pole → 0 < ‖t‖) :
    D.r w (pt (D.z w t)) = ‖t‖ := by
  by_cases hw : w = D.pole
  · subst w
    rw [D.r_pole, z, ite_eq_left rfl, pt_apply, dist_zero_right, norm_inv,
      max_eq_right ((one_lt_inv₀ (hp rfl)).mpr h).le, inv_inv]
  · rw [D.r_ne hw, z, ite_eq_right hw, pt_apply, dist_eq_norm_sub, add_sub_cancel_right,
      min_eq_right h.le]

end Fan

end OAI.AlgebraicGeometry.Langlands.CFF

module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Tiles

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

variable {e}

theorem rad_le {p : Mom (I e)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |p i| ≤ r) :
    radius p ≤ e.s⁻¹ * r := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr e.s_pos.le) hr)
  rw [radius_sq,mul_pow]
  calc
    _ ≤ ∑ _i : Option (I e), r^2 := Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((h i).trans (le_abs_self _))
    _ = dim (I e) * r^2 := by simp [dim]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by cash [dim_le e]) (sq_nonneg _)

/-- Slightly inflated radius at a slope. Used with tile and destination
centers for `Rx`, `Ry` respectively. -/
def over (c : Slope (I e)) := (1 + e.s^50) * radius (dir c)

theorem one_over (c : Slope (I e)) : 1 ≤ over c := by
  cash [one_le_radius_dir c] unfold [over]

theorem over_pos (c : Slope (I e)) : 0 < over c := zero_lt_one.trans_le (one_over _)

def Close (c : Slope (I e)) (p : Mom (I e)) :=
  ∀ i, |p i - dir c i| ≤ e.s^60 * radius (dir c)

theorem near {c : Slope (I e)} {p} (h : Close c p) :
    radius p ∈ Set.Icc ((1-e.s^40)*over c) (over c) := by
  have diff : |radius p - radius (dir c)| ≤ e.s^50 * radius (dir c) := by
    have a : |radius p - radius (dir c)| ≤ radius (p - dir c) := abs_norm_sub_norm_le _ _
    refine (a.trans (rad_le (mul_nonneg (pow_nonneg e.s_pos.le _) (radius_nonneg _)) h)).trans ?_
    lcash only [ssmall e, one_le_radius_dir c]
  have t : 2 * e.s^50 ≤ e.s^40 := by lcash only [ssmall e]
  constructor <;> cash only [t,diff,one_le_radius_dir c] unfold [over]

/-- Tight mass estimates if slopes close to center relative to radius. -/
theorem sandwich (K : Sector (I e)) (c w : Slope (I e)) (h : (K : Set (Slope (I e))) = rect c w)
    (hw : ∀ i, 0 < w i) (hn : ∀ x ∈ K, Close c (dir x)) :
    dens (I e) (over c) * (∏ i, w i) ≤ K.mass ∧
    (1-e.s^30)*K.mass ≤ dens (I e) (over c) * (∏ i, w i) := by
  rw [← volume_rect c w (fun i => (hw i).le), ← h]
  refine ⟨angular_lower K.compact.measurableSet _ (over_pos _) (fun _ hx => (near (hn _ hx)).2),
    ?_⟩
  have h40 : 0 < 1-e.s^40 := by lcash only [ssmall e]
  calc
    _ ≤ (1-e.s^40)^(dim (I e)+1) * K.mass :=
      mul_le_mul_of_nonneg_right (trim e le_rfl) K.mass_pos.le
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left
        (angular_upper K.compact.measurableSet K.compact.measure_lt_top.ne _
          (mul_pos h40 (over_pos c)) (fun _ hx => (near (hn _ hx)).1))
        (pow_nonneg h40.le _)).trans ?_
      exact le_of_eq (by unfold dens; rw [mul_pow]; field_simp; rfl)

namespace Target

variable {Z : Sector (I e)} (T : Target e Z)

def Rx (k : T.Key) := over (T.center k)
def Ry := over T.c

theorem rx_small (k : T.Key) : T.Rx k ≤ e.s⁻¹ ^ 25 := by
  have a : radius (dir (T.center k)) ≤ e.s⁻¹ * U e := by
    apply rad_le (U_pos e).le
    rintro (_|i)
    · rw [dir_none]; lcash [ssmall e] unfold [U]
    · exact T.center_le _ _
  have b : 1 + e.s ^ 50 ≤ 2 := by lcash only [ssmall e]
  unfold Rx over
  refine (mul_le_mul b a (radius_nonneg _) (by norm_num)).trans ?_
  lcash only [ssmall e] unfold [U]

theorem far_c : e.s⁻¹ ^ 500 ≤ radius (dir T.c) := by
  obtain ⟨i,h⟩ := T.far
  exact (h.trans (le_abs_self _)).trans (abs_le_radius (dir T.c) (some i))

theorem y_threshold : e.s⁻¹ ^ 30 ≤ e.s ^ 60 * radius (dir T.c) := by
  lcash [T.far_c,ssmall e]

theorem ratio_min (k : T.Key) : e.s⁻¹ ^ 300 ≤ T.Ry / T.Rx k := by
  rw [le_div_iff₀ (show 0 < T.Rx k from over_pos _)]
  unfold Ry over
  refine le_trans ?_ (le_mul_of_one_le_left (radius_nonneg _) (by cash))
  exact (mul_le_mul_of_nonneg_left (T.rx_small k) (by positivity)).trans
    ((by lcash [ssmall e] : _ ≤ e.s⁻¹ ^ 500).trans T.far_c)

theorem target_upper :
    (1-e.s^30)*Z.mass ≤ dens (I e) T.Ry * ∏ i, T.w i := by
  refine (sandwich Z _ _ T.eq T.w_pos ?_).2
  intro x hx
  change x ∈ (Z : Set (Slope (I e))) at hx
  rw [T.eq] at hx
  intro i
  refine le_trans ?_ T.y_threshold
  have : 1 ≤ e.s⁻¹ ^ 30 := by lcash only [ssmall e]
  match i with
  | none => simpa using (zero_le_one.trans this)
  | some i =>
    rw [dir_some, dir_some]
    linarith only [hx i, (T.range i).2, this]

theorem tile_mass (k : T.Key) :
    dens (I e) (T.Rx k) * (∏ i, T.side i) ≤ (T.tile k).mass ∧
    (1-e.s^30)*(T.tile k).mass ≤ dens (I e) (T.Rx k) * (∏ i, T.side i) := by
  apply sandwich _ _ _ rfl T.side_pos
  intro x hx
  have := one_le_radius_dir (T.center k)
  intro i
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) this)
  match i with
  | none => simp; positivity
  | some i => exact (hx i).trans (by lcash only [T.side_small i, ssmall e])

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex

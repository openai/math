module
public import OAI.NumberTheory.EllipticRank.Gate.Hop.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Wind Housing MeasureTheory

namespace Stage
variable (t : Stage)

theorem site_lower (i c) : t.eps^100 ≤ (t.site i c).mass :=
  (t.goodNode i c).mass_lower t.valid t.M_eps

abbrev dens₀ := normalizer (dim (Axis t.d))

theorem site_upper (i c) : (t.site i c).mass ≤ t.dens₀ * t.eps^6 := by
  have h := (t.goodNode i c)
  let K := t.site i c
  refine (angular_upper K.compact.measurableSet K.compact.measure_lt_top.ne
    1 zero_lt_one (fun x _ => one_le_radius_dir _)).trans ?_
  rw [dens,one_pow,div_one]
  refine mul_le_mul_of_nonneg_left ?_ (normalizer_nonneg _)
  change _ ≤ t.eps ^ 6
  have s := h.solid t.valid
  unfold K site
  change volume.real (cellSector t.toEnv (t.node i c) : Set (Slope (Axis t.d))) ≤ _
  rw [s.volume t.valid zero_lt_one,sub_zero,one_mul]
  refine mul_le_of_le_one_left (pow_nonneg t.eps_pos.le _) ?_
  apply Finset.prod_le_one₀ (fun k _ => (s k).le)
  intro k _
  exact (h.width_range t.valid (.inl k)).2

private def rad := 1 / (t.eps*t.margin^2)

private theorem fuel_radius (i x) (hx : x ∈ t.fuelSite i) : radius (dir x) ≤ t.rad := by
  have h (k : Axis t.d) : |x k| ≤ t.rad*t.s := by
    have w : |x k - t.hop i k / t.v| ≤ t.eps*t.margin / t.v / 2 := hx k
    unfold hop at w
    split at w <;> gpay geometry t [w,t.offset_abs i] unfold [rad]
  apply le_of_sq_le_sq _ (by gpay geometry t unfold [rad])
  rw [radius_sq]
  calc
    _ ≤ ∑ _ : Option (Axis t.d), (t.rad*t.s)^2 := by
      refine Finset.sum_le_sum ?_
      rintro (_|k) _
      · change 1^2 ≤ (_ : ℝ); gpay geometry t unfold [rad]
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h k) _
    _ ≤ _ := by
      simp [Axis,Tag]
      gpay geometry t unfold [rad]

/-- Despite extreme slopes, fuel sector much heavier than cell;
helps the hop certificate. -/
theorem fuel_lower (i) : t.dens₀ * t.eps^4 ≤ (t.fuelSite i).mass := by
  let R := rad t
  have hr : 0 < R := by gpay geometry t unfold [rad]
  refine le_trans ?_ (angular_lower (t.fuelSite i).compact.measurableSet R hr (fuel_radius t i))
  let w := t.eps*t.margin / t.v
  have hw : 0 < w := by gpay geometry t
  unfold fuelSite
  change _ ≤ _ * volume.real (rect _ (fun _ => w))
  rw [volume_rect _ (fun _ => w) (fun _ => hw.le),Finset.prod_const]
  let n := Fintype.card (Axis t.d)
  have hn : n ≤ 100000*t.d := by
    simp [n,Tag]
    cash [t.d_large]
  have hM : 1 ≤ t.M := by gpay geometry t
  have hu : (R/w)^n ≤ t.eps⁻¹ := by
    refine (pow_le_pow_left₀ (by positivity) (show R/w ≤ t.M by
      gpay geometry t unfold [rad]) n).trans ((pow_le_pow_right₀ hM hn).trans t.M_eps)
  rw [div_pow] at hu
  rw [Finset.card_univ,dens,show dim (Axis t.d) + 1 = n + 2 by simp [dim,n],pow_add]
  change _ ≤ t.dens₀ / (R^n * R^2) * w^n
  have hR : t.eps^3 * R^2 ≤ 1 := by gpay geometry t unfold [rad]
  mcash only [hu,hR,hr,t.eps_pos,pow_pos hr n,pow_pos hw n,
    show 0 < t.dens₀ from normalizer_pos _]

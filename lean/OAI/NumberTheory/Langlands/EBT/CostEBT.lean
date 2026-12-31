module

public import OAI.NumberTheory.Langlands.EBT.Extended

/-! Directed energy and second-moment relation. -/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.EBT

variable {X : Type*} [Lattice X] [EMetricSpace X] [EBT X] {x y z : X}

/-- Half the directed second moment. -/
def cost (x y : X) := ∫⁻ t in Set.Ici 0, egap x (eshift y t)

theorem meas (x y : X) : Measurable (fun t ↦ egap x (eshift y t)) :=
  Continuous.measurable (by fun_prop)

theorem cost_mono {x' y' : X} (h : x ≤ x') (k : y' ≤ y) : cost x y ≤ cost x' y' :=
  lintegral_mono fun _ ↦ egap_mono h (eshift_mono k le_rfl)

theorem cost_zero (h : x ≤ y) : cost x y = 0 := by
  unfold cost
  rw [lintegral_eq_zero_iff (meas ..)]
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact egap_zero.mpr ((eshift_zero _).symm.le.trans (eshift_mono h ht))

@[simp] theorem cost_self (x : X) : cost x x = 0 := cost_zero le_rfl

theorem cost_quasi (x y z : X) : cost x z ≤ 2 * cost x y + 2 * cost y z := by
  have aux (x y : X) :
      ∫⁻ t in Set.Ici 0, egap x (eshift y (t * 2⁻¹)) = 2 * cost x y := by
    have H := setLIntegral_map (μ := volume) (measurableSet_Ici (a := 0)) (meas x y)
      (g := fun t ↦ t * 2⁻¹) (by fun_prop)
    have eq : (fun t : ℝ ↦ t * 2⁻¹) ⁻¹' Set.Ici 0 = Set.Ici 0 :=
      Set.ext fun t ↦ (show 0 ≤ t * 2⁻¹ ↔ 0 ≤ t from mul_nonneg_iff_of_pos_right (by positivity))
    rw [eq, Real.map_volume_mul_right (by norm_num), Measure.restrict_smul,
      lintegral_smul_measure] at H
    simpa [cost] using H.symm
  rw [← aux, ← aux, ← lintegral_add_left (Continuous.measurable (by fun_prop))]
  exact lintegral_mono fun t ↦ by simpa [← div_eq_mul_inv] using egap_split x y z (t/2) (t/2)

theorem cost_triangle_finite (h : cost x y < ∞) (k : cost y z < ∞) : cost x z < ∞ :=
  (cost_quasi ..).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) h, ENNReal.mul_lt_top (by simp) k⟩)

/-- Finite cost for a point below a scalar translate. -/
theorem cost_shift_bound {s : ℝ} (h : x ≤ eshift y s) : cost x y < ∞ := by
  let c := (mass X : ℝ≥0∞) * ENNReal.ofReal s
  calc
    cost x y ≤ ∫⁻ t, (Set.Icc 0 s).indicator (fun _ ↦ c) t := by
      rw [cost, ← lintegral_indicator measurableSet_Ici]
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ Set.Ici 0
      · rw [Set.indicator_of_mem ht]
        rcases le_total t s with k|k
        · rw [Set.indicator_of_mem (show _ ∈ Set.Icc 0 s from ⟨ht,k⟩)]
          rw [show c = _ from (egap_orbit y s).symm]
          exact egap_mono h ((eshift_zero y).symm.le.trans (eshift_mono le_rfl ht))
        rw [egap_zero.mpr (h.trans (eshift_mono le_rfl k))]
        exact zero_le
      rw [Set.indicator_of_notMem ht]
      exact zero_le
    _ < ∞ := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)

theorem egap_finite (h : cost x y < ∞) : egap x y < ∞ := by
  have : NeZero (volume.restrict (Set.Ici (0 : ℝ))) := ⟨by simp⟩
  obtain ⟨t,ht⟩ := (ae_lt_top (meas ..) h.ne).exists
  refine (egap_triangle ..).trans_lt (ENNReal.add_lt_top.mpr ⟨ht, ?_⟩)
  rw [egap_orbit]
  exact ENNReal.mul_lt_top (by simp) (by simp)

def Same (x y : X) : Prop := cost x y < ∞ ∧ cost y x < ∞

@[refl] theorem Same.refl (x : X) : Same x x := by simp [Same]

@[symm] theorem Same.symm : Same x y → Same y x := And.symm

theorem Same.trans (h : Same x y) (k : Same y z) : Same x z :=
  ⟨cost_triangle_finite h.1 k.1, cost_triangle_finite k.2 h.2⟩

theorem Same.edist (h : Same x y) : edist x y < ∞ := by
  rw [edist_eq]
  exact ENNReal.add_lt_top.mpr ⟨egap_finite h.1, egap_finite h.2⟩

theorem same_eshift (x : X) (t : ℝ) : Same (eshift x t) x :=
  ⟨cost_shift_bound le_rfl, cost_shift_bound (s := -t) (by simp)⟩

theorem cost_inf (x y a b : X) : cost (x ⊓ y) (a ⊓ b) ≤ cost x a + cost y b := by
  unfold cost
  rw [← lintegral_add_left (meas ..)]
  exact lintegral_mono fun _ ↦ egap_eshift_inf ..

theorem Same.inf₂ {a b : X} (h : Same x a) (k : Same y b) : Same (x ⊓ y) (a ⊓ b) :=
  ⟨(cost_inf ..).trans_lt (ENNReal.add_lt_top.mpr ⟨h.1,k.1⟩),
   (cost_inf ..).trans_lt (ENNReal.add_lt_top.mpr ⟨h.2,k.2⟩)⟩

theorem Same.inf (h : Same x z) (k : Same y z) : Same (x ⊓ y) z := by simpa using h.inf₂ k

theorem cost_sup (x y a b : X) : cost (x ⊔ y) (a ⊔ b) ≤ cost x a + cost y b := by
  unfold cost
  rw [← lintegral_add_left (meas ..)]
  exact lintegral_mono fun _ ↦ egap_eshift_sup ..

theorem Same.sup₂ {a b : X} (h : Same x a) (k : Same y b) : Same (x ⊔ y) (a ⊔ b) :=
  ⟨(cost_sup ..).trans_lt (ENNReal.add_lt_top.mpr ⟨h.1,k.1⟩),
   (cost_sup ..).trans_lt (ENNReal.add_lt_top.mpr ⟨h.2,k.2⟩)⟩

theorem Same.sup (h : Same x z) (k : Same y z) : Same (x ⊔ y) z := by simpa using h.sup₂ k

theorem Same.between {a : X} (hx : x ≤ y) (hz : y ≤ z) (h : Same x a) (k : Same z a) :
    Same y a :=
  ⟨(cost_mono hz le_rfl).trans_lt k.1, (cost_mono le_rfl hx).trans_lt h.2⟩

theorem cost_lsc {f g : ℕ → X} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    cost x y ≤ liminf (fun n ↦ cost (f n) (g n)) atTop := by
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le (fun _ ↦ meas ..))
  intro t
  have cont : Continuous (fun p : X × X ↦ egap p.1 (eshift p.2 t)) := by fun_prop
  exact ((cont.tendsto _).comp (hf.prodMk_nhds hg)).liminf_eq.symm.le

def action (x y : X) : ℝ≥0∞ := 2 * (cost x y + cost y x)

theorem action_finite : action x y < ∞ ↔ Same x y := by
  unfold action Same
  constructor
  · intro h
    apply ENNReal.add_lt_top.mp
    exact (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans_lt h
  · intro h
    exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr h)

theorem action_lsc {f g : ℕ → X} {b : ℝ≥0∞} (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 y)) (h : ∀ᶠ n in atTop, action (f n) (g n) ≤ b) :
    action x y ≤ b := by
  let F (x y : X) (t : ℝ) := egap x (eshift y t) + egap y (eshift x t)
  have m (x y : X) : Measurable (F x y) := (meas ..).add (meas ..)
  have eq (x y : X) : action x y = ∫⁻ t in Set.Ici 0, F x y t + F x y t := by
    rw [action, two_mul, lintegral_add_left (m ..)]
    unfold F cost
    rw [lintegral_add_left (meas ..)]
  simp_rw [eq] at h ⊢
  refine le_trans ?_ ((lintegral_liminf_le (fun _ ↦ (m ..).add (m ..))).trans
    (le_trans (liminf_le_liminf h) (liminf_const _).le))
  refine lintegral_mono fun t ↦ ?_
  have cont : Continuous (fun p : X × X ↦ F p.1 p.2 t + F p.1 p.2 t) := by
    unfold F; fun_prop
  exact ((cont.tendsto _).comp (hf.prodMk_nhds hg)).liminf_eq.symm.le

end OAI.NumberTheory.Langlands.EBT

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BasicImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Finsum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-! Finite-place estimates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2

namespace GuardImpl

open Guard Rx Real

variable {F : Level} {p q : Profile} {A : Pole} {w : FPlace F} {m : ℕ}
variable {a b L S U Y C : ℝ}

/-- Y-weight. -/
def yw (p : Profile) (z : F.Time) :=
  radius (some z) * ENNReal.ofReal (p.down F z)

lemma yw_eq (p : Profile) (z : F.Time) :
    yw p z = ENNReal.ofReal (z.R * p.down F z) := by
  rw [yw, ENNReal.ofReal_mul z.R_pos.le]
  rfl

lemma yw_ne {z : F.Time} : yw p z ≠ 0 ↔ 0 < p.down F z := by
  rw [yw, mul_ne_zero_iff]
  simp

lemma yw_le (hy : ∀ x : TimeAxis, x.R * p x ≤ Y) (z : F.Time) :
    yw p z ≤ ENNReal.ofReal Y := by
  rw [yw_eq]
  exact ENNReal.ofReal_le_ofReal (hy (F.liftTime z))

lemma base_yw (hy : ∀ x : TimeAxis, x.R * p x ≤ Y)
    (hd : ∀ x y, 0 < p x → 0 < p y → y.t - x.t < m * period w)
    (x) : base w x (yw p) ≤ m * ENNReal.ofReal Y := by
  apply base_le w (fun z _ => yw_le hy z)
  intro a b ha hb
  exact hd (F.liftTime a) (F.liftTime b) (yw_ne.mp ha) (yw_ne.mp hb)

lemma finiteSum_seams (w : FPlace F) (v : Place F) (b x y) :
    finiteSum w v (orbit w b) (ofSeam p + ofSeam q) x y =
      cap w b x y (fun z => ENNReal.ofReal ((p+q).down F z)) := by
  rw [finiteSum_eq]
  simp

lemma cost_fin_of_base_upper :
    0 ≤ U → 0 ≤ Y →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x, base w x (yw (p+q)) ≤ m * ENNReal.ofReal Y) →
    (∀ x y, 0 < p.down F x → 0 < q.down F y → x.t = y.t →
      ∀ u : ℝ, x.g⁻¹ * y.g ∈ w.upper ℚ u → u ≤ U) →
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (m + U) * period w) := by
  intro hU hY hy hd hu
  apply cost_fin_seams_le
  intro x y _ hp hq
  have hi : indices w (some x) (some y) ⊆ Ioc 0 U := by
    rintro u ⟨hu0,ht,hg⟩
    exact ⟨hu0,hu x y hp hq ht _ hg⟩
  rw [finiteSum_seams]
  refine (cap_le w (by simp) hi ?_ (fun z => yw_le hy z)
    (C := m * ENNReal.ofReal Y)).trans_eq ?_
  · exact hd x
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hY,
    ENNReal.ofReal_add (by positivity) hU, ENNReal.ofReal_natCast]
  ring

lemma cost_fin_upper :
    p ⊓ q = 0 → 0 ≤ U → 0 ≤ Y →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t < m * period w) →
    (∀ x y, 0 < p.down F x → 0 < q.down F y → x.t = y.t →
      ∀ u : ℝ, x.g⁻¹ * y.g ∈ w.upper ℚ u → u ≤ U) →
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (m + U) * period w) := by
  exact fun _ hU hY hy hd => cost_fin_of_base_upper hU hY hy (base_yw hy hd)

lemma choose_count (w : FPlace F) (hS : 0 ≤ S) :
    ∃ m : ℕ, S < m * period w ∧ m * period w ≤ S + period w := by
  refine ⟨⌊S / period w⌋₊ + 1, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ (period_pos w)]
    exact Nat.lt_floor_add_one _
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ (period_pos w)).mp
      (Nat.floor_le (div_nonneg hS (period_pos w).le))) le_rfl

private lemma apart_aux (h : p ⊓ q = 0) {x y}
    (hp : 0 < p.down F x) (hq : 0 < q.down F y) : x ≠ y := by
  rintro rfl
  have := lt_min hp hq
  rw [← Profile.down_inf, h, Profile.down_zero] at this
  exact lt_irrefl _ this

private lemma cost_fin_break
    (hU : 0 ≤ U) (hu : ∀ u > U, w.upper ℚ u = ⊥)
    (h : p ⊓ q = 0) (hS : 0 ≤ S) (hY : 0 ≤ Y)
    (hy : ∀ x : TimeAxis, x.R * (p+q) x ≤ Y)
    (hd : ∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t ≤ S) :
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (S + (1 + U) * period w)) := by
  obtain ⟨m,hm,hm'⟩ := choose_count w hS
  refine (cost_fin_upper (m := m) h hU hY hy
    (fun x y hx hy => (hd x y hx hy).trans_lt hm) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x y hp hq ht u hg
    by_contra! hlo
    rw [hu u hlo, Subgroup.mem_bot, inv_mul_eq_one] at hg
    exact apart_aux h hp hq (TimeType.ext ht hg)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hY

lemma cost_fin :
    p ⊓ q = 0 → 0 ≤ S → 0 ≤ Y →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t ≤ S) →
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (S + (1 + w.breakBound ℚ) * period w)) := by
  exact cost_fin_break (w.breakBound_nonneg ℚ) (fun _ => w.upper_eq_bot ℚ)

lemma cost_fin_zero :
    (∀ x y, 0 < p.down F x → 0 < q.down F y → ¬ SameOrbit w x y) →
    cost F (.finite w) (ofSeam p) (ofSeam q) = 0 := by
  intro h
  exact nonpos_iff_eq_zero.mp
    (cost_fin_seams_le w fun x y hxy hp hq => (h x y hp hq hxy).elim)

lemma cost_fin_zero_iff : 0 ≤ p → 0 ≤ q →
    (cost F (.finite w) (ofSeam p) (ofSeam q) = 0 ↔
      ∀ x y, 0 < p.down F x → 0 < q.down F y → ¬ SameOrbit w x y) := by
  intro _ hq
  refine ⟨?_, cost_fin_zero⟩
  intro e x y hp hy hxy
  let v := x.g • Place.finite w
  have hsum : 0 < depth v (ofSeam p + ofSeam q) (some x) := by
    rw [depth_add]
    exact add_pos_of_pos_of_nonneg hp (Profile.down_mono F hq x)
  apply (finiteSum_pos w v (orbit w x) (by simp) hsum (some x) (some y)).not_ge
  rw [← e]
  exact finiteSum_le_cost w x (by simp) (some_mem_points.mpr hxy) hp hy

lemma eq_of_unram (h : w.inertiaOver ℚ = ⊥) {x y}
    (hxy : SameOrbit w x y) (ht : |y.t - x.t| < period w) : x = y := by
  have e := hxy.t_eq ht
  rw [sameOrbit_iff_of_eq e, h, Subgroup.mem_bot, inv_mul_eq_one] at hxy
  exact TimeType.ext e hxy

lemma not_sameOrbit (h : p ⊓ q = 0) (hu : w.inertiaOver ℚ = ⊥)
    (hd : ∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t < period w)
    (x y) (hp : 0 < p.down F x) (hq : 0 < q.down F y) :
    ¬ SameOrbit w x y := by
  intro hxy
  refine apart_aux h hp hq (eq_of_unram hu hxy ?_)
  have hx : 0 < (p+q) (F.liftTime x) :=
    add_pos_of_pos_of_nonneg hp ((show 0 ≤ q from h ▸ inf_le_right) (F.liftTime x))
  have hy : 0 < (p+q) (F.liftTime y) :=
    add_pos_of_nonneg_of_pos ((show 0 ≤ p from h ▸ inf_le_left) (F.liftTime y)) hq
  rw [abs_sub_lt_iff]
  exact ⟨hd _ _ hx hy,hd _ _ hy hx⟩

lemma cost_fin_zero_unram :
    p ⊓ q = 0 → w.inertiaOver ℚ = ⊥ →
    (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t < period w) →
    cost F (.finite w) (ofSeam p) (ofSeam q) = 0 := by
  exact fun h hu hd => cost_fin_zero (not_sameOrbit h hu hd)

open Filter

lemma tendsto_period (F : Level) : Tendsto (period (F := F)) cofinite atTop := by
  have : Tendsto (fun w : FPlace F => w.p.val) cofinite cofinite :=
    Subtype.val_injective.tendsto_cofinite.comp FPlace.tendsto_p
  rw [Nat.cofinite_eq_atTop] at this
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp this)

lemma eventually_unram (F : Level) :
    ∀ᶠ w : FPlace F in cofinite, w.inertiaOver ℚ = ⊥ := by
  filter_upwards [FPlace.tendsto_p.eventually F.eventually_unram] with w hw
  rw [← Subgroup.card_eq_one, FPlace.card_inertiaOver]
  exact (Level.unram_iff_ramificationIdx w).mp hw

lemma cost_fin_uniform : ∀ (F : Level), ∃ D : ℝ, 0 ≤ D ∧
    ∀ (w : FPlace F) (p q : Profile) (S Y : ℝ),
      p ⊓ q = 0 → 0 ≤ S → 0 ≤ Y →
      (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
      (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t ≤ S) →
      cost F (.finite w) (ofSeam p) (ofSeam q) ≤ ENNReal.ofReal (Y * (2*S + D)) ∧
      (max S D < period w → cost F (.finite w) (ofSeam p) (ofSeam q) = 0) := by
  intro F
  obtain ⟨D,hD⟩ := (((eventually_cofinite.mp (eventually_unram F)).image
    (fun w => (1 + w.breakBound ℚ) * period w)).insert 0).bddAbove
  have h0 : 0 ≤ D := hD (mem_insert ..)
  refine ⟨D,h0,?_⟩
  intro w p q S Y h hS hY hy hd
  by_cases hu : w.inertiaOver ℚ = ⊥
  · by_cases hs : S < period w
    · rw [cost_fin_zero_unram h hu (fun x y hx hy => (hd x y hx hy).trans_lt hs)]
      simp
    have hlo (u : ℝ) : w.upper ℚ u = ⊥ :=
      bot_unique (hu ▸ w.upper_le ℚ u)
    exact ⟨(cost_fin_break (U := 0) le_rfl (fun u _ => hlo u) h hS hY hy hd).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hY)),
      fun h' => (hs (max_lt_iff.mp h').1).elim⟩
  · have hbound : (1 + w.breakBound ℚ) * period w ≤ D :=
      hD (mem_insert_of_mem _ ⟨w,hu,rfl⟩)
    have hp : period w ≤ D := le_trans
      (le_mul_of_one_le_left (period_pos w).le (le_add_of_nonneg_right (w.breakBound_nonneg ℚ)))
      hbound
    exact ⟨(cost_fin h hS hY hy hd).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hY)),
      fun h' => (hp.not_gt (max_lt_iff.mp h').2).elim⟩

private def ew (b : ℝ) (p : Profile) (x : F.Time) :=
  ENNReal.ofReal (exp b) * ENNReal.ofReal (p.down F x)

private lemma base_ew (h : ∀ x, p x ≤ C) (ht : ∀ x, 0 < p x → x.t ∈ Icc a L)
    (hm : L - a < m * period w) (x) :
    base w x (ew b p) ≤ m * ENNReal.ofReal (exp b * C) := by
  apply base_le
  · intro z _
    rw [ew, ENNReal.ofReal_mul (exp_pos b).le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h (F.liftTime z))) _
  · have ht' {x : F.Time} (hx : ew b p x ≠ 0) : x.t ∈ Icc a L :=
      ht (F.liftTime x) (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hx)))
    exact fun _ _ hx hy => (sub_le_sub (ht' hy).2 (ht' hx).1).trans_lt hm

lemma cost_fin_early : ∀ {d : ℝ},
    0 ≤ p → 0 ≤ q → 0 ≤ S → b < d → 0 ≤ C →
    (∀ x, p x ≤ C) → (∀ x, q x ≤ C) →
    (∀ x, 0 < p x → x.t ∈ Icc (b-S) b) →
    (∀ x, 0 < q x → x.t ∈ Icc d (d+S)) →
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (exp b * C * (2 * (S + period w))) := by
  intro d _ _ hS hbd hC hp hq ht hu
  apply cost_fin_seams_le
  intro x y _ hx hy
  have hxb : x.t ≤ b := (ht (F.liftTime x) hx).2
  have hne : x.t ≠ y.t := ((hxb.trans_lt hbd).trans_le (hu (F.liftTime y) hy).1).ne
  have hi : indices w (some x) (some y) = ∅ := by ext; simp [hne]
  rw [finiteSum_seams]
  obtain ⟨m,hm,hS'⟩ := choose_count w hS
  refine (cap_le_base w (by simp) hi (g := fun z => ew b p z + ew b q z) ?_).trans ?_
  · intro z _
    rw [ew, ew, ← mul_add, Profile.down_add]
    refine mul_le_mul' ((min_le_left ..).trans ((min_le_left ..).trans ?_))
      ENNReal.ofReal_add_le
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hxb)
  · rw [base_add]
    refine (mul_le_mul_right (add_le_add
      (base_ew (m := m) hp ht (by linarith) x)
      (base_ew (m := m) hq hu (by linarith) x)) _).trans ?_
    calc
      _ = ENNReal.ofReal (exp b * C * (2 * (m * period w))) := by
        rw [ENNReal.ofReal_mul (show 0 ≤ exp b * C by positivity),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
          ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        ring
      _ ≤ _ := by gcongr

/-- Label-pin radial bound. -/
lemma cost_fin_of_base
    (h : ∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      ENNReal.ofReal (x.R * A.down F (x.g • Place.finite w)) +
        ENNReal.ofReal (period w) * base w x (yw p) ≤ ENNReal.ofReal C) :
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  apply cost_fin_pin_le
  intro x hp ha
  rw [finiteSum_eq]
  simp only [radius_none, min_eq_left le_top, radius_some,
    seam_add,seam_ofSeam,seam_ofX,add_zero,x_add,x_ofSeam,x_ofX,zero_add]
  refine le_trans (add_le_add ?_ ?_) (h x hp ha)
  · rw [ENNReal.ofReal_mul x.R_pos.le]
  · exact cap_le_base w (by simp) (by simp)
      (fun _ _ => mul_le_mul_left (min_le_right ..) _)

private lemma cost_fin_of_sum
    (h : ∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      ENNReal.ofReal (x.R * A.down F (x.g • Place.finite w)) +
        ENNReal.ofReal (period w / index w) *
        (∑' y : orbit w x, yw p y.val) ≤ ENNReal.ofReal C) :
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  apply cost_fin_of_base
  intro x hp ha
  specialize h x hp ha
  rwa [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (index_pos w)), ENNReal.ofReal_natCast,
    div_eq_mul_inv, mul_assoc] at h

private lemma lift_sum {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + period w / index w * s ≤ C) :
    ENNReal.ofReal r + ENNReal.ofReal (period w / index w) * ENNReal.ofReal s ≤
      ENNReal.ofReal C := by
  have hu := div_nonneg (period_pos w).le (Nat.cast_nonneg (α := ℝ) (index w))
  rw [← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_add hr (mul_nonneg hu hs)]
  exact ENNReal.ofReal_le_ofReal h

lemma cost_fin_test_pin :
    0 ≤ p →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      ∀ s : Finset F.Time, (∀ y ∈ s, SameOrbit w x y) →
        x.R * A.down F (x.g • Place.finite w) +
          period w / index w * (∑ y ∈ s, y.R * p.down F y) ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  intro hp h
  apply cost_fin_of_sum
  intro x hx ha
  rw [ENNReal.tsum_eq_iSup_sum, ENNReal.mul_iSup, ENNReal.add_iSup]
  refine iSup_le fun s => ?_
  have nn (y : orbit w x) : 0 ≤ y.val.R * p.down F y :=
    mul_nonneg y.val.R_pos.le (Profile.down_mono F hp y.val)
  simp_rw [yw_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => nn y)]
  refine lift_sum (mul_nonneg x.R_pos.le ha.le) (Finset.sum_nonneg (fun y _ => nn y)) ?_
  have h' := h x hx ha (s.map (Function.Embedding.subtype _))
    (by intro y hy; obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy; exact y.prop)
  rwa [Finset.sum_map] at h'

lemma cost_fin_orbit_pin :
    0 ≤ p → p.Compact →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      x.R * A.down F (x.g • Place.finite w) +
        period w / index w * (∑' y : orbit w x, (y : F.Time).R * p.down F y) ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  intro hp hc h
  apply cost_fin_of_sum
  intro x hx ha
  have nn (y : orbit w x) : 0 ≤ y.val.R * p.down F y :=
    mul_nonneg y.val.R_pos.le (Profile.down_mono F hp y.val)
  simp_rw [yw_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg nn]
  · exact lift_sum (mul_nonneg x.R_pos.le ha.le) (tsum_nonneg nn) (h x hx ha)
  · apply summable_of_hasFiniteSupport
    have hf := orbit_finite_compact w (x := x) (hc.hasCompactSupport_down F)
    exact (hf.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
      (fun y hy => ⟨y.prop,subset_tsupport _ (right_ne_zero_of_mul hy)⟩)

lemma cost_fin_unique_pin :
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      ∀ y, SameOrbit w x y → 0 < p.down F y → x = y) →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      x.R * A.down F (x.g • Place.finite w) +
        period w / index w * (x.R * p.down F x) ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  intro hu h
  apply cost_fin_of_sum
  intro x hx ha
  rw [tsum_eq_single (⟨x, by simp⟩ : orbit w x)]
  · rw [yw_eq]
    exact lift_sum (mul_nonneg x.R_pos.le ha.le)
      (mul_nonneg x.R_pos.le hx.le) (h x hx ha)
  · intro y hy
    by_contra hpos
    exact hy (Subtype.ext (hu x hx ha y y.prop (yw_ne.mp hpos)).symm)

lemma cost_fin_transpose_pin :
    0 ≤ p → p.Compact → p.AtLevel F →
    (∀ (v : FPlace F), 0 < A.down F (.finite v) →
      ∀ x : F.Time, x.g • v = w → 0 < p.down F x →
        x.R⁻¹ * A.down F (.finite v) +
          period v / index v * (∑' y : orbit v x, p.down F y) ≤ C) →
    cost F (.finite w) (ofSeam p.transpose) (ofX A) ≤ ENNReal.ofReal C := by
  intro hp hc hl h
  apply cost_fin_orbit_pin ((p.transpose_nonneg).mpr hp) hc.transpose
  intro x hx ha
  rw [hl.down_transpose, mul_pos_iff_of_pos_left (inv_pos.mpr x.R_pos)] at hx
  specialize h (x.g • w) ha x⁻¹ (by simp) hx
  rw [period_smul, index_smul, tsum_orbit_inv] at h
  have eq (y : F.Time) : y.R * p.transpose.down F y = p.down F y⁻¹ := by
    rw [hl.down_transpose, mul_inv_cancel_left₀ y.R_ne_zero]
  simp_rw [eq]
  rwa [TimeType.inv_R, inv_inv] at h

private lemma cost_fin_base_bound
    (hL : 0 ≤ L) (hS : 0 ≤ S) (hY : 0 ≤ Y)
    (ha : ∀ g : F.G, A.down F (g • Place.finite w) ≤ S)
    (hl : ∀ x, 0 < p x → x.R ≤ L)
    (hb : ∀ x, 0 < p.down F x → base w x (yw p) ≤ ENNReal.ofReal Y) :
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal (L*S + Y*period w) := by
  apply cost_fin_of_base
  intro x hx hp
  rw [ENNReal.ofReal_add (mul_nonneg hL hS) (mul_nonneg hY (period_pos w).le),
    ENNReal.ofReal_mul hY]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
  · exact mul_le_mul (show x.R ≤ L from hl (F.liftTime x) hx) (ha x.g) hp.le hL
  · exact (mul_le_mul_right (hb x hx) _).trans_eq (mul_comm ..)

lemma cost_fin_count_pin :
    0 ≤ L → 0 ≤ S → 0 ≤ Y →
    (∀ g : F.G, A.down F (g • Place.finite w) ≤ S) →
    (∀ x, 0 < p x → x.R ≤ L) →
    (∀ x : TimeAxis, x.R * p x ≤ Y) →
    (∀ x y, 0 < p x → 0 < p y → y.t - x.t < m * period w) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (L * S + Y * m * period w) := by
  intro hL hS hY ha hl hy hd
  apply cost_fin_base_bound hL hS (by positivity) ha hl
  intro x _
  rw [ENNReal.ofReal_mul hY, ENNReal.ofReal_natCast, mul_comm]
  exact base_yw hy hd x

lemma cost_fin_pin :
    0 ≤ L → 0 ≤ S → 0 ≤ C →
    (∀ g : F.G, A.down F (g • Place.finite w) ≤ S) →
    (∀ x, 0 < p x → x.R ≤ L) →
    (∀ x, p x ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal (L * (S + 2*C*period w)) := by
  intro hL hS hC ha hl hc
  have e : L * (S + 2*C*period w) = L*S + (L*C*2)*period w := by ring
  rw [e]
  apply cost_fin_base_bound hL hS (by positivity) ha hl
  intro x hx
  have hpos : 0 < L := lt_of_lt_of_le (F.liftTime x).R_pos (hl _ hx)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hL, ENNReal.ofReal_ofNat]
  nth_rw 1 [← exp_log hpos]
  apply base_half_line
  · intro z hz
    rw [← exp_le_exp, exp_log hpos]
    exact hl (F.liftTime z) (yw_ne.mp hz)
  · intro z
    rw [yw, radius_some]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hc (F.liftTime z))) _

lemma cost_zero_pin : ∀ {w : Place F},
    (∀ x : F.Time, 0 < p.down F x → ¬ 0 < A.down F (x.g • w)) →
    cost F w (ofSeam p) (ofX A) = 0 := by
  intro v h
  apply nonpos_iff_eq_zero.mp
  cases v with
  | finite w => exact cost_fin_pin_le w (fun x hx ha => (h x hx ha).elim)
  | infinite w => exact cost_arch_pin_le w (fun x hx ha => (h x hx ha).elim)

/-! ### Finiteness -/

lemma pin_bound (A : Pole) (v : Place F) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ g : F.G, A.down F (g • v) ≤ S := by
  obtain ⟨S,h⟩ := (finite_range (fun g : F.G => A.down F (g • v))).bddAbove
  exact ⟨max S 0, le_max_right .., fun g => (h (mem_range_self g)).trans (le_max_left ..)⟩

lemma eventually_pin_zero (A : Pole) (F : Level) :
    ∀ᶠ w : FPlace F in cofinite, ∀ g : F.G, A.down F (g • Place.finite w) = 0 := by
  rw [eventually_all]
  intro g
  have hz : ∀ᶠ v : Place F in cofinite, A.down F v = 0 := A.finite_support_down F
  have hinj : Function.Injective (fun w : FPlace F => g • Place.finite w) :=
    fun _ _ h => Place.finite.inj (MulAction.injective g h)
  exact hinj.tendsto_cofinite.eventually hz

lemma y_bound (p : Profile) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ x : TimeAxis, x.R * p x ≤ Y := by
  obtain ⟨Y,h⟩ := p.expBounded_R.bounded
  exact ⟨Y,(abs_nonneg _).trans (h 1), fun x => (le_abs_self _).trans (h x)⟩

lemma raw_bound (p : Profile) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, p x ≤ C := by
  obtain ⟨C,h⟩ := p.expBounded.bounded
  exact ⟨C,(abs_nonneg _).trans (h 1), fun x => (le_abs_self _).trans (h x)⟩

variable {P Q : Rx}

lemma extent {p : Profile} (hc : p.Compact) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, 0 < p x → x.t ∈ Icc (-L) L := by
  obtain ⟨L,hL⟩ := hc
  exact ⟨max L 0, le_max_right .., fun x hx =>
    abs_le.mp ((hL x hx.ne').trans (le_max_left ..))⟩

lemma radius_le (v : Place F) (h : P ⊓ Q = 0)
    (hl : ∀ x, 0 < (P+Q).seam x → x.R ≤ L) {x y}
    (hx : 0 < depth v P x) (hy : 0 < depth v Q y) :
    min (radius x) (radius y) ≤ ENNReal.ofReal L := by
  have hsum {z : F.Time} (hz : 0 < depth v (P+Q) (some z)) :
      radius (some z) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_le_ofReal (hl (F.liftTime z) hz)
  cases x with
  | some x =>
    have hq : 0 ≤ Q := h ▸ inf_le_right
    exact (min_le_left ..).trans (hsum (hx.trans_le
      (depth_mono _ (le_add_of_nonneg_right hq) _)))
  | none =>
    cases y with
    | none => exact (ne_of_depth_pos v h hx hy rfl).elim
    | some y =>
      have hp : 0 ≤ P := h ▸ inf_le_left
      exact (min_le_right ..).trans (hsum (hy.trans_le
        (depth_mono _ (le_add_of_nonneg_left hp) _)))

lemma cost_fin_lt_top (w : FPlace F) (h : P ⊓ Q = 0) (hc : (P+Q).seam.Compact) :
    cost F (.finite w) P Q < ⊤ := by
  obtain ⟨S, _, hs⟩ := pin_bound (P+Q).x (.finite w)
  obtain ⟨Y, _, hy⟩ := y_bound (P+Q).seam
  obtain ⟨L,hL,hl⟩ := extent hc
  obtain ⟨m,hm,_⟩ := choose_count w (S := L- -L) (by linarith)
  calc
    _ ≤ ENNReal.ofReal (exp L) * ENNReal.ofReal S +
        ENNReal.ofReal (period w) * (m * ENNReal.ofReal Y +
          ENNReal.ofReal Y * ENNReal.ofReal (w.breakBound ℚ)) := by
      rw [cost_fin_le]
      intro b x hx y _ hp hq
      rw [finiteSum_eq]
      apply add_le_add
      · exact mul_le_mul' (radius_le _ h
          (fun z hz => exp_le_exp.mpr (hl z hz).2) hp hq)
          (ENNReal.ofReal_le_ofReal (hs b.g))
      · apply cap_le w hx (indices_subset_bound w (ne_of_depth_pos _ h hp hq))
        · exact base_yw hy (fun x y hx hy =>
            (sub_le_sub (hl y hy).2 (hl x hx).1).trans_lt hm) b
        · exact yw_le hy
    _ < ⊤ := by finiteness

/-- Zero when unramified, no x-pins, and no wrapping. -/
lemma cost_fin_empty (h : P ⊓ Q = 0) (hu : w.inertiaOver ℚ = ⊥)
    (hp : ∀ g : F.G, P.x.down F (g • Place.finite w) = 0)
    (hq : ∀ g : F.G, Q.x.down F (g • Place.finite w) = 0)
    (hd : ∀ x y, 0 < (P+Q).seam x → 0 < (P+Q).seam y → y.t - x.t < period w) :
    cost F (.finite w) P Q = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [cost_fin_le]
  rintro b (_ | x) hx y hy hxp hyq
  · simp [hp] at hxp
  rcases y with _ | y
  · simp [hq] at hyq
  rw [some_mem_points, mem_orbit] at hx hy
  exact (not_sameOrbit (p := P.seam) (q := Q.seam)
    (congrArg seam h) hu hd x y hxp hyq (hx.symm.trans hy)).elim

private lemma finiteCosts_of_cases
    (hz : ∀ᶠ w : FPlace F in cofinite, cost F (.finite w) P Q = 0)
    (hfin : ∀ w, cost F (.finite w) P Q < ⊤)
    (harch : ∀ w, cost F (.infinite w) P Q < ⊤) :
    FiniteCosts F P Q where
  finite := show ∀ᶠ w in cofinite, cost F w P Q = 0 from Place.eventually_cofinite_iff.mpr hz
  lt_top
    | .finite w => hfin w
    | .infinite w => harch w

lemma finiteCosts_of_compact (h : P ⊓ Q = 0) (hc : (P+Q).seam.Compact)
    (harch : ∀ w, cost F (.infinite w) P Q < ⊤) :
    FiniteCosts F P Q := by
  refine finiteCosts_of_cases ?_ (fun w => cost_fin_lt_top w h hc) harch
  obtain ⟨L, _, hl⟩ := extent hc
  filter_upwards [eventually_pin_zero P.x F, eventually_pin_zero Q.x F, eventually_unram F,
    (tendsto_period F).eventually (eventually_gt_atTop (L - -L))] with w hp hq hu hw
  exact cost_fin_empty h hu hp hq
    (fun x y hx hy => (sub_le_sub (hl y hy).2 (hl x hx).1).trans_lt hw)

lemma finiteCosts_of_pin (hb : ∀ x, 0 < p x → x.t ≤ b)
    (harch : ∀ w, cost F (.infinite w) (ofSeam p) (ofX A) < ⊤) :
    FiniteCosts F (ofSeam p) (ofX A) := by
  refine finiteCosts_of_cases ?_ ?_ harch
  · filter_upwards [eventually_pin_zero A F] with w h
    exact cost_zero_pin (fun _ _ => by simp [h])
  · intro w
    obtain ⟨S,hS,hs⟩ := pin_bound A (.finite w)
    obtain ⟨C,hC,hc⟩ := raw_bound p
    exact (cost_fin_pin (exp_pos b).le hS hC hs
      (fun x hx => exp_le_exp.mpr (hb x hx)) hc).trans_lt ENNReal.ofReal_lt_top

end GuardImpl
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

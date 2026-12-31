module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Taper calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Taper

open scoped NNReal

variable {F : GField} (u : Taper) (r : Request F)

theorem indexAt_nonneg (s) : 0 ≤ u.indexAt s := le_max_right _ _

@[simp] theorem zero_age (s) : (0 : Taper).age s = 1 := by
  change (1-s*0).toNNReal=_
  simp

@[simp] theorem zero_indexAt (s) : (0 : Taper).indexAt s = 0 := by
  change max (0 + (1-s)*0) 0 = (0:ℝ)
  simp

@[simp] theorem zero_piece (p k h s) :
    (0 : Taper).piece r p k h s = r.level p k h s := by
  rw [piece, base, zero_age, one_smul]
  rfl

@[simp] theorem zero_fee : (0 : Taper).fee r = 0 := by
  change 0 + 0/2 + 0 * r.A.mass/2 = 0
  simp

@[simp] theorem dropped_piece : u.dropped.piece r = u.piece r := rfl
@[simp] theorem filled_indexAt : u.filled.indexAt = u.indexAt := rfl

@[simp] theorem filled_piece : u.filled.piece r = r.level := by
  funext p k h s
  exact zero_piece r p k h s

@[simp] theorem age_zero : u.age 0 = 1 := by simp [age]

theorem stair_age (S : ℕ) (t s : ℝ) :
    (stair S t).age s = (1-s/S).toNNReal := by
  rw [div_eq_mul_inv]
  rfl

theorem stair_indexAt {S : ℕ} (hS : 1 < S) (t s : ℝ) :
    (stair S t).indexAt s = max (t*(S-s)/((S:ℝ)-1)) 0 := by
  have : (0:ℝ)<S-1 := sub_pos.mpr (by exact_mod_cast hS)
  unfold indexAt stair
  congr 1
  dsimp
  field_simp
  ring

@[fun_prop] theorem continuous_indexAt : Continuous u.indexAt :=
  by unfold indexAt; fun_prop

@[fun_prop] theorem continuous_age : Continuous u.age :=
  by unfold age; fun_prop

@[fun_prop] theorem continuous_mass : Continuous (u.mass r) :=
  by unfold mass; fun_prop

namespace Fits

variable {r u} {p : ℕ} {w : ℝ}

@[simp] theorem zero : (0 : Taper).Fits r p w ↔ r.Fits p w := by
  refine ⟨Fits.toFits, fun hr => ⟨hr, le_rfl, zero_le_one, le_rfl, le_rfl, ?_⟩⟩
  change 0 + 0 + _ < w
  simpa using hr.slack

variable (hu : u.Fits r p w)
include hu

theorem fee_nonneg : 0 ≤ u.fee r := by
  have half_nonneg {x:ℝ} (h : 0 ≤ x) : 0 ≤ x/2 := by positivity
  exact add_nonneg (add_nonneg hu.fixed_nonneg (half_nonneg hu.index_slope_nonneg))
    (half_nonneg (mul_nonneg hu.age_slope_nonneg r.A.mass_nonneg))

theorem filled : u.filled.Fits r p w :=
  ⟨hu.toFits, le_rfl, zero_le_one, hu.fixed_nonneg, hu.index_slope_nonneg, hu.extra_slack⟩

theorem mono {W : ℝ} (hw : w ≤ W) : u.Fits r p W where
  toFits := {hu.toFits with slack := hu.slack.trans_le hw}
  age_slope_nonneg := hu.age_slope_nonneg
  age_slope_le := hu.age_slope_le
  fixed_nonneg := hu.fixed_nonneg
  index_slope_nonneg := hu.index_slope_nonneg
  extra_slack := hu.extra_slack.trans_le hw

theorem dropped : u.dropped.Fits r p (w-u.t) where
  toFits := {hu.toFits with slack := by linarith [hu.extra_slack, hu.index_slope_nonneg]}
  age_slope_nonneg := hu.age_slope_nonneg
  age_slope_le := hu.age_slope_le
  fixed_nonneg := le_rfl
  index_slope_nonneg := hu.index_slope_nonneg
  extra_slack := by change 0 + u.b + _ < _; linarith [hu.extra_slack]

theorem age_of_le_one {s : ℝ} (hs : s ≤ 1) : (u.age s : ℝ) = 1 - s*u.c :=
  Real.coe_toNNReal _ (sub_nonneg.mpr
    ((mul_le_of_le_one_left hu.age_slope_nonneg hs).trans hu.age_slope_le))

theorem indexAt_of_le_one {s : ℝ} (hs : s ≤ 1) : u.indexAt s = u.t + (1-s)*u.b :=
  max_eq_left (add_nonneg hu.fixed_nonneg (mul_nonneg (sub_nonneg.mpr hs) hu.index_slope_nonneg))

theorem dropped_index {s : ℝ} (hs : s ≤ 1) :
    u.dropped.indexAt s + u.t = u.indexAt s := by
  rw [hu.dropped.indexAt_of_le_one hs, hu.indexAt_of_le_one hs]
  simp [Taper.dropped, add_comm]

theorem age_antitone : Antitone u.age := by
  intro s s' h
  exact Real.toNNReal_le_toNNReal
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h hu.age_slope_nonneg) _)

theorem indexAt_antitone : Antitone u.indexAt := by
  intro s s' h
  unfold indexAt
  have := hu.index_slope_nonneg
  gcongr

theorem piece_step (k h s) : (u.piece r p k h s).Step :=
  (hu.step.smul _).add (r.leg_step ..)

theorem base_antitone : Antitone (u.base r) := by
  intro s s' h z
  simp only [base, Profile.smul_apply]
  exact mul_le_mul_of_nonneg_right (hu.age_antitone h) (r.A.nonneg_apply _)

theorem piece_antitone (k h) : Antitone (u.piece r p k h) :=
  fun _ _ h => add_le_add (hu.base_antitone h) (hu.toFits.leg_antitone k _ h)

theorem piece_le_filled (k h) {s : ℝ} (hs : 0 ≤ s) :
    u.piece r p k h s ≤ u.filled.piece r p k h s := by
  rw [filled_piece]
  refine add_le_add ((hu.base_antitone hs).trans ?_) le_rfl
  simp [base]

theorem mass_eq (k h s) :
    u.mass r s = u.indexAt s + (u.piece r p k h s).mass := by
  unfold mass piece base
  rw [Profile.mass_add, Profile.mass_smul, hu.toFits.leg_mass, add_assoc]

theorem mass_antitone : Antitone (u.mass r) := by
  intro s s' h
  rw [hu.mass_eq 0 1, hu.mass_eq 0 1]
  exact add_le_add (hu.indexAt_antitone h) (Profile.mass_le_mass (hu.piece_antitone _ _ h))

theorem mass_of_le_one {s : ℝ} (hs : s ≤ 1) :
    u.mass r s = u.t + (1-s)*u.b + (1-s*u.c)*r.A.mass + (r.a-r.b*s)*r.area := by
  rw [mass, hu.indexAt_of_le_one hs, hu.age_of_le_one hs, max_eq_left]
  exact sub_nonneg.mpr ((mul_le_of_le_one_right hu.slope.le hs).trans hu.taper)

theorem mass_lt {s : ℝ} (hs : 0 ≤ s) : u.mass r s < w := by
  refine (hu.mass_antitone hs).trans_lt ?_
  rw [hu.mass_of_le_one zero_le_one]
  linarith [hu.extra_slack]

theorem fee_eq :
    u.filled.mass r (1/2) - u.mass r (1/2) +
      (u.filled.mass r (1/2) - (0 : Taper).mass r (1/2)) = u.fee r := by
  have h : (1:ℝ)/2 ≤ 1 := by norm_num
  rw [hu.filled.mass_of_le_one h, hu.mass_of_le_one h, (zero.mpr hu.toFits).mass_of_le_one h]
  have h0 : (0 : Taper) = ⟨0,0,0⟩ := rfl
  simp only [h0, Taper.filled, fee]
  ring

theorem dropped_mass {s : ℝ} (hs : s ≤ 1) :
    u.dropped.mass r s + u.t = u.mass r s := by
  rw [hu.dropped.mass_of_le_one hs, hu.mass_of_le_one hs]
  simp only [Taper.dropped]
  ring

end Fits
/-- Eventually the staircase fits at width t+w. Its projection by t then has small fee. -/
theorem eventually_stair {p w} (hr : r.Fits p w) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ S in Filter.atTop,
      (stair S t).Fits r p (t+w) ∧ (stair S t).dropped.fee r ≤ ε := by
  have hc : Filter.Tendsto (fun S => (stair S t).c) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Filter.Tendsto (fun S => (stair S t).b) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop)
  have he : Filter.Tendsto (fun S => (stair S t).dropped.fee r) Filter.atTop (nhds 0) := by
    simpa [fee, dropped] using
      (hb.div_const 2).add ((hc.mul_const r.A.mass).div_const 2)
  filter_upwards [Filter.eventually_gt_atTop 1, hc.eventually (gt_mem_nhds zero_lt_one),
    hb.eventually (gt_mem_nhds (sub_pos.mpr hr.slack)), he.eventually (gt_mem_nhds hε)]
    with S hS hic hib hie
  have : 1 < (S:ℝ) := by exact_mod_cast hS
  exact ⟨⟨{hr with slack := by linarith [hr.slack]},
    inv_nonneg.mpr (Nat.cast_nonneg _), hic.le, ht,
    div_nonneg ht (by linarith),
    by change t + _ + _ < _; linarith⟩, hie.le⟩

end Taper

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

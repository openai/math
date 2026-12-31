module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSweepPlay

/-!
# Sweep lemmas

Budget arithmetic, geometry and price estimates used in both the
solve and comparison. In particular:

* we have broad disc regularity, including gauge background;
* Kerr also allows chamber probes, even with large time motion;
* coercivity at low prices allows the conormals in our chambers
  (with a uniform horizontality bound so we can include late years).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra ZoomCalc EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray

/-! ## Budgets -/

section
variable [Request] [Design] [Forecast] [Block]

structure Fees (y : Year) : Prop where
  pos : 0 < y.sweepFee
  width : y.sweepFee ≤ y.sweepWidth
  tol : y.sweepWidth ≤ y.crewWidth
  B0 : y.sweepWidth ≤ y.B0
  win : y.sweepFee ≤ y.crewWin
  radius : y.crewRadius ≤ y.sweepStart
  start : 10 ^ 6 * y.sweepWidth ≤ y.sweepStart
  fund : y.sweepStart ≤ y.crewFund
  pay : y.sweepStart ≤ y.farPay
  cut : y.crewCut ≤ y.menu.sweepTurns * y.sweepFee

theorem fees (y : Year) : Fees y := by
  let k : ℝ := (s 801 : ℝ) + y.menu.v 245
  have hk : (y.menu.v 245 : ℝ) ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hk' : 1 ≤ k := by eprice [hk]
  have hp := one_le_pow₀ hk' (n := 1000)
  have hp' := lt_of_lt_of_le zero_lt_one hp
  have h : y.sweepFee ≤ y.x := div_le_self y.pos.le hp
  refine ⟨div_pos y.pos hp', h.trans ?_, ?_, ?_, h.trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 8
  · rw [Menu.sweepTurns, Nat.cast_pow, Nat.cast_add, Year.sweepFee]
    show _ ≤ k ^ 2000 * (y.x / k ^ 1000)
    rw [show 2000 = 1000 + 1000 by rfl, pow_add, mul_assoc, mul_div_cancel₀ _ hp'.ne']
    exact le_trans (b := k * y.x) (by eprice [hk, y.pos]) (by
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hk' (by decide)) y.pos.le)
  all_goals eprice [y.pos]

namespace Fees
variable {y : Year} (h : Fees y)
include h

theorem width_pos : 0 < y.sweepWidth := h.pos.trans_le h.width

theorem start_pos : 0 < y.sweepStart := by karith [h.width_pos, h.start]

theorem pay_pos : 0 < y.farPay := h.start_pos.trans_le h.pay

end Fees

variable [Zoom]

structure Budget (w : Schedule) : Prop extends Fees w.y where
  solo : w.y.farPay ≤ w.credit
  covers : 100 * w.credit ≤ w.y.crewCut

omit [Block] [Zoom] in
theorem price_pair (y z : Year) (hn : y.menu.Next z.menu) (hx : z.x = y.f) :
    y.sweepWidth ≤ z.sweepWidth ∧
    y.farPay ≤ z.farPay ∧
    10 ^ 5 * z.farPay ≤ y.crewCut := by
  constructor
  · rw [Year.sweepWidth, Year.sweepWidth, hx]
    eprice [y.pos]
  rw [Year.farPay, Year.farPay, Year.f, Year.f, hx]
  have hv (q : ℚ) : (y.menu.v q : ℝ) ≤ z.menu.v q := by exact_mod_cast hn.le q
  have hu (q : ℚ) : (z.menu.v q : ℝ) ≤ y.menu.v q + 1 := by exact_mod_cast hn.small q
  constructor
  · exact mul_le_mul (le_mul_of_one_le_right y.f_pos.le (by eprice [])) (hv _)
      (Nat.cast_nonneg _) (mul_nonneg y.f_pos.le (Nat.cast_nonneg _))
  calc
    _ ≤ 10 ^ 5 * (y.f * (y.menu.ratio + 1 : ℝ) * ((y.menu.v 234.8 : ℝ) + 1)) := by
      have := y.f_pos
      gcongr <;> exact hu _
    _ ≤ _ := by eprice [y.pos]

theorem Schedule.Good.budget {w : Schedule} (hw : w.Good) : Budget w := by
  cases hp : w.pair with
  | false =>
    refine ⟨fees _, ?_, ?_⟩ <;> rw [credit, hp, Bool.cond_false]
    eprice [w.y.pos]
  | true =>
    obtain ⟨_, hc, hu⟩ := price_pair w.y w.ahead (hw.years hp).1 (hw.years hp).2
    refine ⟨fees _, ?_, ?_⟩ <;> rw [credit, hp, Bool.cond_true]
    · karith [hc, (fees w.y).pay_pos]
    · karith [hu]

theorem Schedule.Meets.width_pay {s r : Schedule} {v : K} (hm : s.Meets r v)
    (hs : s.Good) :
    s.y.sweepWidth ≤ r.y.sweepWidth ∧ r.y.farPay ≤ s.credit := by
  rcases hm.years with h|⟨hp, h⟩
  · rw [h]; exact ⟨le_rfl, hs.budget.solo⟩
  · rw [h, credit, hp, Bool.cond_true]
    exact ⟨(price_pair _ _ (hs.years hp).1 (hs.years hp).2).1, by
      karith [(fees s.ahead).pay_pos]⟩

end

/-! ## Levels -/

theorem span_lo (b : Bool) : 8.8 ≤ span b := by
  cases b <;> unfold span <;> simp only [Bool.cond_true, Bool.cond_false] <;> eprice []

theorem span_hi (b : Bool) : span b ≤ 9.5 := by
  cases b <;> unfold span <;> simp only [Bool.cond_true, Bool.cond_false] <;> eprice []

theorem level_top : (10 : ℝ) ∈ levels := ⟨by eprice [], le_rfl⟩

theorem level_wide : (8.8 : ℝ) ∈ levels := ⟨by eprice [], by eprice []⟩

theorem level_narrow : (8.5 : ℝ) ∈ levels := ⟨by eprice [], by eprice []⟩

theorem level_narrow' : (8.6 : ℝ) ∈ levels := ⟨by eprice [], by eprice []⟩

theorem threshold_cmp : (0.2 : ℝ) ∈ thresholds := ⟨by eprice [], by eprice []⟩

def spans (b : ℝ) : Prop := 8.5 ≤ b ∧ b ≤ 9.5

theorem spans_wide (b : Bool) : spans (span b) :=
  ⟨le_trans (by eprice []) (span_lo b), span_hi b⟩

theorem spans_narrow : spans 8.5 := ⟨le_rfl, by eprice []⟩

namespace spans
variable {b : ℝ} {n i : ℕ}

theorem level (hb : spans b) : b ∈ levels :=
  ⟨le_trans (by eprice []) hb.1, hb.2.trans (by eprice [])⟩

theorem level_add (hb : spans b) : b + 0.1 ∈ levels :=
  ⟨by eprice [hb.1], by eprice [hb.2]⟩

structure Valid (b : ℝ) (i : Tick) : Prop where
  level : i.a ∈ levels
  bound : i.a ≤ b + 0.1
  threshold : i.t ∈ thresholds
  lo : 0.2 ≤ i.t

theorem valid (hb : spans b) (hi : i ≤ n) : Valid b (tick b n i) := by
  let d := ((n : ℝ) - i) / (10 * n)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) (by positivity)
  have hd' : d ≤ 0.1 := by
    by_cases h : n = 0
    · simp only [d, h, Nat.cast_zero, mul_zero, div_zero]; positivity
    exact (div_le_iff₀ (by positivity)).mpr (by eprice [])
  change Valid b ⟨b + d, 0.5 + d⟩
  have h₁ : b + d ≤ b + 0.1 := by gcongr
  have h₂ : 0.2 ≤ 0.5 + d := by eprice [hd]
  have h₃ : 0.5 + d ≤ 0.8 := by eprice [hd']
  exact ⟨⟨hb.level.1.trans (le_add_of_nonneg_right hd), h₁.trans hb.level_add.2⟩,
    h₁, ⟨threshold_cmp.1.trans h₂, h₃⟩, h₂⟩

theorem step (hb : spans b) (hi : i < n) : Step (tick b n i) (tick b n (i + 1)) := by
  have h : ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) / (10 * n) < ((n : ℝ) - i) / (10 * n) := by
    have := Nat.zero_lt_of_lt hi
    gcongr
    exact Nat.lt_succ_self _
  exact ⟨(hb.valid hi.le).level, (hb.valid hi).level, add_lt_add_right h _,
    (hb.valid hi).lo, add_lt_add_right h _, (hb.valid hi.le).threshold.2⟩

end spans

theorem tick_end (b : ℝ) (n : ℕ) : tick b n n = ⟨b, 0.5⟩ := by simp [tick]

/-! ## Pocket geometry -/

variable [Zoom]

theorem pocket_mono {F : Face} (hF : F.OK) : MonotoneOn F.pocket levels :=
  fun _ ha _ hb hab _ hx => ⟨hF.mono ha hb hab hx.1, hx.2⟩

theorem pocket_top {F : Face} (hF : F.OK) {a : ℝ} (ha : a ∈ levels) :
    F.pocket a ⊆ F.pocket 10 :=
  pocket_mono hF ha level_top ha.2

theorem hot_top {F : Face} (hF : F.OK) {a : ℝ} (ha : a ∈ levels) :
    F.hot a ⊆ F.hot 10 :=
  fun _ hx => ⟨hF.mono ha level_top ha.2 hx.1, hx.2⟩

/-- Broad pocket of radial locations through which the background
is nonsingular. -/
def belt : Set Point := {x | 2.6 ≤ radius x ∧ radius x ≤ 3.4}

theorem pocket_belt {F : Face} (hF : F.OK) {a : ℝ} (ha : a ∈ levels)
    {x : Pin} (hx : x ∈ F.pocket a) : x.2 ∈ belt := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hF.pocket_small x (pocket_top hF ha hx))
  change -(0.30 : K) ≤ radius x.2 - 3 at h₁
  change radius x.2 - 3 ≤ 0.30 at h₂
  exact ⟨by karith [h₁], by karith [h₂]⟩

theorem slice_disc {w : ℝ} {x y : Point} (hy : y ∈ disc w x) (v : K) :
    (v, y) ∈ disc w (v, x) := by
  rw [disc_prod]
  exact ⟨by simp, hy⟩

theorem slice_uniform {w : ℝ} {g : Sheet} (h : UniformZ w g) (v : K) :
    UniformZ w (slice g v) :=
  h.comp ((UniformZ.const v).pair .id) (fun _ _ hy => slice_disc hy v)

/-! ## Broad discs and gauge calculations -/

/-- Cost hypothesis for a disc comparison. -/
def Tidy (w : ℝ) (x : Point) (g : MetricSlice K) : Prop :=
  Hol g (disc w x) ∧ ∀ y ∈ disc w x, Price 0 (g y) ∧ Low 0 (g y).det

namespace Tidy
variable {w w' : ℝ} {x : Point} {g f bg : MetricSlice K}

theorem pay (h : Tidy w x g) : Price 0 (g x) :=
  (h.2 x (by simp)).1

theorem det (h : Tidy w x g) : Low 0 (g x).det :=
  (h.2 x (by simp)).2

theorem nice (h : Tidy w x g) : Cal.niceM g x :=
  Cal.niceM_zoom.mpr ⟨w, h.1⟩

theorem mono (h : Tidy w x g) (hle : w ≤ w') : Tidy w' x g :=
  ⟨h.1.mono (disc_anti hle), fun _ hy => h.2 _ (disc_anti hle hy)⟩

theorem const (h : Tidy w x g) : Tidy w x (fun _ => g x) :=
  ⟨.const _, fun _ _ => ⟨h.pay, h.det⟩⟩

theorem cost (hb : Tidy w x bg) (hf : Tidy w x f) (hg : Tidy w x g) :
    ∀ m, m = bg ∨ m = f ∨ m = g → Tidy w x m := by
  rintro _ (rfl | rfl | rfl) <;> assumption

variable [Cal.ZoomTheory]

theorem derivatives [Pavilion] (hg : Tidy w x g) (hf : Tidy w x f) (hw : 0 ≤ w)
    {p : ℝ} (h : PriceOn (disc w x) p (g - f)) :
    Price (p - w) (dm g x - dm f x) ∧ Price (p - 2 * w) (ddm g x - ddm f x) := by
  obtain ⟨h₁, h₂, _⟩ := disc_compare hw (hg.cost hf hg) h
  rw [← dm_sub hg.nice hf.nice, ← ddm_sub hg.nice hf.nice]
  exact ⟨h₁, h₂⟩

theorem self_derivatives [Pavilion] (hg : Tidy w x g) (hw : 0 ≤ w) :
    Price (-w) (dm g x) ∧ Price (-(2 * w)) (ddm g x) := by
  simpa only [zero_sub, dm_const, ddm_const, sub_zero] using
    hg.derivatives hg.const hw (fun _ hy => (hg.2 _ hy).1.sub hg.pay)

theorem nice_christ (hg : Tidy w x g) (i j k : Fin 4) :
    Cal.nice (fun y => christ g y i j k) x := by
  have h := nice_dm hg.nice
  unfold christ EE.christ
  exact (Cal.nice_const _).mul (Cal.nice_sum fun a =>
    (hg.nice.inv hg.det.ne_zero i a).mul
      (((h j k a).add (h k j a)).sub (h a j k)))

theorem nice_gauge (hg : Tidy w x g) (hb : Tidy w x bg) :
    Cal.niceV (DeT.w g bg) x := by
  unfold DeT.w
  refine hg.nice.mulVec (fun k => ?_)
  unfold DeT.trace
  exact Cal.nice_sum fun i => Cal.nice_sum fun j =>
    (hg.nice.inv hg.det.ne_zero i j).mul ((hg.nice_christ k i j).sub (hb.nice_christ k i j))

theorem gauge (hg : Tidy w x g) (hf : Tidy w x f) (hb : Tidy w x bg) :
    dv (DeT.w g bg - DeT.w f bg) x = dv (DeT.w g bg) x - dv (DeT.w f bg) x :=
  dv_sub (hg.nice_gauge hb) (hf.nice_gauge hb)

end Tidy

/-! ## Background for the gauge -/

section
variable {a : K} {x : Point}

theorem outer [KerrK.Theory] (ha : |a| ≤ 1 / 2) (hx : 2.1 ≤ radius x) :
    (a, x) ∈ KerrK.outer :=
  ⟨ha.trans_lt (by karith), ((KerrK.rplus_le a).trans_lt (by karith : (2 : K) < 2.1)).trans_le hx⟩

theorem belt_lower (hx : x ∈ belt) : 2.1 ≤ radius x :=
  le_trans (by karith) hx.1

variable [AxK.Theory]

theorem belt_disc (hx : x ∈ belt) {y : Point} (hy : y ∈ disc 0 x) :
    2.1 ≤ radius y := by
  have h : High 0 (radius x - radius y) := by
    obtain ⟨p, hp, h⟩ := hy
    exact ⟨p, hp, AxK.price_srad_sub h.sub_symm⟩
  have ht := h.abs_lt (b := 0.5) (by zprice [])
  rw [abs_of_pos (by karith : (0 : K) < 0.5)] at ht
  karith [hx.1, (abs_lt.mp ht).2]

theorem tidy_kerr [KerrK.Theory] (ha : |a| ≤ 1 / 2) (hx : x ∈ belt) :
    Tidy 0 x (KerrK.bl a) := by
  refine ⟨?_, fun y hy => ?_⟩
  · have hh := KerrK.hol_bl (p := x) ha (belt_lower hx)
    have hh' := hh.comp (U := disc 0 x) ((Hol.const a).pair .id) (fun _ hy => slice_disc hy a)
    exact hh'
  have hl := belt_disc hx hy
  refine ⟨KerrK.price_bl (p := y) ha hl, ?_⟩
  have hi := (KerrK.price_inv_bl (p := y) ha hl).detZ
  rw [Matrix.det_nonsing_inv, mul_zero, Ring.inverse_eq_inv] at hi
  simpa only [inv_inv, neg_zero] using hi.inv (inv_ne_zero
    (KerrK.metric_bl (outer ha hl)).det_ne)

omit [AxK.Theory] in
theorem dr_eq_ray (x : Point) : AxK.dr x = ray x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [AxK.dr, ktx, ray]
  · simp [AxK.dr, ktx, ray, ksp]
    exact .inl rfl

omit [AxK.Theory] in
theorem ray_eq (hx : x ∈ belt) :
    radius x • ray x = Fin.cons 0 (fun i : Fin 3 => x i.succ) :=
  smul_inv_smul₀ ((show 0 < (2.6 : K) by karith).trans_le hx.1).ne' _

omit [AxK.Theory] in
theorem belt_pay (hx : x ∈ belt) : Price 0 (radius x) := by
  have h : Price 0 (3.4 : K) := by zprice []
  exact h.of_abs_le (le_trans (abs_le.mpr ⟨le_trans (by karith) hx.1, hx.2⟩) (le_abs_self _))

theorem wind_space {F : Face} (h : F.OK) {u v : Pin}
    (hu : u.2 ∈ belt) (hv : v.2 ∈ belt)
    (hn : F.palm u v) :
    AxK.shiftT (u.2 0 - v.2 0) v.2 ∈ disc 0 u.2 := by
  obtain ⟨⟨_, _, hr, _, hd⟩, _⟩ := hn
  have dr : High 0 (radius v.2 - radius u.2) := by
    have d := hd.mul_price h.sigma_price.price
    unfold stride at d
    rw [div_mul_cancel₀ _ h.sigma.ne'] at d
    exact d.mono (add_nonneg (h.J.trans (le_max_right _ _)) h.sp)
  change High F.breeze.J (ray v.2 - ray u.2) at hr
  have i₁ := (belt_pay hv).smul_high (hr.mono h.J)
  have i₂ := dr.smul_price (show Price 0 (ray u.2) by
    rw [← dr_eq_ray]; exact AxK.price_dr _)
  have d := i₁.add i₂
  rw [zero_add, smul_sub, sub_smul, sub_add_sub_cancel, ray_eq hv, ray_eq hu] at d
  refine (show High 0 (AxK.shiftT (u.2 0 - v.2 0) v.2 - u.2) from ?_)
  convert d using 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [AxK.shiftT, ktx]
  · simp [AxK.shiftT, ktx, ksp]

theorem kerr_probe [FaceTheory] [KerrK.Theory]
    {F : Face} (h : F.OK) {b : ℝ} (hb : b ∈ levels) (ha : |a| ≤ 1 / 2) :
    On (F.probes b) (fun x => KerrK.bl a x.2) := by
  intro p hp
  have hbelt (t : K) (ht : t ∈ delta) : (p t).2 ∈ belt :=
    pocket_belt h hb ((FaceTheory.valid h b hb).stays p hp ht)
  have hb0 := hbelt 0 zero_mem_delta
  have ht := tidy_kerr ha hb0
  rcases hp with ⟨ha, _, hn⟩ | ⟨hp, _, hn⟩
  · exact ht.1 ha.snd (fun _ hz => ((hn _ hz).1.1.mono (h.sp.trans h.pace)).snd)
  · let τ : K → K := fun t => (p 0).2 0 - (p t).2 0
    let q : K → Point := fun t => AxK.shiftT (τ t) (p t).2
    have hτ : Arc τ := (Arc.const _).sub (hp.snd.apply 0)
    have hq := AxK.hol_shiftT (hτ.pair hp.snd) (Set.mapsTo_univ _ _)
    change Arc q at hq
    refine (ht.1 hq (fun _ hz => wind_space h hb0 (hbelt _ hz) (hn _ hz))).congr ?_
    intro t hz
    exact (KerrK.toric_bl (outer ha (belt_lower (hbelt _ hz)))).time (τ t)

end

namespace Schedule.Good
variable [Request] [Design] [Forecast] [Block] {w : Schedule} (hw : w.Good)
variable [KerrK.Theory]
include hw

theorem bg_lifts : LiftsOn w.bg {x | x.2 ∈ belt} := by
  have h := KerrK.model_bl.lifts.comp (U := {x : Pin | x.2 ∈ belt})
    ((LiftsOn.const w.spin).pair LiftsOn.id.snd) (fun _ hx => outer hw.spin (belt_lower hx))
  exact h

theorem bg_print {a : Hy ℝ} (ha : Reads w.spin a) (v : K) :
    ModelsOn (slice w.bg v) (Kerr.bl a) belt := by
  intro x hx r hr
  have h := KerrK.model_bl (outer hw.spin (belt_lower hx)) (ha.pair hr)
  exact h

variable [AxK.Theory]

theorem bg_tidy {x : Point} (hx : x ∈ belt) (v : K) :
    Tidy 0 x (slice w.bg v) :=
  tidy_kerr hw.spin hx

theorem bg_turn (h : Turn) (he : h.O = 1) (x : Pin) (hx : x.2 ∈ belt) :
    w.bg (h.act x) = w.bg x := by
  have ht := (KerrK.toric_bl (outer hw.spin (belt_lower hx))).time (h.time x.1)
  rw [AxK.shiftT_eq_add_smul, AxK.dt_eq, ← Pi.single_smul, smul_eq_mul, mul_one] at ht
  rw [Turn.act, he, Matrix.one_mulVec]
  exact ht

end Schedule.Good

/-! ## Conormal coercivity -/

open scoped Matrix

section
variable [AxK.Theory] {x : Point} (hx : x ∈ belt)
include hx

theorem ray_unit : ray x ⬝ᵥ ray x = 1 := by
  rw [← dr_eq_ray]
  exact AxK.dr_dot_self ((show 0 < (2.6 : K) by karith).trans_le hx.1)

theorem ray_bound (i : Fin 4) : |ray x i| ≤ 1 := by
  have h : ray x i ^ 2 ≤ (1 : K) ^ 2 := by
    rw [sq, one_pow, ← ray_unit hx]
    exact Finset.single_le_sum (f := fun j => ray x j * ray x j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (sq_le_sq.mp h).trans (by simp)

theorem ray_spatial {m : Radial.Mat} (hm : Wholesome 1e-7 m) :
    1e-7 ≤ Strip.sq m (ray x) := by
  rw [← dr_eq_ray, AxK.dr]
  have h := ray_unit hx
  rw [← dr_eq_ray, AxK.dr, ktx] at h
  rw [dotProduct, Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add] at h
  exact le_trans (by rw [dotProduct, h, mul_one]) (hm.spatial _)

omit hx [AxK.Theory] in
private theorem form_bound {m : Radial.Mat} {v w : Point} {a b : K}
    (hm : Wholesome 1e-7 m) (hv : ∀ i, |v i| ≤ a) (hw : ∀ i, |w i| ≤ b) :
    |v ⬝ᵥ m⁻¹ *ᵥ w| ≤ 4 * (a * (4 * ((1e-7)⁻¹ * b))) := by
  have h (i : Fin 4) : |(m⁻¹ *ᵥ w) i| ≤ 4 * ((1e-7)⁻¹ * b) := by
    calc
      _ ≤ ∑ j : Fin 4, |m⁻¹ i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, (1e-7)⁻¹ * b := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hm.inv_size i j) (hw j) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  calc
    _ ≤ ∑ i : Fin 4, |v i * (m⁻¹ *ᵥ w) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, a * (4 * ((1e-7)⁻¹ * b)) :=
      Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hv i) (h i) (abs_nonneg _) ((abs_nonneg _).trans (hv i))
    _ = _ := by simp

theorem normal_low {m : Radial.Mat} {n : Point} (hm : Wholesome 1e-7 m)
    (hn : ∀ i, |n i - ray x i| ≤ 1e-18) :
    Low 0 (Strip.sq m n) := by
  have hb : ∀ i, |n i| ≤ 2 := by
    intro i
    karith [abs_sub_abs_le_abs_sub (n i) (ray x i), hn i, ray_bound hx i]
  have ha := (abs_le.mp (form_bound (v := n - ray x) hm hn hb)).1
  have hc := (abs_le.mp (form_bound (w := n - ray x) hm (ray_bound hx) hn)).1
  rw [sub_dotProduct] at ha
  rw [Matrix.mulVec_sub, dotProduct_sub] at hc
  have hd := ray_spatial hx hm
  unfold Strip.sq at hd
  have h : 1e-8 ≤ Strip.sq m n := by
    unfold Strip.sq
    karith [ha, hc, hd]
  have hl : Low 0 (1e-8 : K) := by zprice []
  exact hl.of_abs_le ((show |(1e-8 : K)| = _ from abs_of_pos (by positivity)).le.trans
    (h.trans (le_abs_self _)))

end

section
variable {m n : Radial.Mat}

theorem whole_pay (h : Wholesome 1e-7 m) : Price 0 m := by
  have h0 : Price 0 (1e-7 : K)⁻¹ := by zprice []
  exact fun i j => h0.of_abs_le ((h.size i j).trans (le_abs_self _))

theorem whole_det (h : Wholesome 1e-7 m) : Low 0 m.det := by
  have h0 : Low 0 (1e-7 : K) := by zprice []
  apply h0.of_abs_le
  rw [abs_of_pos (by positivity : (0 : K) < 1e-7)]
  exact le_trans (by karith [h.det]) (neg_le_abs m.det)

theorem tidy_of_whole {g : MetricSlice K} {w : ℝ} (hu : UniformZ w g)
    (h : ∀ x, Wholesome 1e-7 (g x)) (x : Point) :
    Tidy w x g :=
  ⟨hu.hol x, fun y _ => ⟨whole_pay (h y), whole_det (h y)⟩⟩

theorem balanced.self (hm : balanced m) (hs : m.IsSymm) : Wholesome 1e-7 m :=
  hm m hs (by rw [sub_self]; exact High.zero)

theorem balanced.near (hm : balanced m) (hd : High 0 (n - m)) : balanced n :=
  fun _ hs hx => hm _ hs (hx.sub_trans hd)

end

omit [Zoom] in
theorem by_gap {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {x z : A} {p : ℝ}
    (hz : Price p z) (h : Price p (x - z)) : Price p x := by
  simpa only [sub_add_cancel] using h.add hz

/-! ## Passing regularity -/

theorem Gentle.restrict {F F' : Face} {a a' : ℝ} {v : K} {g : MetricSlice K}
    (h : Gentle F a v g)
    (hp : atSlice (F'.pocket a') v ⊆ atSlice (F.pocket a) v)
    (ht : F.frame.T ≤ F'.frame.T) : Gentle F' a' v g where
  pay_d := (h.pay_d.subset hp).mono (neg_le_neg ht)
  pay_dd := (h.pay_dd.subset hp).mono (by gcongr)

section
variable [Request] [Design] [Forecast]

namespace Style
variable {y : Year} {F F' : Face} {a a' : ℝ} {G : Set Turn} {g : Sheet}
  (h : Style y G F a g)
include h

theorem whole (x : Pin) : Wholesome 1e-7 (g x) :=
  (h.coercive x).self (h.symm x)

theorem tidy (v : K) (x : Point) : Tidy y.sweepWidth x (slice g v) :=
  tidy_of_whole (slice_uniform h.width v) (fun _ => h.whole _) _

theorem fit {b : ℝ} (hb : y.sweepWidth ≤ b) : Fit b g where
  width := h.width.mono' hb
  symm := h.symm
  bound := fun x => whole_pay (h.whole x)
  det_neg x := (h.whole x).det.trans_lt (by karith)
  det_price x := ⟨by simpa only [mul_zero] using (whole_pay (h.whole x)).detZ,
                  whole_det (h.whole x)⟩

theorem restrict (hp : F'.pocket a' ⊆ F.pocket a)
    (hr : F'.probes a' ⊆ F.probes a) (ht : F.frame.T ≤ F'.frame.T) :
    Style y G F' a' g := { h with
  probe := h.probe.mono hr
  gentle := fun v => (h.gentle v).restrict (fun _ hx => hp hx) ht }

theorem mono (hF : F.OK) (ha' : a' ∈ levels) (ha : a ∈ levels) (hle : a' ≤ a) :
    Style y G F a' g :=
  h.restrict (pocket_mono hF ha' ha hle) (Face.probes_mono hF ha' ha hle) le_rfl

theorem near [Block] [Cal.ZoomTheory] [Pavilion] (hf : Fees y) (hT : 0 ≤ F.frame.T)
    {f : Sheet} (hd : Price y.sweepStart (f - g)) (hu : UniformZ y.sweepWidth f)
    (hs : symmetric f) (hi : Radial.invariant G f) (hp : On (F.probes a) f) :
    Style y G F a f := by
  have hc (x) := (h.coercive x).near (n := f x) ⟨_, hf.start_pos, hd x⟩
  refine ⟨hu, hs, hc, hi, hp, fun v => ?_⟩
  have hd' (x : Point) := (tidy_of_whole (slice_uniform hu v)
      (fun z => (hc _).self (hs _)) x).derivatives
    (h.tidy v x) hf.width_pos.le (p := y.sweepStart) (fun z _ => hd (v, z))
  constructor
  · intro x hx
    refine by_gap ((h.gentle v).pay_d x hx) ((hd' x).1.mono ?_)
    karith [hT, hf.start, hf.width_pos]
  · intro x hx
    refine by_gap ((h.gentle v).pay_dd x hx) ((hd' x).2.mono ?_)
    karith [hT, hf.start, hf.width_pos]

end Style

namespace Schedule.Based

variable [Block] {w : Schedule} {o : Agency} {base : Sheet}
  {F : Face} {a : ℝ} {G : Set Turn}

theorem stands (hb : w.Based o base) {g : Sheet}
    (h : Style w.y G F a g) (hd : Price w.y.sweepStart (g - base)) :
    o.Standing g where
  toFit := h.fit (by rw [hb.year]; exact (fees w.y).tol)
  close := by
    rw [hb.year]
    exact (hd.mono (fees w.y).radius).sub_trans hb.ward

theorem stands_base (hb : w.Based o base) (h : Style w.y G F a base) :
    o.Standing base :=
  hb.stands h (by rw [sub_self]; exact Price.zero)

end Schedule.Based

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep

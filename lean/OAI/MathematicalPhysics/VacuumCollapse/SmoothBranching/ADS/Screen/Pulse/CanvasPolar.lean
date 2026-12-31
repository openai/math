module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasBasin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPriceRules
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polar coordinates on the track

Radial geometry for the pencil and pulse solves. In particular, working
in either angular or laboratory coordinates gives the same through domains
and widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

public section
noncomputable section
section
open scoped KArith Ultra.Auction

open ZoomCalc Wave Wave.Lab

attribute [local price_def] relBall wallAngle

section
variable [Zoom] {p q : ℝ} {x y : K}

/-! ## Relative balls -/

lemma mem_relBall : y ∈ relBall p x ↔ High p ((y - x) / x) := Iff.rfl

lemma self_relBall : x ∈ relBall p x := by
  rw [mem_relBall, sub_self, zero_div]; exact .zero

lemma relBall_anti (h : p ≤ q) : relBall q x ⊆ relBall p x :=
  fun _ hy => (mem_relBall.mp hy).mono h

lemma relBall_eq_kBall (p : ℝ) (hx : ExactPrice q x) :
    relBall p x = kBall (p + q) x :=
  Set.ext fun _ => by rw [mem_relBall, kBall_eq_disc]; zprice [hx]

lemma relBall_eq (hp : 0 ≤ p) (hx : x ≠ 0) (h : y ∈ relBall p x) :
    relBall p y = relBall p x := by
  obtain ⟨q, hq⟩ := exists_exact hx
  have hy : ExactPrice q y := by zprice [hp, hq, mem_relBall.mp h]
  rw [relBall_eq_kBall _ hq] at h
  rw [relBall_eq_kBall _ hq, relBall_eq_kBall _ hy, kBall_eq h]

lemma pos_of_relBall (hp : 0 ≤ p) (hx : 0 < x) (h : y ∈ relBall p x) :
    0 < y := by zprice +sign [hp, hx, mem_relBall.mp h]

lemma relBall_mul (z : K) (hz : z ≠ 0) :
    z * y ∈ relBall p (z * x) ↔ y ∈ relBall p x := by
  rw [mem_relBall, mem_relBall, ← mul_sub, mul_div_mul_left _ _ hz]

/-! ## Inequalities through a halo -/

/-- Comparison allowing the points to lie in one width-ball. -/
@[expose] def HaloLE (p : ℝ) (x y : K) : Prop :=
  x ≤ y ∨ High p (y - x)

namespace HaloLE

variable {z : K}

lemma le (h : x ≤ y) : HaloLE p x y := Or.inl h
lemma ball (h : y ∈ kBall p x) : HaloLE p x y := Or.inr h
lemma ball' (h : x ∈ kBall p y) : HaloLE p x y := ball (kBall_symm h)

lemma mono (h : HaloLE p x y) (e : q ≤ p) : HaloLE q x y :=
  h.imp id fun a => a.mono e

lemma trans (h : HaloLE p x y) (h' : HaloLE p y z) : HaloLE p x z := by
  unfold HaloLE at *
  zprice +sign [h, h', sub_add_sub_cancel z y x]

lemma pos (h : HaloLE p x y) (hx : 0 < x) (hx' : Low p x) : 0 < y := by
  unfold HaloLE at *
  zprice +sign [h, hx, hx']

lemma low (h : HaloLE p x y) (hx : 0 < x) (hx' : Low q x) (e : q ≤ p) : Low q y := by
  unfold HaloLE at *
  zprice +sign [h, hx, hx', e]

lemma price (h : HaloLE p x y) (hx : 0 ≤ x) (hy : Price q y) (e : q ≤ p) : Price q x := by
  unfold HaloLE at *
  zprice +sign [h, hx, hy, e]

lemma upper_iff : HaloLE p x y ↔ x ≤ y ∨ x ∈ kBall p y :=
  or_congr Iff.rfl ⟨fun h => kBall_symm h, kBall_symm⟩

lemma lower_rel_iff (hx : ExactPrice q x) :
    HaloLE (p + q) x y ↔ x ≤ y ∨ y ∈ relBall p x := by
  rw [relBall_eq_kBall p hx]; rfl

lemma upper_rel_iff (hy : ExactPrice q y) :
    HaloLE (p + q) x y ↔ x ≤ y ∨ x ∈ relBall p y := by
  rw [relBall_eq_kBall p hy, upper_iff]

/-- Relax the right point in a relative ball. -/
lemma move (h : HaloLE p x y) (hq : 0 ≤ q) (hx : Price (p - q) x)
    (hy : y ≠ 0) (hz : z ∈ relBall q y) : HaloLE p x z := by
  unfold HaloLE at *
  zprice +sign [h, hq, hx, hy, mem_relBall.mp hz, sub_add_sub_cancel z y x]

lemma move' (h : HaloLE p y x) (hq : 0 ≤ q) (hx : Price (p - q) x)
    (hy : y ≠ 0) (hz : z ∈ relBall q y) : HaloLE p z x := by
  unfold HaloLE at *
  zprice +sign [h, hq, hx, hy, mem_relBall.mp hz, sub_add_sub_cancel x y z]

lemma mul_left_iff {r : K} (hr : 0 < r) (hr' : ExactPrice q r) :
    HaloLE p (r * x) (r * y) ↔ HaloLE (p - q) x y := by
  simp only [HaloLE, mul_le_mul_iff_right₀ hr, ← mul_sub]
  exact or_congr Iff.rfl (by zprice [hr'])

end HaloLE

/-- Interval with two independent endpoint halos. -/
@[expose] def ribbon (p q : ℝ) (x y : K) : Set K :=
  {z | HaloLE p x z ∧ HaloLE q z y}

lemma ribbon_ord : (ribbon p q x y).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans (.le hz.1), (HaloLE.le hz.2).trans hy.2⟩⟩

lemma ribbon_stay {z : K} (h : z ∈ ribbon p q x y) {r : ℝ}
    (hp : p ≤ r) (hq : q ≤ r) : kBall r z ⊆ ribbon p q x y :=
  fun _ hz => ⟨h.1.trans (.ball (kBall_anti hp hz)), (HaloLE.ball' (kBall_anti hq hz)).trans h.2⟩

lemma icc_ribbon : Set.Icc x y ⊆ ribbon p q x y :=
  fun _ hx => ⟨.le hx.1, .le hx.2⟩

lemma thick_icc (p : ℝ) (h : x ≤ y) : kThick p (Set.Icc x y) = ribbon p p x y := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, h', hz⟩
    exact ribbon_stay (icc_ribbon h') le_rfl le_rfl hz
  · rintro z ⟨ha, hb⟩
    rcases ha with h₁ | h₁
    · rcases hb with h₂ | h₂
      · exact subset_kThick ⟨h₁, h₂⟩
      · exact ⟨_, ⟨h, le_rfl⟩, kBall_symm h₂⟩
    · exact ⟨_, ⟨le_rfl, h⟩, h₁⟩

/-! ## The sector -/

/-- The width-0 halo of the radial angle interval. -/
@[expose] def sector : Set K := track 0

lemma pi_bounds : 3.14 < K.pi ∧ K.pi < 3.15 := by
  have h := And.intro (K.real_strictMono Real.pi_gt_d2) (K.real_strictMono Real.pi_lt_d2)
  norm_num only [map_div₀, map_ofNat] at h ⊢
  exact h

lemma wallAngle_bounds : 1.57 < wallAngle ∧ wallAngle < 1.58 := by
  unfold wallAngle
  constructor <;> karith [pi_bounds]

lemma wallAngle_pos : 0 < wallAngle := half_pos K.pi_pos
lemma exactPrice_wallAngle : ExactPrice 0 wallAngle := by zprice []

lemma track_eq (p : ℝ) : track p = ribbon p p 0 wallAngle :=
  thick_icc p wallAngle_pos.le

lemma track_ord : (track p).OrdConnected :=
  track_eq p ▸ ribbon_ord

lemma track_zero : 0 ∈ track p := subset_kThick ⟨le_rfl, wallAngle_pos.le⟩
lemma track_wall : wallAngle ∈ track p := subset_kThick ⟨wallAngle_pos.le, le_rfl⟩

lemma track_sector (hp : 0 ≤ p) : track p ⊆ sector := kThick_anti hp

lemma track_stay (hx : x ∈ track p) : kBall p x ⊆ track p := by
  rw [track_eq] at *
  exact ribbon_stay hx le_rfl le_rfl

lemma sector_zero : 0 ∈ sector := track_zero
lemma sector_wall : wallAngle ∈ sector := track_wall

lemma sector_stay (hx : x ∈ sector) : kBall 0 x ⊆ sector := track_stay hx

lemma sector_price (hx : x ∈ sector) : Price 0 x := by
  obtain ⟨z, ⟨h₀, h₁⟩, h : High 0 (x - z)⟩ := hx
  zprice +sign [h₀, h₁, h]

lemma sector_abs (hx : x ∈ sector) : |x| ≤ 2 := by
  obtain ⟨z, ⟨h₀, h₁⟩, h : High 0 (x - z)⟩ := hx
  have h' := h.abs_lt (b := 1 / 4) (by zprice [])
  rw [abs_of_pos (by karith : (0 : K) < 1 / 4), abs_lt] at h'
  exact abs_le.mpr ⟨by karith [h₀, h'], by karith [h₁, h', wallAngle_bounds]⟩

lemma sector_rel (hx : x ∈ sector) (hx0 : x ≠ 0) (hp : 0 ≤ p) :
    relBall p x ⊆ sector := by
  intro y hy
  apply sector_stay hx
  change High 0 _
  zprice [hp, hx0, sector_price hx, mem_relBall.mp hy]

lemma sector_depth (hx : x ∈ sector) : depth x ∈ sector := by
  obtain ⟨z, ⟨h₀, h₁⟩, h : High 0 (x - z)⟩ := hx
  refine ⟨wallAngle - z, ⟨by karith [h₁], by karith [h₀]⟩, ?_⟩
  change High 0 (depth x - _)
  unfold depth
  rw [show wallAngle - x - (wallAngle - z) = -(x - z) by karith]
  exact h.neg

lemma sector_cos (hx : x ∈ sector) : (1 : K) / 2 ≤ K.cos (x / 2) := by
  have h := (abs_le.mp (K.abs_one_sub_cos_le (x / 2))).2
  obtain ⟨h₀, h₁⟩ := abs_le.mp (sector_abs hx)
  karith [h, h₀ * h₁]

lemma sector_cos_pos (hx : x ∈ sector) : 0 < K.cos (x / 2) := by
  karith [sector_cos hx]

lemma sector_exact_cos (hx : x ∈ sector) : ExactPrice 0 (K.cos (x / 2)) := by
  zprice +sign [sector_cos hx]

lemma sector_price_sin (hx : x ∈ sector) :
    Price p (K.sin x) ↔ Price p x := by
  refine ⟨fun h => ?_, fun h => h.sin_of⟩
  have h' : Price p (K.sin (x / 2)) := by
    rw [show x = 2 * (x / 2) by karith, K.sin_two_mul] at h
    zprice [h, sector_exact_cos hx]
  have hu : |x / 2| ≤ K.pi / 2 := abs_le.mpr (by
    constructor <;> karith [abs_le.mp (sector_abs hx), pi_bounds])
  zprice [h'.of_sin hu]

lemma sector_price_cos (hx : x ∈ sector) :
    Price p (K.cos x) ↔ Price p (depth x) := by
  rw [← sector_price_sin (sector_depth hx)]
  rw [depth, wallAngle, K.sin_pi_div_two_sub]

lemma sector_val_sin (hx : x ∈ sector) : valZ (K.sin x) = valZ x :=
  valZ_eq_valZ.mpr fun _ => sector_price_sin hx

lemma sector_val_cos (hx : x ∈ sector) : valZ (K.cos x) = valZ (depth x) :=
  valZ_eq_valZ.mpr fun _ => sector_price_cos hx

/-! ## Radius and angle -/

lemma rho_angle (x : K) : rho (angle x) = x := by
  rw [rho, angle, mul_div_cancel_left₀ _ (two_ne_zero), K.tan_arctan]
  karith

lemma angle_rho (hx : x ∈ sector) : angle (rho x) = x := by
  rw [angle, rho, mul_div_cancel_left₀ _ (two_ne_zero), K.arctan_tan]
  · karith
  · rw [abs_lt]
    constructor <;> karith [abs_le.mp (sector_abs hx), pi_bounds]

lemma angle_zero : angle 0 = 0 := by rw [angle, zero_div, K.arctan_zero, mul_zero]

lemma angle_two : angle 2 = wallAngle := by
  rw [angle, div_self two_ne_zero, K.arctan_one, wallAngle]
  karith

lemma rho_zero : rho 0 = 0 := by simpa only [angle_zero] using rho_angle 0

lemma rho_wall : rho wallAngle = 2 := by rw [← angle_two, rho_angle]

lemma angle_strictMono : StrictMono angle :=
  fun _ _ h => mul_lt_mul_of_pos_left
    (K.arctan_strictMono ((div_lt_div_iff_of_pos_right zero_lt_two).mpr h)) zero_lt_two

lemma angle_le (hy : y ∈ sector) : angle x ≤ y ↔ x ≤ rho y := by
  simpa only [angle_rho hy] using angle_strictMono.le_iff_le (a := x) (b := rho y)

lemma le_angle (hx : x ∈ sector) : x ≤ angle y ↔ rho x ≤ y := by
  simpa only [angle_rho hx] using angle_strictMono.le_iff_le (a := rho x) (b := y)

lemma rho_le (hx : x ∈ sector) (hy : y ∈ sector) : rho x ≤ rho y ↔ x ≤ y := by
  rw [← angle_le hy, angle_rho hx]

lemma rho_pos (hx : x ∈ sector) : 0 < rho x ↔ 0 < x := by
  simpa only [rho_zero, not_le] using not_congr (rho_le hx sector_zero)

lemma val_angle_sub (x y : K) : valZ (x - y) ≤ valZ (angle x - angle y) := by
  rw [angle, angle, ← mul_sub]
  refine valZ_le_valZ.mpr fun p h => ?_
  have h' : Price p (x / 2 - y / 2) := by rw [← sub_div]; zprice [h]
  zprice [h'.arctan_sub]

lemma val_angle (x : K) : valZ x ≤ valZ (angle x) := by
  simpa only [angle_zero, sub_zero] using val_angle_sub x 0

lemma val_rho_sub (hx : x ∈ sector) (hy : y ∈ sector) :
    valZ (rho x - rho y) = valZ (x - y) := by
  refine le_antisymm ?_ (valZ_le_valZ.mpr fun p h => ?_)
  · simpa only [angle_rho hx, angle_rho hy] using val_angle_sub (rho x) (rho y)
  rw [rho, rho, ← mul_sub, div_sub_div _ _ (sector_cos_pos hx).ne' (sector_cos_pos hy).ne']
  rw [← K.sin_sub, ← sub_div]
  have h' : Price p ((x - y) / 2) := by zprice [h]
  zprice [h'.sin_of, sector_exact_cos hx, sector_exact_cos hy]

lemma val_rho (hx : x ∈ sector) : valZ (rho x) = valZ x := by
  simpa only [rho_zero, sub_zero] using val_rho_sub hx sector_zero

lemma rho_rel (hx : x ∈ sector) (hy : y ∈ sector) :
    rho y ∈ relBall p (rho x) ↔ y ∈ relBall p x := by
  simp only [mem_relBall]
  zprice [val_rho_sub hy hx, val_rho hx]

lemma halo_rho (hx : x ∈ sector) (hy : y ∈ sector) :
    HaloLE p (rho x) (rho y) ↔ HaloLE p x y := by
  exact or_congr (rho_le hx hy) (by zprice [val_rho_sub hy hx])

lemma angle_ball (hp : 0 ≤ p) (hx : x ∈ sector) :
    angle y ∈ kBall p x ↔ y ∈ kBall p (rho x) := by
  change High .. ↔ High ..
  constructor
  · intro h
    have hy : angle y ∈ sector := sector_stay hx (h.mono hp)
    have e := val_rho_sub hy hx
    rw [rho_angle] at e
    zprice [h, e]
  · intro h
    have e := val_angle_sub y (rho x)
    rw [angle_rho hx] at e
    zprice [h, e]

lemma haloLE_angle (hp : 0 ≤ p) (hx : x ∈ sector) :
    HaloLE p x (angle y) ↔ HaloLE p (rho x) y :=
  or_congr (le_angle hx) (angle_ball hp hx)

lemma angle_haloLE (hp : 0 ≤ p) (hy : y ∈ sector) :
    HaloLE p (angle x) y ↔ HaloLE p x (rho y) := by
  simp only [HaloLE.upper_iff, angle_le hy, angle_ball hp hy]

lemma one_add_cos_half (x : K) :
    1 + K.cos x = 2 * K.cos (x / 2) ^ 2 := by
  have h := K.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by karith] at h
  karith [h, K.sin_sq_add_cos_sq (x / 2)]

lemma one_add_cos_pos (hx : x ∈ sector) : 0 < 1 + K.cos x :=
  one_add_cos_half x ▸ mul_pos zero_lt_two (pow_pos (sector_cos_pos hx) _)

lemma sector_exact_factor (hx : x ∈ sector) : ExactPrice 0 (1 + K.cos x) := by
  rw [one_add_cos_half]
  zprice [sector_exact_cos hx]

lemma sin_eq (hx : x ∈ sector) :
    K.sin x = rho x * ((1 + K.cos x) / 2) := by
  have h := K.sin_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by karith] at h
  rw [one_add_cos_half, rho, h]
  karith [div_mul_cancel₀ (K.sin (x / 2)) (sector_cos_pos hx).ne' * K.cos (x / 2)]

lemma rho_half_eq (hx : x ∈ sector) :
    rho x / 2 = K.sin x / (1 + K.cos x) :=
  (eq_div_iff (one_add_cos_pos hx).ne').mpr (by karith [sin_eq hx])

lemma factor_eq (hx : x ∈ sector) :
    1 + K.cos x = 2 / (1 + (rho x / 2) ^ 2) := by
  rw [eq_div_iff (by positivity), rho_half_eq hx]
  field_simp [(one_add_cos_pos hx).ne']
  karith [K.sin_sq_add_cos_sq x]

lemma lifts_angle : Lifts angle :=
  .mul (.const _) (LiftsOn.id.div (.const _) (fun _ _ => two_ne_zero)).arctan

lemma lifts_rho : LiftsOn rho sector :=
  let h : LiftsOn (fun x : K => x / 2) sector :=
    LiftsOn.id.div (.const _) fun _ _ => two_ne_zero
  .mul (.const _) (h.sin.div h.cos fun _ hx => (sector_cos_pos hx).ne')

section
variable [ArcTheory] [ElemTheory]

lemma hol_rho : Hol rho sector := by
  intro f hf hm
  have h : Arc (fun t => f t / 2) := by
    simp only [div_eq_mul_inv]
    exact hf.mul (.const _)
  have h₀ := hm zero_mem_delta
  have hp : ∀ t ∈ delta, Price 0 (f t / 2 - f 0 / 2) :=
    fun _ ht => by zprice [sector_price (hm ht), sector_price h₀]
  exact .mul (.const _) ((h.sin hp).div (h.cos hp)
    (fun _ ht => (sector_exact_cos (hm ht)).price) (sector_exact_cos h₀).low)

lemma regular_rho : RegularZ 0 rho sector where
  lifts := lifts_rho.mono (fun _ ⟨_, hx, hy⟩ => sector_stay hx hy)
  hol _ hx := hol_rho.mono (sector_stay hx)

lemma hol_angle (x : K) : Hol angle (kBall 0 x) := by
  intro f hf hm
  have h : Arc (fun t => f t / 2) := by
    simp only [div_eq_mul_inv]
    exact hf.mul (.const _)
  refine .mul (.const _) (hol_arctan (x / 2) h (fun t ht => ?_))
  change High 0 (f t / 2 - x / 2)
  rw [← sub_div]
  zprice [show High 0 (f t - x) from hm ht]

lemma regular_angle : RegularZ 0 angle Set.univ :=
  ⟨lifts_angle.restrict _, fun x _ => hol_angle x⟩

omit [ArcTheory] [ElemTheory] in
private lemma dif_half (x v : K) : HasDifZ (fun t => t / 2) x v (v / 2) := by
  simp only [div_eq_mul_inv]
  simpa only [mul_zero, add_zero] using
    (HasDifZ.id (x := x) (v := v)).mul (.const (2 : K)⁻¹)

omit [ArcTheory] [ElemTheory] in
private lemma dif_eq {f : K → K} {v a b : K} (h : HasDifZ f x v a) (e : a = b) :
    HasDifZ f x v b := e ▸ h

lemma hasDifZ_angle (x v : K) :
    HasDifZ angle x v (v / (1 + (x / 2) ^ 2)) := by
  refine dif_eq ((HasDifZ.const (2 : K)).mul (dif_half x v).arctan) ?_
  karith

omit [ArcTheory] in
lemma hasDifZ_rho (hx : x ∈ sector) (v : K) :
    HasDifZ rho x v (v * (1 + (rho x / 2) ^ 2)) := by
  have h := dif_half x v
  have hx' := (sector_cos_pos hx).ne'
  refine dif_eq ((HasDifZ.const (2 : K)).mul (h.sin.div h.cos hx')) ?_
  simp only [zero_mul, zero_add, rho]
  field_simp
  karith

end

/-! ## Lab polar coordinates -/

lemma pt_time (t x : K) (n : KS2) : pt t x n 0 = t := rfl
lemma pt_space (t x : K) (n : KS2) :
    space (pt t x n) = (rho x / 2) • n.1 := ksp_ktx _ _

lemma krad_pt (t : K) (n : KS2) (hx : x ∈ sector) (hx0 : 0 < x) :
    krad (space (pt t x n)) = rho x / 2 := by
  rw [pt_space, krad_smul, abs_of_pos (half_pos ((rho_pos hx).mpr hx0)),
    KSph.krad_val, mul_one]

lemma rhoAt_pt (t : K) (n : KS2) (hx : x ∈ sector) (hx0 : 0 < x) :
    rhoAt (pt t x n) = rho x := by rw [rhoAt, krad_pt t n hx hx0]; karith

lemma angleAt_pt (t : K) (n : KS2) (hx : x ∈ sector) (hx0 : 0 < x) :
    angleAt (pt t x n) = x := by rw [angleAt, rhoAt_pt t n hx hx0, angle_rho hx]

lemma dirAt_pt (t : K) (n : KS2) (hx : x ∈ sector) (hx0 : 0 < x) :
    dirAt (pt t x n) = n := by
  apply Subtype.ext
  have h := KSph.krad_smul_toSph (space (pt t x n))
  change _ • (dirAt _).1 = _ at h
  rw [krad_pt t n hx hx0, pt_space] at h
  exact smul_right_injective _ (half_pos ((rho_pos hx).mpr hx0)).ne' h

lemma rho_angleAt (u : KV 4) : rho (angleAt u) = rhoAt u := rho_angle _

lemma pt_at_time (t : K) (u : KV 4) :
    pt t (angleAt u) (dirAt u) = ktx t (space u) := by
  rw [pt, rho_angleAt, rhoAt, mul_div_cancel_left₀ _ two_ne_zero,
    dirAt, KSph.krad_smul_toSph]

lemma pt_at (u : KV 4) : pt (u 0) (angleAt u) (dirAt u) = u := by
  rw [pt_at_time]
  exact ktx_ksp _

lemma factor_pt (t : K) (n : KS2) (hx : x ∈ sector) :
    KSph.factor (space (pt t x n)) = 1 + K.cos x := by
  rw [KSph.factor, ← krad_sq, pt_space, krad_smul, KSph.krad_val, mul_one,
      sq_abs, factor_eq hx]

lemma kZ_pt (t : K) (n : KS2) (hx : x ∈ sector) : kZ (pt t x n) = K.cos x := by
  rw [kZ, factor_pt t n hx]; karith

lemma lifts_space : Lifts (space : KV 4 → KV 3) :=
  ⟨fun u => sp u, fun _ _ _ h => h.ksp⟩

lemma lifts_ktx (n : ℕ) : Lifts (Function.uncurry (ktx (n := n))) :=
  ⟨fun u => tx u.1 u.2, fun _ _ _ h => h.fst.ktx h.snd⟩

lemma lifts_rhoAt : Lifts rhoAt :=
  .mul (.const _) ⟨fun u => rad (sp u), fun _ _ _ h => h.ksp.krad⟩

lemma lifts_angleAt : Lifts angleAt :=
  lifts_angle.comp lifts_rhoAt fun _ _ => trivial

lemma lifts_dirAt : LiftsOn dirAt {u | space u ≠ 0} :=
  liftsOn_toSph.comp (lifts_space.restrict _) fun _ h => h

lemma lifts_pt : LiftsOn (fun z => pt z.1 z.2.1 z.2.2)
    (Set.univ ×ˢ sector ×ˢ Set.univ) :=
  (lifts_ktx 3).comp (.pair LiftsOn.id.fst
    (((lifts_rho.comp LiftsOn.id.snd.fst (fun _ h => h.2.1)).div
      (.const _) (fun _ _ => two_ne_zero)).smul LiftsOn.id.snd.snd.ksph_val))
    (fun _ _ => trivial)

lemma hol_pt [ArcTheory] [ElemTheory] : Hol (fun z => pt z.1 z.2.1 z.2.2)
    (Set.univ ×ˢ sector ×ˢ Set.univ) := by
  intro z h hm
  exact h.fst.ktx ((show Arc (fun t => rho _ / 2) from by
    simp only [div_eq_mul_inv]
    exact (hol_rho h.snd.fst (fun _ ht => (hm ht).2.1)).mul (.const _)
    ).smul h.snd.snd.ksph_val)

lemma exactPrice_rhoAt {u : KV 4} :
    ExactPrice p (rhoAt u) ↔ ExactPrice p (space u) := by
  rw [rhoAt, ← exactPrice_krad_iff]
  zprice []

section
variable [KmanTheory]

lemma hol_rhoAt (p : ℝ) : Hol rhoAt {u | ExactPrice p (rhoAt u)} :=
  fun _ h hm => .mul (.const _) (h.ksp.krad fun _ ht => exactPrice_rhoAt.mp (hm ht))

lemma hol_dirAt (p : ℝ) : Hol dirAt {u | ExactPrice p (rhoAt u)} :=
  fun _ h hm => h.ksp.toSph fun _ ht => exactPrice_rhoAt.mp (hm ht)

lemma hol_angleAt [ArcTheory] [ElemTheory] (p : ℝ) :
    Hol angleAt {u | ExactPrice p (rhoAt u)} := by
  intro f h hm
  have ha : Arc (fun t => rhoAt (f t) / 2) := by
    simp only [div_eq_mul_inv]
    exact (hol_rhoAt p h hm).mul (.const _)
  have hp : ∀ t ∈ delta, ExactPrice p (rhoAt (f t) / 2) :=
    fun t ht => by zprice [show ExactPrice p (rhoAt (f t)) from hm ht]
  exact .mul (.const _) (ha.arctan_width (.inr (hp _ zero_mem_delta).low)
    (fun _ ht => (hp _ ht).price.sub (hp _ zero_mem_delta).price))

end

lemma val_rhoAt_sub (u v : KV 4) :
    valZ (u - v) ≤ valZ (rhoAt u - rhoAt v) := by
  refine valZ_le_valZ.mpr fun p h => ?_
  have h' : Price p (space u - space v) := h.ksp
  rw [rhoAt, rhoAt, ← mul_sub]
  zprice [h'.krad_sub]

lemma val_angleAt_sub (u v : KV 4) :
    valZ (u - v) ≤ valZ (angleAt u - angleAt v) :=
  (val_rhoAt_sub u v).trans (val_angle_sub _ _)

lemma val_dirAt_sub (u v : KV 4) :
    valZ (u - v) ≤ valZ (rhoAt v) + valZ ((dirAt u).1 - (dirAt v).1) := by
  have id : krad (space v) • ((dirAt u).1 - (dirAt v).1) =
      (space u - space v) - (krad (space u) - krad (space v)) • (dirAt u).1 := by
    rw [dirAt, dirAt, smul_sub, sub_smul, KSph.krad_smul_toSph, KSph.krad_smul_toSph]
    abel
  have h : valZ (u - v) ≤ valZ (krad (space v) • ((dirAt u).1 - (dirAt v).1)) := by
    rw [id]
    refine valZ_le_valZ.mpr fun p h => ?_
    have h' : Price p (space u - space v) := h.ksp
    exact h'.sub (by zprice [h'.krad_sub, KSph.exactPrice_val (dirAt u)])
  rw [valZ_smul] at h
  rw [show valZ (rhoAt v) = valZ (krad (space v)) by rw [rhoAt]; zprice []]
  exact h

end

variable [Request] [Design] [Block] {p q w r : ℝ} {x y R : K}

attribute [local price_def] burner pitch

/-! ## Body units -/

lemma massUnit_pos : 0 < massUnit := mon_pos _

lemma rho_bodyAngle (R : K) : rho (bodyAngle R) = massUnit * R := rho_angle _

lemma bodyR_bodyAngle (R : K) : bodyR (bodyAngle R) = R :=
  (div_eq_iff massUnit_pos.ne').mpr (by rw [rho_bodyAngle, mul_comm])

lemma bodyAngle_bodyR (hx : x ∈ sector) : bodyAngle (bodyR x) = x := by
  rw [bodyAngle, bodyR, mul_div_cancel₀ _ massUnit_pos.ne', angle_rho hx]

lemma bodyAngle_strictMono : StrictMono bodyAngle :=
  fun _ _ h => angle_strictMono (mul_lt_mul_of_pos_left h massUnit_pos)

lemma bodyAngle_zero : bodyAngle 0 = 0 := by rw [bodyAngle, mul_zero, angle_zero]

lemma bodyAngle_pos : 0 < bodyAngle R ↔ 0 < R := by
  simpa only [bodyAngle_zero] using bodyAngle_strictMono.lt_iff_lt (a := 0) (b := R)

lemma bodyAngle_le (hx : x ∈ sector) : bodyAngle R ≤ x ↔ R ≤ bodyR x := by
  rw [← bodyAngle_strictMono.le_iff_le (a := R), bodyAngle_bodyR hx]

lemma le_bodyAngle (hx : x ∈ sector) : x ≤ bodyAngle R ↔ bodyR x ≤ R := by
  rw [← bodyAngle_strictMono.le_iff_le (b := R), bodyAngle_bodyR hx]

lemma bodyR_rel (hx : x ∈ sector) (hy : y ∈ sector) :
    bodyR y ∈ relBall p (bodyR x) ↔ y ∈ relBall p x := by
  simpa only [bodyR, div_eq_inv_mul, relBall_mul _ (inv_ne_zero massUnit_pos.ne')]
    using rho_rel (p := p) hx hy

lemma val_bodyR (hx : x ∈ sector) :
    valZ (bodyR x) = valZ x - ↑(s 800 : ℝ) := by
  unfold bodyR
  zprice [val_rho hx]

lemma halo_bodyR (hx : x ∈ sector) (hy : y ∈ sector) :
    HaloLE p x y ↔ HaloLE (p - s 800) (bodyR x) (bodyR y) := by
  rw [← halo_rho hx hy, ← HaloLE.mul_left_iff massUnit_pos
    (show ExactPrice (s 800) massUnit by zprice [])]
  rw [bodyR, bodyR, mul_div_cancel₀ _ massUnit_pos.ne', mul_div_cancel₀ _ massUnit_pos.ne']

lemma bodyAngle_sector (h : High 0 (massUnit * R)) : bodyAngle R ∈ sector :=
  sector_stay sector_zero (show High 0 (angle (massUnit * R) - 0) by
    rw [sub_zero]
    zprice [h, val_angle (massUnit * R)])

/-! ## The full angle domain -/

/-- Within the sector, away from the singular region in body units. -/
structure Afloat (x : K) : Prop where
  sector : x ∈ sector
  safe : 5 / 2 < bodyR x

namespace Afloat

lemma rho_pos (h : Afloat x) : 0 < rho x := by
  have : 0 < bodyR x := by karith [h.safe]
  exact (div_pos_iff_of_pos_right massUnit_pos).mp this

lemma pos (h : Afloat x) : 0 < x := (Pulse.rho_pos h.sector).mp h.rho_pos

lemma price (h : Afloat x) : Price 0 x := sector_price h.sector

lemma low (h : Afloat x) : Low (s 800) x := by
  zprice +sign [val_bodyR h.sector, h.safe]

lemma sin_pos (h : Afloat x) : 0 < K.sin x :=
  sin_eq h.sector ▸ mul_pos h.rho_pos (half_pos (one_add_cos_pos h.sector))

end Afloat

lemma sector_gate : bodyAngle 3 ∈ sector :=
  bodyAngle_sector (by zprice [])

lemma exact_gate : ExactPrice (s 800) (bodyAngle 3) := by
  have h := val_bodyR sector_gate
  rw [bodyR_bodyAngle] at h
  zprice [h]

lemma gate_pos : 0 < bodyAngle 3 := bodyAngle_pos.mpr (by karith)

lemma gate_lt : bodyAngle 3 < wallAngle := by
  zprice +sign [exact_gate, exactPrice_wallAngle, wallAngle_pos]

lemma mem_voyage :
    x ∈ voyage w r ↔
      HaloLE (w + s 800) (bodyAngle 3) x ∧ HaloLE r x wallAngle :=
  and_congr (HaloLE.lower_rel_iff exact_gate).symm HaloLE.upper_iff.symm

lemma voyage_eq : voyage w r = ribbon (w + s 800) r (bodyAngle 3) wallAngle :=
  Set.ext fun _ => mem_voyage

lemma voyage_ord : (voyage w r).OrdConnected := voyage_eq ▸ ribbon_ord

lemma voyage_track (hw : 0 ≤ w) : voyage w r ⊆ track r := by
  intro x hx
  obtain ⟨lo, hi⟩ := mem_voyage.mp hx
  rw [track_eq]
  have h := lo.pos gate_pos (by zprice [hw, exact_gate])
  exact ⟨.le h.le, hi⟩

lemma voyage_afloat (hw : 0 ≤ w) (hr : 0 ≤ r) (hx : x ∈ voyage w r) : Afloat x := by
  have hs := track_sector hr (voyage_track hw hx)
  have h := (halo_bodyR sector_gate hs).mp (mem_voyage.mp hx).1
  rw [bodyR_bodyAngle] at h
  refine ⟨hs, ?_⟩
  rcases h with h | h
  · karith [h]
  · have ha := h.abs_lt (b := 1 / 2) (by zprice [hw])
    rw [abs_of_pos (by karith : (0 : K) < 1 / 2)] at ha
    karith [(abs_lt.mp ha).1]

lemma voyage_stay (hx : x ∈ voyage w r) :
    kBall (max (w + s 800) r) x ⊆ voyage w r := by
  rw [voyage_eq] at *
  exact ribbon_stay hx (le_max_left ..) (le_max_right ..)

lemma voyage_stay_rel (hw : 0 ≤ w) (hx : x ∈ voyage w r)
    (hl : y ∈ relBall w x) (hu : y ∈ kBall r x) :
    y ∈ voyage w r := by
  obtain ⟨lo, hi⟩ := mem_voyage.mp hx
  exact mem_voyage.mpr
    ⟨lo.move hw (by zprice [exact_gate])
      (lo.pos gate_pos (by zprice [exact_gate, hw])).ne' hl, (HaloLE.ball' hu).trans hi⟩

lemma voyage_anti {w' r' : ℝ} (hw : w' ≤ w) (hr : r' ≤ r) :
    voyage w r ⊆ voyage w' r' := by
  intro x hx
  obtain ⟨lo, hi⟩ := mem_voyage.mp hx
  exact mem_voyage.mpr ⟨lo.mono (by karith [hw]), hi.mono hr⟩

lemma mem_sea {u : KV 4} :
    u ∈ sea w r ↔
      HaloLE (w + s 800) (massUnit * 3) (rhoAt u) ∧ HaloLE r (rhoAt u) 2 := by
  have half (p : ℝ) (x y : K) :
      HaloLE p x y ↔ HaloLE p (1 / 2 * x) (1 / 2 * y) := by
    rw [HaloLE.mul_left_iff (by karith)
      (show ExactPrice 0 (1 / 2 : K) by zprice []), sub_zero]
  rw [half (w + s 800), half r, rhoAt, ← mul_assoc (1 / 2) 2, show (1 / 2 : K) * 2 = 1 by karith,
    one_mul, show 1 / 2 * (massUnit * 3) = 3 / 2 * massUnit by karith]
  exact and_congr (HaloLE.lower_rel_iff (by zprice [])).symm HaloLE.upper_iff.symm

lemma angleAt_mem_voyage (hw : 0 ≤ w) (hr : 0 ≤ r) {u : KV 4} :
    angleAt u ∈ voyage w r ↔ u ∈ sea w r := by
  rw [mem_voyage, angleAt, haloLE_angle (by price [hw]) sector_gate,
      angle_haloLE hr sector_wall, rho_bodyAngle, rho_wall, mem_sea]

lemma pt_mem_sea_iff (hw : 0 ≤ w) (hr : 0 ≤ r) (ha : Afloat x) (t : K) (n : KS2) :
    pt t x n ∈ sea w r ↔ x ∈ voyage w r := by
  rw [← angleAt_mem_voyage hw hr, angleAt_pt t n ha.sector ha.pos]

lemma pt_mem_sea (hw : 0 ≤ w) (hr : 0 ≤ r) (hx : x ∈ voyage w r) (t : K) (n : KS2) :
    pt t x n ∈ sea w r := (pt_mem_sea_iff hw hr (voyage_afloat hw hr hx) t n).mpr hx

lemma sea_stay (hw : 0 ≤ w) (hr : 0 ≤ r) {u : KV 4} (hu : u ∈ sea w r) :
    kBall (max (w + s 800) r) u ⊆ sea w r := by
  intro v hv
  rw [← angleAt_mem_voyage hw hr] at hu ⊢
  apply voyage_stay hu
  change High _ _
  zprice [show High (max (w + s 800) r) (v - u) from hv, val_angleAt_sub v u]

lemma sea_space_ne {u : KV 4} (hw : 0 ≤ w) (hu : u ∈ sea w r) : space u ≠ 0 := by
  have p := (mem_sea.mp hu).1.pos (mul_pos massUnit_pos (by karith)) (by zprice [hw])
  exact krad_pos_iff.mp (pos_of_mul_pos_right p (by karith))

lemma sea_anti {w' r' : ℝ} (hw : w' ≤ w) (hr : r' ≤ r) :
    sea w r ⊆ sea w' r' := by
  intro u hu
  obtain ⟨lo, hi⟩ := mem_sea.mp hu
  exact mem_sea.mpr ⟨lo.mono (by karith [hw]), hi.mono hr⟩

lemma angleAt_mem_Icc (u : KV 4) (R : K) :
    angleAt u ∈ Set.Icc (bodyAngle R) wallAngle ↔ u ∈ shell (massUnit * R / 2) 1 := by
  rw [angleAt, bodyAngle, Set.mem_Icc, ← angle_two,
    angle_strictMono.le_iff_le, angle_strictMono.le_iff_le, rhoAt]
  change _ ↔ _ ≤ _ ∧ _ ≤ _
  exact and_congr ⟨fun h => by karith [h], fun h => by karith [h]⟩
    ⟨fun h => by karith [h], fun h => by karith [h]⟩

lemma shell_sub_sea : shell (massUnit * 3 / 2) 1 ⊆ sea w r := by
  intro u hu
  have h₀ : massUnit * 3 / 2 ≤ krad (space u) := hu.1
  exact ⟨.inl (by karith [h₀]), .inl hu.2⟩

lemma pt_mem_shell (hR : 0 < R) (hx : x ∈ Set.Icc (bodyAngle R) wallAngle)
    (t : K) (n : KS2) : pt t x n ∈ shell (massUnit * R / 2) 1 := by
  have hp := (bodyAngle_pos.mpr hR).trans_le hx.1
  have hs : x ∈ sector := subset_kThick ⟨hp.le, hx.2⟩
  rw [← angleAt_mem_Icc, angleAt_pt t n hs hp]
  exact hx

/-! ## Lane geometry -/

lemma sector_bottom (hw : 0 ≤ w) : bottomAngle w ∈ sector :=
  bodyAngle_sector (by zprice [hw])

lemma exact_bottom (hw : 0 ≤ w) : ExactPrice (s 800) (bottomAngle w) := by
  have hs := sector_bottom hw
  unfold bottomAngle at hs ⊢
  have h := val_bodyR hs
  rw [bodyR_bodyAngle] at h
  zprice +sign [h, hw, mon_pos w]

lemma gate_lt_bottom : bodyAngle 3 < bottomAngle w :=
  bodyAngle_strictMono (by karith [mon_pos w])

lemma bottom_lt (hw : 0 ≤ w) : bottomAngle w < wallAngle := by
  zprice +sign [exact_bottom hw, exactPrice_wallAngle, wallAngle_pos]

lemma mem_lane (hw : 0 ≤ w) :
    x ∈ lane w ↔
      HaloLE (w + s 800) (bottomAngle w) x ∧ HaloLE (c 180) x wallAngle :=
  and_congr (HaloLE.lower_rel_iff (exact_bottom hw)).symm HaloLE.upper_iff.symm

lemma lane_eq (hw : 0 ≤ w) :
    lane w = ribbon (w + s 800) (c 180) (bottomAngle w) wallAngle :=
  Set.ext fun _ => mem_lane hw

lemma lane_ord (hw : 0 ≤ w) : (lane w).OrdConnected :=
  lane_eq hw ▸ ribbon_ord

lemma lane_closed : Set.Icc (bottomAngle w) wallAngle ⊆ lane w :=
  fun _ hx => ⟨.inl hx.1, .inl hx.2⟩

lemma lane_wall (hw : 0 ≤ w) : wallAngle ∈ lane w :=
  lane_closed ⟨(bottom_lt hw).le, le_rfl⟩

lemma lane_bottom (hw : 0 ≤ w) : bottomAngle w ∈ lane w :=
  lane_closed ⟨le_rfl, (bottom_lt hw).le⟩

lemma lane_voyage (hw : 0 ≤ w) : lane w ⊆ voyage w (c 180) := by
  intro x hx
  obtain ⟨lo, hi⟩ := (mem_lane hw).mp hx
  exact mem_voyage.mpr ⟨(HaloLE.le gate_lt_bottom.le).trans lo, hi⟩

lemma lane_afloat (hw : 0 ≤ w) (hx : x ∈ lane w) : Afloat x :=
  voyage_afloat hw (by price []) (lane_voyage hw hx)

lemma lane_stay (hw : 0 ≤ w) (hx : x ∈ lane w) :
    kBall (w + s 800) x ⊆ lane w := by
  rw [lane_eq hw] at *
  exact ribbon_stay hx le_rfl (by price [hw])

lemma lane_stay_rel (hw : 0 ≤ w) (hx : x ∈ lane w)
    (hl : y ∈ relBall w x) (hu : y ∈ kBall (c 180) x) : y ∈ lane w := by
  obtain ⟨lo, hi⟩ := (mem_lane hw).mp hx
  exact (mem_lane hw).mpr
    ⟨lo.move hw (by zprice [exact_bottom hw]) (lane_afloat hw hx).pos.ne' hl,
      (HaloLE.ball' hu).trans hi⟩

lemma lane_wallBall (hw : 0 ≤ w) : kBall (c 180) wallAngle ⊆ lane w := by
  intro x hx
  change High _ _ at hx
  exact ⟨.inl (by zprice +sign [hx, exactPrice_wallAngle, wallAngle_pos, exact_bottom hw]),
    .inr hx⟩

/-! ## Burner endpoints -/

lemma sector_burn : bodyAngle burner ∈ sector :=
  bodyAngle_sector (by zprice [])

lemma exact_burn :
    ExactPrice ((s 800 : ℝ) - s 430) (bodyAngle burner) := by
  have h := val_bodyR sector_burn
  rw [bodyR_bodyAngle] at h
  zprice [h]

lemma burn_pos : 0 < bodyAngle burner := bodyAngle_pos.mpr burner_pos

lemma sector_double : bodyAngle (2 * burner) ∈ sector :=
  bodyAngle_sector (by zprice [])

lemma exact_double :
    ExactPrice ((s 800 : ℝ) - s 430) (bodyAngle (2 * burner)) := by
  have h := val_bodyR sector_double
  rw [bodyR_bodyAngle] at h
  zprice [h]

lemma bottom_lt_burn (hw : 0 ≤ w) :
    bottomAngle w < bodyAngle burner := by
  zprice +sign [exact_bottom hw, exact_burn, burn_pos]

lemma burn_lt_double : bodyAngle burner < bodyAngle (2 * burner) :=
  bodyAngle_strictMono (by karith [burner_pos])

lemma double_lt : bodyAngle (2 * burner) < wallAngle := by
  zprice +sign [exact_double, wallAngle_pos, exactPrice_wallAngle]

lemma burn_lt : bodyAngle burner < wallAngle := burn_lt_double.trans double_lt

/-! ## The near domain -/

lemma mem_near (hw : 0 ≤ w) :
    x ∈ near w ↔ HaloLE (w + s 800) (bottomAngle w) x ∧
      HaloLE (w + ((s 800 : ℝ) - s 430)) x (bodyAngle (2 * burner)) :=
  and_congr (HaloLE.lower_rel_iff (exact_bottom hw)).symm
    (HaloLE.upper_rel_iff exact_double).symm

lemma near_eq (hw : 0 ≤ w) :
    near w = ribbon (w + s 800) (w + ((s 800 : ℝ) - s 430))
      (bottomAngle w) (bodyAngle (2 * burner)) :=
  Set.ext fun _ => mem_near hw

lemma near_ord (hw : 0 ≤ w) : (near w).OrdConnected := near_eq hw ▸ ribbon_ord

lemma near_lane (hw : 0 ≤ w) : near w ⊆ lane w := by
  intro x hx
  obtain ⟨lo, hi⟩ := (mem_near hw).mp hx
  exact (mem_lane hw).mpr ⟨lo,
    (hi.mono (by price [hw])).trans (.le double_lt.le)⟩

lemma near_afloat (hw : 0 ≤ w) (hx : x ∈ near w) : Afloat x :=
  lane_afloat hw (near_lane hw hx)

lemma near_price (hw : 0 ≤ w) (hx : x ∈ near w) :
    Price ((s 800 : ℝ) - s 430) x :=
  ((mem_near hw).mp hx).2.price (near_afloat hw hx).pos.le exact_double.price
    (by price [hw])

lemma near_stay (hw : 0 ≤ w) (hx : x ∈ near w) : relBall w x ⊆ near w := by
  intro y hy
  obtain ⟨lo, hi⟩ := (mem_near hw).mp hx
  have hn := (near_afloat hw hx).pos.ne'
  exact (mem_near hw).mpr
    ⟨lo.move hw (by zprice [exact_bottom hw]) hn hy,
      hi.move' hw (by zprice [exact_double]) hn hy⟩

lemma near_closed : Set.Icc (bottomAngle w) (bodyAngle (2 * burner)) ⊆ near w :=
  fun _ hx => ⟨.inl hx.1, .inl hx.2⟩

lemma near_burn (hw : 0 ≤ w) : bodyAngle burner ∈ near w :=
  near_closed ⟨(bottom_lt_burn hw).le, burn_lt_double.le⟩

lemma near_bottom (hw : 0 ≤ w) : bottomAngle w ∈ near w :=
  near_closed ⟨le_rfl, ((bottom_lt_burn hw).trans burn_lt_double).le⟩

lemma near_double (hw : 0 ≤ w) : bodyAngle (2 * burner) ∈ near w :=
  near_closed ⟨((bottom_lt_burn hw).trans burn_lt_double).le, le_rfl⟩

lemma near_of_small (hx : x ∈ lane w)
    (h : High ((s 800 : ℝ) - s 430) x) : x ∈ near w := by
  have hle : x ≤ bodyAngle burner := by zprice +sign [h, exact_burn, burn_pos]
  exact ⟨hx.1, .inl (hle.trans burn_lt_double.le)⟩

/-! ## Compact region -/

lemma sector_six : bodyAngle 6 ∈ sector := bodyAngle_sector (by zprice [])

lemma exact_six : ExactPrice (s 800) (bodyAngle 6) := by
  have h := val_bodyR sector_six
  rw [bodyR_bodyAngle] at h
  zprice [h]

lemma six_lt_burn : bodyAngle 6 < bodyAngle burner := by
  zprice +sign [exact_six, exact_burn, burn_pos]

lemma mem_cup :
    x ∈ cup w ↔ HaloLE (w + s 800) (bodyAngle 3) x ∧
      HaloLE (w + s 800) x (bodyAngle 6) :=
  and_congr (HaloLE.lower_rel_iff exact_gate).symm (HaloLE.upper_rel_iff exact_six).symm

lemma cup_eq :
    cup w = kThick (w + s 800) (Set.Icc (bodyAngle 3) (bodyAngle 6)) := by
  rw [thick_icc _ (bodyAngle_strictMono (by karith)).le]
  exact Set.ext fun _ => mem_cup

lemma cup_voyage (hw : 0 ≤ w) : cup w ⊆ voyage w r := by
  intro x hx
  obtain ⟨lo, hi⟩ := mem_cup.mp hx
  have hp := lo.pos gate_pos (by zprice [hw, exact_gate])
  have hm := hi.price hp.le exact_six.price (by price [hw])
  have hu : x < wallAngle := by zprice +sign [hm, wallAngle_pos, exactPrice_wallAngle]
  exact mem_voyage.mpr ⟨lo, .le hu.le⟩

lemma cup_afloat (hw : 0 ≤ w) (hx : x ∈ cup w) : Afloat x :=
  voyage_afloat hw (le_refl 0) (cup_voyage hw hx)

lemma cup_exact (hw : 0 ≤ w) (hx : x ∈ cup w) : ExactPrice (s 800) x :=
  ⟨(mem_cup.mp hx).2.price (cup_afloat hw hx).pos.le exact_six.price (by price [hw]),
    (cup_afloat hw hx).low⟩

lemma cup_stay (hw : 0 ≤ w) (hx : x ∈ cup w) : relBall w x ⊆ cup w := by
  rw [relBall_eq_kBall w (cup_exact hw hx)]
  rw [cup_eq] at hx ⊢
  exact fun _ h => kThick_idem (s := Set.Icc (bodyAngle 3) (bodyAngle 6)) ▸
    kBall_subset_kThick hx h

lemma bottom_lt_six (hw : 0 < w) : bottomAngle w < bodyAngle 6 := by
  apply bodyAngle_strictMono
  have h : High 0 (mon w) := by zprice [hw]
  have ha := h.abs_lt (b := 1 / 2) (by zprice [])
  rw [abs_of_pos (show (0 : K)<1 / 2 by karith)] at ha
  karith [(abs_lt.mp ha).2]

lemma cup_union_lane (hw : 0 < w) :
    cup w ∪ lane w = voyage w (c 180) := by
  refine Set.Subset.antisymm
    (Set.union_subset (cup_voyage hw.le) (lane_voyage hw.le)) ?_
  intro x hx
  rcases le_total x (bodyAngle 6) with h | h
  · exact .inl ⟨hx.1, .inl h⟩
  · exact .inr ⟨.inl ((bottom_lt_six hw).le.trans h), hx.2⟩

/-! ## Far domain -/

section
variable [Loom] {P : Echo.Plan}

lemma mem_far :
    x ∈ far P ↔ HaloLE (P.p + ((s 800 : ℝ) - s 430)) (bodyAngle burner) x ∧
      HaloLE (c 180) x wallAngle :=
  and_congr (HaloLE.lower_rel_iff exact_burn).symm HaloLE.upper_iff.symm

lemma far_eq :
    far P = ribbon (P.p + ((s 800 : ℝ) - s 430)) (c 180)
      (bodyAngle burner) wallAngle :=
  Set.ext fun _ => mem_far

lemma far_ord : (far P).OrdConnected := far_eq ▸ ribbon_ord

lemma far_low (hp : 0 ≤ P.p) (hx : x ∈ far P) : Low ((s 800 : ℝ) - s 430) x :=
  (mem_far.mp hx).1.low burn_pos exact_burn.low (by price [hp])

lemma far_pos (hp : 0 ≤ P.p) (hx : x ∈ far P) : 0 < x :=
  (mem_far.mp hx).1.pos burn_pos (by zprice [hp, exact_burn])

lemma far_lane (hp : 0 ≤ P.p) (hw : 0 ≤ w) : far P ⊆ lane w := by
  intro x hx
  exact ⟨.inl (by zprice +sign [far_low hp hx, far_pos hp hx, exact_bottom hw]), hx.2⟩

lemma far_afloat (hp : 0 ≤ P.p) (hx : x ∈ far P) : Afloat x :=
  lane_afloat le_rfl (far_lane hp le_rfl hx)

lemma far_closed : Set.Icc (bodyAngle burner) wallAngle ⊆ far P :=
  fun _ hx => ⟨.inl hx.1, .inl hx.2⟩

lemma far_burn : bodyAngle burner ∈ far P := far_closed ⟨le_rfl, burn_lt.le⟩

lemma far_double : bodyAngle (2 * burner) ∈ far P :=
  far_closed ⟨burn_lt_double.le, double_lt.le⟩

lemma far_wall : wallAngle ∈ far P := far_closed ⟨burn_lt.le, le_rfl⟩

lemma far_stay_rel (hp : 0 ≤ P.p) (hx : x ∈ far P)
    (hl : y ∈ relBall P.p x) (hu : y ∈ kBall (c 180) x) : y ∈ far P := by
  obtain ⟨lo, hi⟩ := mem_far.mp hx
  exact mem_far.mpr ⟨lo.move hp (by zprice [exact_burn]) (far_pos hp hx).ne' hl,
    (HaloLE.ball' hu).trans hi⟩

lemma far_or_near (P : Echo.Plan) (hx : x ∈ lane w) : x ∈ far P ∨ x ∈ near w := by
  rcases le_total (bodyAngle burner) x with h | h
  · exact .inl ⟨.inl h, hx.2⟩
  · exact .inr ⟨hx.1, .inl (h.trans burn_lt_double.le)⟩

lemma far_union_near (hp : 0 ≤ P.p) (hw : 0 ≤ w) : far P ∪ near w = lane w :=
  Set.Subset.antisymm (Set.union_subset (far_lane hp hw) (near_lane hw))
    (fun _ hx => far_or_near P hx)

end

/-! ## Neck region -/

attribute [local price_def] neckGap neckWidth

lemma neckWidth_pos : 0 < neckWidth := mon_pos _

lemma neckGap_pos : 0 < neckGap :=
  div_pos (mul_pos massUnit_pos burner_pos) neckWidth_pos

lemma neckGap_ok : Neck.Gap neckGap :=
  ⟨neckGap_pos.le, by zprice []⟩

variable {X : K}

lemma neck_high (h : X ∈ Neck.belt neckGap) :
    High (c 185) (angle (neckWidth * X)) := by
  zprice [h.2.1, val_angle (neckWidth * X)]

lemma neck_above (h : X ∈ Neck.belt neckGap) :
    ¬ Price ((s 800 : ℝ) - s 430) (angle (neckWidth * X)) := by
  have hs : angle (neckWidth * X) ∈ sector :=
    sector_stay sector_zero (show High 0 (angle (neckWidth * X) - 0) by zprice [neck_high h])
  have hx := val_rho hs
  rw [rho_angle] at hx
  zprice [hx, h.1, h.2.2]

lemma neck_interval (h : X ∈ Neck.belt neckGap) :
    angle (neckWidth * X) ∈ Set.Icc (bodyAngle burner) wallAngle := by
  have hp : 0 < angle (neckWidth * X) := by
    rw [← angle_zero]
    exact angle_strictMono (mul_pos neckWidth_pos h.1)
  exact ⟨by zprice +sign [hp, neck_above h, exact_burn],
    by zprice +sign [neck_high h, wallAngle_pos, exactPrice_wallAngle]⟩

lemma neck_lane (hw : 0 ≤ w) (h : X ∈ Neck.belt neckGap) :
    angle (neckWidth * X) ∈ lane w :=
  lane_closed ⟨(bottom_lt_burn hw).le.trans (neck_interval h).1, (neck_interval h).2⟩

lemma neck_of (h₀ : 0 < x) (h₁ : High (c 185) x)
    (h₂ : ¬ Price ((s 800 : ℝ) - s 430) x) : rho x / neckWidth ∈ Neck.belt neckGap := by
  have hs : x ∈ sector :=
    sector_stay sector_zero (show High 0 (x - 0) by zprice [h₁])
  exact ⟨div_pos ((rho_pos hs).mpr h₀) neckWidth_pos,
    by zprice [val_rho hs, h₁], by zprice [val_rho hs, h₂]⟩

end

open ZoomCalc Wave

/-! ## Continuing across the radial border -/

section
variable [Zoom]

/-- Through regions with potentially different widths on the two sides. -/
structure Border (S : Set K) (a b : K) (L R : Set K) : Prop where
  closed : Set.Icc a b ⊆ S
  left : L ⊆ S
  right : R ⊆ S
  cases {x} : x ∈ S → x ∈ Set.Icc a b ∨ x ∈ L ∨ x ∈ R
  through_left : Seeley.Through (Seeley.inwardIcc a b) L (Set.Icc a b)
  through_right : Seeley.Through (Seeley.inwardIcc a b) R (Set.Icc a b)

namespace Border
variable {S L R : Set K} {a b : K}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma price (h : Border S a b L R) {f : K → A}
    (hl : Hol f L) (hr : Hol f R)
    {p : ℝ} (hp : ∀ x ∈ Set.Icc a b, Price p (f x)) :
    ∀ x ∈ S, Price p (f x) := by
  intro x hx
  rcases h.cases hx with h' | h' | h'
  · exact hp x h'
  · exact h.through_left.price_of hl (fun _ h => hp _ h.2) x h'
  · exact h.through_right.price_of hr (fun _ h => hp _ h.2) x h'

lemma unique (h : Border S a b L R) {f g : K → A}
    (hl : Hol f L) (hr : Hol f R) (hl' : Hol g L) (hr' : Hol g R)
    (he : Set.EqOn f g (Set.Icc a b)) :
    Set.EqOn f g S := by
  intro x hx
  rcases h.cases hx with h' | h' | h'
  · exact he h'
  · exact h.through_left.unique hl hl' (fun _ h => he h.2) h'
  · exact h.through_right.unique hr hr' (fun _ h => he h.2) h'

lemma arc (h : Border S a b L R) {f : K → K → A}
    (hl : ∀ t ∈ delta, Hol (f t) L) (hr : ∀ t ∈ delta, Hol (f t) R)
    (ha : ∀ x ∈ Set.Icc a b, Arc fun t => f t x) :
    ∀ x ∈ S, Arc fun t => f t x := by
  intro x hx
  rcases h.cases hx with h' | h' | h'
  · exact ha x h'
  · exact h.through_left.arc_of hl (fun _ h => ha _ h.2) x h'
  · exact h.through_right.arc_of hr (fun _ h => ha _ h.2) x h'

end Border

private lemma ball_lt {a b x : K} {p : ℝ} (h : a ≤ b) (hl : Low p (b - a)) :
    (x ∈ kBall p a → x ≤ b) ∧ (x ∈ kBall p b → a ≤ x) := by
  have h₁ := sub_add_sub_cancel x b a
  constructor <;> intro hx <;> change High .. at hx <;> zprice +sign [hx, h, hl, h₁]

variable [KmanTheory]

lemma ribbon_border {a b : K} {p q : ℝ} (h : a ≤ b) (hl : Low (min p q) (b - a)) :
    Border (ribbon p q a b) a b (kBall p a) (kBall q b) := by
  have hl' : Low p (b - a) := by zprice [hl]
  have hr' : Low q (b - a) := by zprice [hl]
  exact {
    closed := icc_ribbon
    left := fun _ hx => ⟨.ball hx, .le ((ball_lt h hl').1 hx)⟩
    right := fun _ hx => ⟨.le ((ball_lt h hr').2 hx), .ball' hx⟩
    cases := by
      rintro x ⟨lo, hi⟩
      rcases lo with lo | lo
      · rcases hi with hi | hi
        · exact .inl ⟨lo, hi⟩
        · exact .inr (.inr (kBall_symm hi))
      · exact .inr (.inl lo)
    through_left := (KSee.throughSet_Icc h hl').through _ ⟨le_rfl, h⟩
    through_right := (KSee.throughSet_Icc h hr').through _ ⟨h, le_rfl⟩
  }

lemma track_border {p : ℝ} (hp : 0 ≤ p) :
    Border (track p) 0 wallAngle (kBall p 0) (kBall p wallAngle) := by
  rw [track_eq]
  exact ribbon_border wallAngle_pos.le (by zprice [hp, exactPrice_wallAngle])

end

variable [KmanTheory] [Request] [Design] [Block] {w r : ℝ}

lemma lane_border (hw : 0 ≤ w) :
    Border (lane w) (bottomAngle w) wallAngle
      (relBall w (bottomAngle w)) (kBall (c 180) wallAngle) := by
  rw [lane_eq hw, relBall_eq_kBall _ (exact_bottom hw)]
  exact ribbon_border (bottom_lt hw).le (by zprice [hw, exact_bottom hw, exactPrice_wallAngle])

lemma near_border (hw : 0 ≤ w) :
    Border (near w) (bottomAngle w) (bodyAngle (2 * burner))
      (relBall w (bottomAngle w)) (relBall w (bodyAngle (2 * burner))) := by
  rw [near_eq hw, relBall_eq_kBall _ (exact_bottom hw), relBall_eq_kBall _ exact_double]
  exact ribbon_border ((bottom_lt_burn hw).trans burn_lt_double).le
    (by zprice [hw, exact_bottom hw, exact_double])

lemma voyage_border (hw : 0 ≤ w) (hr : 0 ≤ r) :
    Border (voyage w r) (bodyAngle 3) wallAngle (relBall w (bodyAngle 3)) (kBall r wallAngle) := by
  rw [voyage_eq, relBall_eq_kBall _ exact_gate]
  exact ribbon_border gate_lt.le (by zprice [hw, hr, exact_gate, exactPrice_wallAngle])

lemma far_border [Loom] {P : Echo.Plan} (hp : 0 ≤ P.p) :
    Border (far P) (bodyAngle burner) wallAngle
      (relBall P.p (bodyAngle burner)) (kBall (c 180) wallAngle) := by
  rw [far_eq, relBall_eq_kBall _ exact_burn]
  exact ribbon_border burn_lt.le (by zprice [hp, exact_burn, exactPrice_wallAngle])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

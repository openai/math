module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionStripPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Slab and scale conventions for the incoming strip

The solution in our gauge starts to develop near `time (-9)` and
we follow it up to `time 7`, on an interval of length order `r2`.
Most estimates are in Cartesian coordinates, in conormal boxes
(using `Ruler`/`Polar`), on prefixes of this slab or larger.

We use this machinery twice: for a rough step, where the allowed
price is `coin` times the tiny scale `m` for some quantities, and
worse by an inverse-width factor for others; and for a smooth preparatory
step. In both cases the width varies between an inner scale `n`
and the scale `r2`; and the basic allowed price is `coin` times
a parameter `ν`. We use:

* `Scales n ν`: regime. Can take `n`, `ν` both `m`; for the smooth step,
  take `n=r2` and `ν` allowing losses of powers of `M` wrt `m`.
* `Cell q x`: good phase, in particular transverse in a range of
  temporal directions.
* `opticCell` builds phases on near-identity changes of coordinates.
* `Metered.sew` extends estimates through the edge of the slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed
open scoped Real ContDiff Topology
sb_fix_matrix

section

variable [Request] [Design]

section

variable [Moment]

/-- Time interval for input estimates. -/
def fabric : Set ℝ := Icc (time (-80)) (time 12)

/-- Allowed gauge solution tops. -/
def tops : Set ℝ := Icc (time (-9)) (time 7)

/-- Gauge solution estimate plate. -/
abbrev mat (t : ℝ) := plate (Icc (time (-64)) t)

/-- Strict interior portion of the plate. -/
abbrev weave (t : ℝ) := core (Ioo (time (-64)) t)

lemma toMat (t : ℝ) : weave t ⊆ mat t :=
  core_plate Ioo_subset_Icc_self

lemma matFabric {t : ℝ} (ht : t ∈ tops) : mat t ⊆ plate fabric :=
  plate_mono <| Icc_subset_Icc (time_mono.monotone (by norm_num))
    (ht.2.trans (time_mono.monotone (by norm_num)))

lemma starts {t : ℝ} (ht : t ∈ tops) : time (-64) < t :=
  (time_mono (by norm_num)).trans_le ht.1

lemma last : time 7 ∈ tops := ⟨(time_mono (by norm_num)).le,le_rfl⟩

lemma spanMat : plate span ⊆ mat (time 7) :=
  plate_mono <| Icc_subset_Icc (time_mono.monotone (by norm_num))
    (time_mono.monotone (by norm_num))

lemma trimTops {t : ℝ} (ht : t ∈ tops) : Icc (time (-9)) t ⊆ tops :=
  Icc_subset_Icc le_rfl ht.2

/-- Narrow scale about the front. -/
abbrev waist (q : V 4 → ℝ) (n : ℝ) (x : V 4) : ℝ :=
  Ruler.width r2 n (q x)

def gap : ℝ := d ^ (S 515 : ℝ)

end

variable [Scene]

/-- The target budget for the sharpest measurements. -/
abbrev coin : Budget := .poly 0 r1⁻¹

/-- The weaker bootstrap budget. -/
abbrev purse : Budget := .poly 0 gap⁻¹

variable [Sparse]

attribute [local price_def] gap r0 r1 r2

omit [Request] [Design] [Scene] [Sparse] in
private lemma huge {x : Hy ℝ} (h : ∀ c : ℝ, Ev (c < x)) : Huge 0 x := by
  intro y hy
  obtain ⟨c,hc⟩ := std_zero_iff.mp hy
  exact (hc.and (h c)).mono fun h' => h'.1.trans_lt h'.2

omit [Request] [Design] [Scene] [Sparse] in
private lemma deep {x y : Hy ℝ} (hx : Huge 0 x)
    (h : ∀ c : ℝ, Ev (x ^ c * |y| < |(1 : ℝ)|)) :
    y ≺[Budget.poly 0 x] 1 := by
  apply hx.strict_poly_iff.mpr
  intro a ha
  obtain ⟨c,hc⟩ := std_zero_iff.mp ha
  exact (hc.and (h c)).mono fun h' => h'.1.symm ▸ h'.2

lemma r1Huge : Huge 0 r1⁻¹ := huge fun _ => by price []

lemma gapSmall : gap ≺[coin] 1 := deep r1Huge fun _ => by price []

lemma gapHuge : Huge 0 gap⁻¹ := huge fun _ => by price []

lemma r2Huge : Huge 0 r2⁻¹ := huge fun _ => by price []

lemma MHuge : Huge 0 M⁻¹ := huge fun _ => by price []

lemma r2Small : r2 ≺[purse] 1 := deep gapHuge fun _ => by price []

lemma MSmall : M ≺[strap] 1 := deep r2Huge fun _ => by price []

lemma mSmall : m ≺[rope] 1 := deep MHuge fun _ => by price []

lemma r1Pay : r1 ≐[coin] 1 := by price [r1Huge.same_poly]

lemma r2Pay : r2 ≐[strap] 1 := by price [r2Huge.same_poly]

lemma MPay : M ≐[rope] 1 := by price [MHuge.same_poly]

lemma r0Pay : r0 ≐[coin] 1 := by price [r1Pay]

lemma coinPurse : coin < purse := by price [gapHuge.same_poly, gapSmall]

lemma purseStrap : purse < strap := by price [r2Pay, r2Small]

lemma strapRope : strap < rope := by price [MPay, MSmall]

lemma logPay : Real.log m ≲[coin] 1 := by price [r1Pay]

lemma coinStrap : coin < strap := coinPurse.trans purseStrap
lemma coinRope : coin < rope := coinStrap.trans strapRope

lemma r2Fine : Ev (0 < r2) ∧ r2 ≺[purse] 1 ∧ coin < purse :=
  ⟨.of_forall r2_pos, r2Small, coinPurse⟩

lemma mFine : Ev (0 < m) ∧ m ≺[rope] 1 ∧ r2 ≐[rope] 1 ∧ coin < rope :=
  ⟨.of_forall m_pos, mSmall, by aprice [strapRope, r2Pay], coinRope⟩

lemma Mpower (s : ℝ) : M ^ s ≐[rope] 1 := by price [MPay]

lemma rope_iff {A B : Hy ℝ} :
    A ≲[rope] B ↔ ∃ s : ℝ, Ev (|A| ≤ M ^ s * |B|) := by
  constructor
  · intro h
    obtain ⟨a,ha,hle⟩ := MHuge.bound_poly_iff.mp h
    obtain ⟨s,he⟩ := std_zero_iff.mp ha
    exact ⟨-s, (he.and hle).mono fun h' => by
      rw [Real.rpow_neg M_pos.le, ← Real.inv_rpow M_pos.le, ← h'.1]
      exact h'.2⟩
  · rintro ⟨s,hs⟩
    exact rope.of_at (rope.bound_one.mp (Mpower s).1) hs

lemma fabTime : Ev (0 < time (-80) ∧ time 12 < 1) := by
  unfold time
  price []

lemma start_pos : Ev (0 < time (-9)) :=
  fabTime.mono fun h => h.1.trans (time_mono (by norm_num))

lemma fabricDish : Ev (plate fabric ⊆ dish) :=
  fabTime.mono fun h => plate_mono <|
    Icc_subset_Icc ((by norm_num : (-1 : ℝ) ≤ 0).trans h.1.le) h.2.le

variable {T : Hy ℝ} {x : Hy (V 4)}

lemma matDish (ht : Ev (T ∈ tops)) (hx : Ev (x ∈ mat T)) : Ev (x ∈ dish) :=
  ((ht.and hx).and fabricDish).mono fun h => h.2 (matFabric h.1.1 h.1.2)

omit [Sparse] in
lemma Metered.sew {P : Budget → Hy (V 4) → Prop}
    (h : Metered coin (mat T) P) (ht : Ev (T ∈ tops))
    (hs : Across (weave T) (P coin)) :
    Across (mat T) (P coin) :=
  h.close (ht.mono fun ht' => ⟨toMat _, denseCore (starts ht')⟩) hs

/-! ## Two scales and strengths -/

structure Scales (n ν : Hy ℝ) : Prop where
  middle : Ev (m ≤ n ∧ n ≤ r2)
  positive : Ev (0 < ν)
  size : ν ≲[coin] n
  charge : ν ≲[rope] m

variable {n ν : Hy ℝ}

lemma sharpScales : Scales m m :=
  ⟨by aprice [mFine, r2Fine], .of_forall m_pos, .rfl, .rfl⟩

lemma calmScales (hp : Ev (0 < ν)) (hc : ν ≲[rope] m) : Scales r2 ν :=
  ⟨by aprice [mFine, r2Fine], hp, by aprice [hc,mFine], hc⟩

open Ruler

variable {q : Hy (V 4 → ℝ)}

lemma Scales.trim (hs : Scales n ν) : Trim coin r2 n := by
  have hn : Ev (0 < n) := hs.middle.mono fun h => m_pos.trans_le h.1
  refine ⟨hn.and hs.middle.right, by aprice [r2Fine], ?_⟩
  have h : Ev (Real.log m ≤ Real.log n ∧ Real.log n ≤ 0) := by
    filter_upwards [hn,hs.middle, show Ev (r2 ≤ 1) by aprice [r2Fine]] with i hn hm hr
    exact ⟨Real.log_le_log m_pos hm.1, Real.log_nonpos hn.le (hm.2.trans hr)⟩
  aprice [h, logPay]

lemma Scales.facts (hs : Scales n ν) (q : Hy (V 4 → ℝ)) (x : Hy (V 4)) :
    Ev (0 < ν ∧ 0 < n ∧ n ≤ waist q n x ∧ waist q n x ≤ r2) ∧
      ν ≲[coin] n ∧ r2 ≺[purse] 1 ∧ coin < purse :=
  ⟨hs.positive.and (hs.trim.both.left.and (hs.trim.bounds _)),
    hs.size, r2Small, coinPurse⟩

omit [Sparse] in
lemma calmWidth (q : Hy (V 4 → ℝ)) (x : Hy (V 4)) :
    Ev (waist q r2 x = r2) :=
  .of_forall (min_eq_left (le_add_of_nonneg_right (abs_nonneg _)))

/-- Local hypotheses on the phase of the sheet. -/
structure Cell (q : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop where
  inside : Ev (x ∈ dish)
  regular (v : Hy (V 3)) : Ev (rad v ≤ 1/2) → Regular coin q (vecT 1 v) x
  away : Ev (ρ x ∉ Ioo (0.81*r0) (1.19*r0) → r2 ≤ |q x|)

omit [Sparse] in
lemma Cell.vertical (h : Cell q x) : Regular coin q up x :=
  h.regular 0 (.of_forall (by simp))

lemma Cell.spot (h : Cell q x) (hs : Scales n ν) : Spot coin q r2 (waist q n x) x :=
  ⟨h.inside, up, hs.trim.box h.vertical⟩

lemma Cell.full (h : Cell q x) (hs : Scales n ν)
    (hx : Ev (ρ x ∉ Ioo (0.81*r0) (1.19*r0))) :
    Ev (waist q n x = r2) := by
  filter_upwards [hs.trim.both.left, h.away, hx] with i hn ha hx
  exact min_eq_left ((ha hx).trans (le_add_of_nonneg_left hn.le))

lemma cells_boxes {I J : Hy ℝ} (hs : Scales n ν) (h : Across (plate (Icc I J)) (Cell q)) :
    Boxes coin (plate (Icc I J)) q r2 (waist q n) :=
  TrimBoxes hs.trim fun _ hx => (h hx).vertical

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma calm_fuse {K : Hy (Set (V 4))} {k : ℕ} {f : Hy (V 4 → F)}
    (hf : Across K (fun x => JetAt rope k m f x)) :
    ∃ ν : Hy ℝ, Scales r2 ν ∧ Across K (fun x => JetAt coin k ν f x) := by
  obtain ⟨C,hC,hp,hb⟩ := jetAt_uniform rope (· ∈ K) (fun _ => k)
    (fun _ => m) (fun _ => f) id fun _ hx => hf hx
  exact ⟨C * |m|, calmScales (hp.mono fun h => mul_pos h (abs_pos.mpr m_pos.ne'))
    (by aprice [hC]), fun _ hx => JetAt.of_bound .rfl
      ((hb.and hx).mono fun h => h.1 _ h.2)⟩

lemma calm_unfuse {k : ℕ} {f : Hy (V 4 → F)}
    (hs : Scales r2 ν) (hc : Cell q x)
    (hf : Mid coin k q r2 r2 x ν f) :
    JetAt rope k m f x := by
  have h := hc.spot hs
  have j := (h.wider coinRope.le).ordinary (h.send hf coinRope.le)
    (by aprice [mFine, calmWidth q x])
  exact j.mono (by aprice [hs.charge, mFine, calmWidth q x])

end

/-! ## A smooth phase

The raw phase `time − radius` in launch coordinates measures the pulse well.
We want a smooth variant even at the center of the radius coordinate;
we soften the radius on a small ball. Its slope is at most one.
-/

def eye : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

def side : V 4 →L[ℝ] V 3 :=
  (LinearMap.toContinuousLinearMap {
    toFun := space
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl })

def joinT : ℝ × V 3 →L[ℝ] V 4 :=
  (LinearMap.toContinuousLinearMap {
    toFun := fun v => vecT v.1 v.2
    map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
    map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl })

lemma eye_le (x : V 4) : |x 0| ≤ ‖x‖ := norm_le_pi_norm x _

lemma side_le (x : V 4) : ‖space x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => norm_le_pi_norm x _

lemma ρ_le (x : V 4) : ρ x ≤ 2 * ‖x‖ :=
  (rad_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) (side_le x) (norm_nonneg _) (by norm_num))

lemma ρ_sub (x y : V 4) : |ρ x - ρ y| ≤ 2 * ‖x-y‖ :=
  (abs_rad_sub_rad_le _ _).trans (ρ_le (x-y))

lemma vector_le {v : V 3} (hv : rad v ≤ 1/2) : ‖vecT 1 v‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  cases i using Fin.cases
  · exact (norm_one (α := ℝ)).le
  · rw [vecT_succ]
    exact (norm_le_pi_norm v _).trans ((norm_le_rad v).trans (hv.trans (by norm_num)))

private def switchRamp (s : ℝ) := Real.smoothTransition (8*s - 1)

private lemma on_cd : ContDiff ℝ ∞ switchRamp :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

def capRad (s : ℝ) := (1:ℝ)/4 + ∫ t in 1/4..s, Real.smoothTransition (8*t - 1)

private lemma deriv_cap (s : ℝ) : HasDerivAt capRad (switchRamp s) s :=
  (intervalIntegral.integral_hasDerivAt_right
    (on_cd.continuous.intervalIntegrable _ _)
    (on_cd.continuous.stronglyMeasurableAtFilter ..)
    on_cd.continuous.continuousAt).const_add _

lemma cap_cd : ContDiff ℝ ∞ capRad := by
  rw [contDiff_infty_iff_deriv,
    show deriv capRad = switchRamp from funext fun s => (deriv_cap s).deriv]
  exact ⟨fun s => (deriv_cap s).differentiableAt, on_cd⟩

lemma capLip (a b : ℝ) : |capRad a - capRad b| ≤ |a-b| := by
  have h : ∀ s, ‖deriv capRad s‖ ≤ 1 := by
    intro s
    rw [(deriv_cap s).deriv, switchRamp, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (deriv_cap s).differentiableAt) (fun s _ => h s) (mem_univ b) (mem_univ a)

lemma capEq {s : ℝ} (hs : 1/4 ≤ s) : capRad s = s := by
  have h : EqOn switchRamp (fun _ => 1) (uIcc (1/4) s) := by
    rw [uIcc_of_le hs]
    exact fun t ht => Real.smoothTransition.one_of_one_le (by linarith only [ht.1])
  change 1/4 + (∫ t in 1/4..s, switchRamp t) = _
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma capFlat {s : ℝ} (hs : s ≤ 1/8) : capRad s = capRad (1/8) := by
  have h : EqOn switchRamp (fun _ => 0) (uIcc s (1/8)) := by
    rw [uIcc_of_le hs]
    exact fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith only [ht.2])
  change 1/4 + (∫ t in 1/4..s, switchRamp t) =
    1/4 + (∫ t in 1/4..1/8, switchRamp t)
  conv_rhs =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (on_cd.continuous.intervalIntegrable _ s)
      (on_cd.continuous.intervalIntegrable ..), intervalIntegral.integral_congr h]
  simp

def mound (v : V 3) : ℝ := capRad (rad v)

lemma cd_mound : ContDiff ℝ ∞ mound := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    refine contDiffAt_const (c := capRad (1/8)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds (by norm_num : rad (0 : V 3) < 1/8))] with x hx using capFlat hx.le
  exact cap_cd.contDiffAt.comp _ (contDiffAt_rad hv)

variable [Request] [Design]

section

variable [Moment]

/-- Softened radius on launch coordinates. -/
def softRad (x : V 4) := r0 * mound (r0⁻¹ • space x)

def optic (x : V 4) := x 0 - softRad x

lemma cd_soft : ContDiff ℝ ∞ softRad :=
  contDiff_const.mul <| cd_mound.comp ((contDiff_const (c := r0⁻¹)).smul side.contDiff)

lemma cd_optic : ContDiff ℝ ∞ optic :=
  eye.contDiff.sub cd_soft

lemma soft (x : V 4) : softRad x = r0 * capRad (ρ x / r0) := by
  rw [softRad, mound, rad_smul, abs_of_pos (inv_pos.mpr r0_pos), div_eq_inv_mul]
  rfl

lemma soft_eq {x : V 4} (hx : r0/4 ≤ ρ x) : softRad x = ρ x := by
  rw [soft, capEq ((le_div_iff₀ r0_pos).mpr (by linarith only [hx]))]
  field_simp [r0_pos.ne']

lemma soft_low {x : V 4} (hx : ρ x ≤ r0/4) : softRad x ≤ r0/2 := by
  rw [soft]
  have h := le_trans (le_abs_self _) (capLip (ρ x/r0) (1/4))
  have e : ρ x/r0 ≤ 1/4 := (div_le_iff₀ r0_pos).mpr (by linarith only [hx])
  rw [capEq le_rfl, abs_of_nonpos (sub_nonpos.mpr e)] at h
  have h' : 0 ≤ ρ x/r0 := div_nonneg (rad_nonneg _) r0_pos.le
  rw [div_eq_mul_one_div r0]
  exact mul_le_mul_of_nonneg_left (by linarith only [h, h']) r0_pos.le

lemma soft_lip (x y : V 4) : |softRad x - softRad y| ≤ ρ (x-y) := by
  rw [soft, soft, ← mul_sub, abs_mul, abs_of_pos r0_pos]
  apply (mul_le_mul_of_nonneg_left (capLip _ _) r0_pos.le).trans
  rw [← sub_div, abs_div, abs_of_pos r0_pos, mul_div_cancel₀ _ r0_pos.ne']
  exact abs_rad_sub_rad_le _ _

lemma soft_slope (x v : V 4) : fderiv ℝ softRad x v ≤ ρ v := by
  have hd := (cd_soft.contDiffAt (x := x)).differentiableAt (by simp)
  apply le_of_tendsto (hd.hasFDerivAt.lim v (c := id) tendsto_norm_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (soft_lip _ _)) hr.le).trans
  rw [add_sub_cancel_left]
  change r * rad (r⁻¹ • space v) ≤ _
  rw [rad_smul, abs_of_pos (inv_pos.mpr hr), mul_inv_cancel_left₀ hr.ne']
  rfl

lemma optic_lower (x v : V 4) :
    v 0 - ρ v ≤ fderiv ℝ optic x v := by
  have d := (eye.hasFDerivAt (x := x)).sub
    ((cd_soft.contDiffAt.differentiableAt (by simp)).hasFDerivAt)
  change HasFDerivAt optic _ x at d
  rw [d.fderiv]
  exact sub_le_sub_left (soft_slope _ _) _

lemma optic_comp_lower {φ : V 4 → V 4} {x : V 4}
    (hd : ContDiffAt ℝ ∞ φ x)
    (hs : ‖fderiv ℝ (φ - id) x‖ ≤ 1/100)
    {v : V 3} (hv : rad v ≤ 1/2) :
    1/4 ≤ fderiv ℝ (optic ∘ φ) x (vecT 1 v) := by
  have h := hd.differentiableAt (by simp)
  rw [fderiv_comp _ (cd_optic.contDiffAt.differentiableAt (by simp)) h]
  apply le_trans _ (optic_lower _ _)
  let u := fderiv ℝ φ x (vecT 1 v)
  have e : ‖u - vecT 1 v‖ ≤ 1/100 := by
    rw [fderiv_sub h differentiableAt_id, fderiv_id] at hs
    simpa [u] using le_trans ((fderiv ℝ φ x - ContinuousLinearMap.id ℝ _).le_opNorm (vecT 1 v))
      (mul_le_mul hs (vector_le hv) (norm_nonneg _) (by norm_num))
  have t := (abs_le.mp ((eye_le _).trans e)).1
  rw [Pi.sub_apply, vecT_zero] at t
  have s := (abs_le.mp (ρ_sub u (vecT 1 v))).2
  rw [show ρ (vecT 1 v) = rad v by rw [ρ, space_vecT]] at s
  change 1/4 ≤ u 0 - ρ u
  linarith only [s,t,e,hv]

lemma optic_away {x y : V 4} (hx : x 0 ∈ fabric)
    (hy : ‖y-x‖ ≤ r2) (hs : 1000*r2 ≤ r0)
    (ha : ρ x ∉ Ioo (0.81*r0) (1.19*r0)) : r2 ≤ |optic y| := by
  by_contra! bad
  obtain ⟨t,t'⟩ := abs_lt.mp bad
  unfold optic at *
  have e := abs_le.mp ((eye_le _).trans hy)
  rw [Pi.sub_apply] at e
  change x 0 ∈ Icc (r0 + -80*r2) (r0 + 12*r2) at hx
  have lo : 0.91*r0 < softRad y := by linarith only [hx.1,t',hs,e.1,r2_pos]
  have hi : softRad y < 1.02*r0 := by linarith only [hx.2,t,hs,e.2,r2_pos]
  have r : r0/4 ≤ ρ y := le_of_not_gt fun hh => by
    linarith only [soft_low hh.le, lo, r0_pos]
  rw [soft_eq r] at lo hi
  have s := abs_le.mp (ρ_sub y x)
  exact ha ⟨by linarith only [lo,s.2,hs,hy,r2_pos], by linarith only [hi,s.1,hs,hy,r2_pos]⟩

end

omit [Request] [Design] in
lemma radJet {n k : ℕ} {b : Budget} {v : Hy (V n)}
    (hv : 1 ≲[b] rad v) (hr : rad v ≲[b] 1) :
    JetAt b k 1 rad v := by
  have hp : Ev (0 < rad v) :=
    (hv.nz (.of_forall one_ne_zero)).mono fun h => (rad_nonneg _).lt_of_ne h.symm
  have hn : ‖v‖ ≲[b] 1 := by aprice [hr, show Ev (‖v‖ ≤ rad v) from .of_forall (norm_le_rad _)]
  have js : JetAt b k 1 (fun u => (rad v)⁻¹ • u) v :=
    (JetAt.id hn).ruTimes (by aprice [hv])
  have jo : JetAt b k 1 rad ((rad v)⁻¹ • v) := by
    let K : Set (V n) := {u | rad u = 1}
    have hc : IsCompact K := (isCompact_rad_le 1).of_isClosed_subset
      (isClosed_eq continuous_rad continuous_const) (fun _ h => le_of_eq h)
    refine .of_compact hc (fun _ hu => contDiffAt_rad (rad_pos_iff.mp
      (lt_of_lt_of_eq zero_lt_one (Eq.symm hu)))) ?_
    exact hp.mono fun h => by
      change rad _ = 1
      rw [rad_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  apply ((js.ruMap jo (.of_forall rfl)).ruTimes (s := rad v) (by aprice [hr])).congr
  filter_upwards [hp] with i hp
  exact Eventually.of_forall fun u => by
    beta_reduce
    rw [smul_eq_mul, rad_smul, abs_of_pos (inv_pos.mpr hp), mul_inv_cancel_left₀ hp.ne']

variable [Scene] [Sparse]

attribute [local price_def] r0 r1 r2
open Ruler

lemma opticJet {x : Hy (V 4)} (hx : ‖x‖ ≲[coin] 1) :
    AllJetAt coin 1 optic x := by
  intro k
  have js := (JetAt.id (k := k) hx).map side
  suffices j : JetAt coin k 1 softRad x from ((JetAt.id hx).map eye).sub j
  by_cases h : Ev (ρ x ≤ r0)
  · have jm : JetAt coin k 1 mound (r0⁻¹ • space x) := by
      refine .of_compact (isCompact_rad_le 1) (fun _ _ => cd_mound.contDiffAt.of_le kInf) ?_
      filter_upwards [h] with i hh
      rw [rad_smul, abs_of_pos (inv_pos.mpr r0_pos), inv_mul_le_iff₀ r0_pos, mul_one]
      exact hh
    have j' : JetAt coin k 1 (fun u => r0⁻¹ • space u) x := js.ruTimes (by aprice [r0Pay])
    exact (j'.ruMap jm (.of_forall rfl)).ruTimes (s := r0) (by aprice [r0Pay])
  · have h' : Ev (r0 < rad (space x)) := (ev_not.mpr h).mono fun hh => lt_of_not_ge hh
    have hh : Ev (0 < r0 ∧ rad (space x) ≤ 2 * ‖x‖) :=
      .of_forall ⟨r0_pos,ρ_le _⟩
    have jr : JetAt coin k 1 rad (space x) :=
      radJet (by aprice [r0Pay,h',hh]) (by aprice [hx,h',hh])
    apply (js.ruMap jr (.of_forall rfl)).congr
    filter_upwards [h'] with i hr
    change r0 < ρ x at hr
    exact (continuous_ρ.continuousAt.eventually (lt_mem_nhds hr)).mono fun _ he =>
      soft_eq (le_trans (show r0/4 ≤ r0 by linarith only [r0_pos]) he.le)

/-- Build the phase on a near-identity map to launch coordinates. -/
lemma opticCell {φ : Hy (V 4 → V 4)} {x : Hy (V 4)}
    (hx : Ev (x ∈ plate fabric))
    (hd : Ev (ContDiffAt ℝ ∞ φ x))
    (he : AllJetAt coin (r2 ^ 2) (φ - id) x) : Cell (optic ∘ φ) x := by
  have hh := (hx.and fabricDish).mono fun h => h.2 h.1
  have hn := dishBound (b := coin) hh
  have hv : ‖φ x - x‖ ≲[coin] r2 ^ 2 := he.val
  have hd' := he.fderiv.val
  have hs : Ev (‖fderiv ℝ (φ - id) x‖ ≤ 1/100) := by aprice [hd', r2Fine]
  have j : AllJetAt coin 1 φ x := fun k =>
    (((he k).mono (show r2 ^ 2 ≲[coin] 1 by aprice [r2Fine])).add (JetAt.id hn)).congr
      (.of_forall (Eventually.of_forall fun _ => by simp))
  have jo : AllJetAt coin 1 (optic ∘ φ) x :=
    fun k => (j k).ruMap (opticJet j.val k) (.of_forall rfl)
  refine ⟨hh, fun v hvel => ?_, ?_⟩
  · have hp := ((hd.and hs).and hvel).mono fun h => optic_comp_lower h.1.1 h.1.2 h.2
    have hu := hvel.mono fun h => vector_le h
    exact ⟨hd.mono (fun h => cd_optic.contDiffAt.comp _ h),
      jo, by aprice [hp], by aprice [hp], by aprice [hu], hn⟩
  · filter_upwards [hx, show Ev (‖φ x - x‖ ≤ r2) by aprice [hv, r2Fine],
      show Ev (1000*r2 ≤ r0) by price []] with i hxx hφ hr
    exact optic_away hxx.1 hφ hr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

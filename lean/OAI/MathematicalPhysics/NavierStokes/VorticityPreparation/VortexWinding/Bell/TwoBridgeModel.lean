module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Bell.RibbonInterpolation

/-!
# A two-bridge model
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## The two-bridge gap map -/

section

/-- The two illuminated intervals indexing bridges. -/
def lanes := {y : ℝ | ∃ σ : ℝ, |σ| = 1 ∧ |y - σ| ≤ 0.1}

variable {σ y : ℝ}

theorem lane_le (hs : |σ| = 1) (hy : |y - σ| ≤ 0.1) : 0.8 < σ * y := by
  rcases sign_cases hs with rfl | rfl <;> linarith [abs_le.mp hy]

theorem interior_lanes (hs : |σ| = 1) (hy : |y - σ| < 0.1) : y ∈ interior lanes :=
  mem_interior_iff_mem_nhds.mpr <|
    ((continuousAt_id.sub continuousAt_const).abs.eventually (gt_mem_nhds hy)).mono
      fun _ hz => ⟨_, hs, hz.le⟩

theorem closed_lanes : IsClosed lanes := by
  rw [show lanes = {y | |y - 1| ≤ 0.1} ∪ {y | |y - (-1)| ≤ 0.1} from ?_]
  · exact (isClosed_le (by fun_prop) continuous_const).union
      (isClosed_le (by fun_prop) continuous_const)
  · ext y
    simp [lanes, abs_eq (show (0 : ℝ) ≤ 1 by norm_num), or_and_right, exists_or]

namespace Seed

variable (s : Seed) {p : R3}

theorem strip_lane (hs : |σ| = 1) (hy : |y - σ| ≤ 0.1) :
    |s.strip 1 y - σ| < 0.1 := by
  rw [show s.strip 1 y - σ = s.a * (y - σ) by rw [strip, clip_end hs (lane_le hs hy).le]; ring,
    abs_mul, abs_of_pos s.a_pos]
  exact (mul_le_mul_of_nonneg_left hy s.a_pos.le).trans_lt
    (mul_lt_of_lt_one_left (by norm_num) s.a_one)

def cut (s : Seed) (z : ℝ) := sat (2 - 2 * s.a) ((s.m - s.a) * z)

/-- Gap step near a lane: affine horizontal block a; affine vertical step m. -/
def bridge (s : Seed) (σ : ℝ) (p : R3) :=
  let z := σ * p 2
  vec (s.a * p 0 + s.cut z)
    (s.a * p 1 + fade (s.a * z + s.cut z) * (1 - s.a) * σ)
    (s.m * p 2)

theorem length_lane (hs : |σ| = 1) (hy : 0.8 < σ * p 1) :
    length p = σ * p 2 := by
  rw [length, depth, tilt_end hs (by linarith : 0.5 ≤ σ * p 1)]
  rcases sign_cases hs with rfl | rfl <;> ring

theorem gapMix_lane (hs : |σ| = 1) (hy : 0.8 < σ * p 1) :
    s.gapMix p = s.bridge σ p := by
  have he : s.dock p = s.a * (σ * p 2) + s.cut (σ * p 2) := by
    rw [dock, ferry, length_lane hs hy, limit, s.zoom_end hs hy, cut]
  have hx : s.limit (length p) (p 1) = s.cut (σ * p 2) := by
    rw [length_lane hs hy, limit, s.zoom_end hs hy, cut]
  have ht : s.a * p 2 + tilt (p 1) * ((s.zoom (p 1) - s.a) * length p) = s.m * p 2 := by
    rw [tilt_end hs (by linarith : 0.5 ≤ σ * p 1), s.zoom_end hs hy, length_lane hs hy]
    rcases sign_cases hs with rfl | rfl <;> ring
  simp [gapMix, bridge, wall, he, hx, ht, strip, clip_end hs hy.le]

theorem gapMix_lane_germ (hs : |σ| = 1) (hy : |p 1 - σ| ≤ 0.1) :
    s.gapMix =ᶠ[𝓝 p] s.bridge σ := by
  have hc : ContinuousAt (fun p : R3 => σ * p 1) p := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds (lane_le hs hy))] with q hq
  exact s.gapMix_lane hs hq

@[fun_prop] theorem cut_gev : GevreyAt s.cut y := by unfold cut; fun_prop
@[fun_prop] theorem bridge_gev (σ) : GevreyAt (s.bridge σ) p := by unfold bridge; fun_prop

theorem bridge_shape (σ p) : Shape (s.bridge σ) p s.a s.m where
  vertical := by
    have he : HasDerivAt (fun x => s.m * x) s.m (p 2) := by
      simpa using (hasDerivAt_id' (p 2)).const_mul s.m
    exact vertical_eq (s.bridge_gev _) he (fun _ => rfl)
  horizontal v hv := by
    apply along_affine (s.bridge_gev _)
    exact .of_forall fun _ => by apply vec_ext <;> simp [bridge, hv] <;> ring

theorem bridge_ratio (σ p) : Ratio (s.bridge σ) p (1 / s.b ^ 2) := by
  refine ⟨s.bridge_gev _, Eventually.of_forall fun q => ?_⟩
  have h := s.bridge_shape σ q
  rw [Ambient.detD, det_isotropic _ _ _ h.vertical h.horizontal]
  simpa [sq, mul_assoc] using s.mass

/-- Region to protect under volume repair: seams, gap returns, and lanes. -/
def fixed (s : Seed) : Set R3 :=
  {p | |p 0| = 1} ∪ {p | |s.wall p| ≤ 1} ∪ {p | p 1 ∈ lanes}

theorem closed_fixed : IsClosed s.fixed := by
  have hc : Continuous s.wall := (show LocallyGevrey _ from fun _ => s.wall_gev).continuous
  exact ((isClosed_eq (by fun_prop) continuous_const).union
    (isClosed_le hc.abs continuous_const)).union
    (closed_lanes.preimage (by fun_prop))

theorem fixed_ratio (h : s.Violent) (hp : p ∈ double.field) (hp' : p ∈ s.fixed) :
    Ratio s.gapMix p (1 / s.b ^ 2) := by
  rcases hp' with (hx | hb) | ⟨σ, hs, hy⟩
  · exact (s.cuff_ratio ..).congr (s.seam_near h hx hp.2.2)
  · exact s.gapMix_ratio_cross hp.1 hp.2.2 hb
  · exact (s.bridge_ratio ..).congr (s.gapMix_lane_germ hs hy)

end Seed

structure Craft (s : Seed) (g : Ribbon) (F : R3 → R3) : Prop
    extends Repair g s.gapMix F (1 / s.b ^ 2) s.fixed where
  wind : s.Violent
  angle : g.θ = tilt
  thin : g.ε ≤ 0.01

theorem Seed.craft (s : Seed) (h : s.Violent) : ∃ g F, Craft s g F := by
  have hd : 0 < 1 / s.b ^ 2 := one_div_pos.mpr (pow_pos s.b_pos 2)
  obtain ⟨g, hg, hε, F, hr⟩ := Ribbon.repair hd (fun _ _ => s.gapMix_gev) (s.plane_regular h)
    (fun _ => rfl) (fun _ => rfl) (fun _ hp => hp.2) s.closed_fixed
    (fun _ hp => s.fixed_ratio h hp.1)
  exact ⟨_, _, hr, h, hg, hε⟩

namespace Craft

variable {s : Seed} {g : Ribbon} {F : R3 → R3} (k : Craft s g F) {p : R3}
include k

theorem n : g.n p = depth p := by simp [Ribbon.n, depth, k.angle]

theorem shallow (hp : p ∈ g.field) : |depth p| ≤ 0.01 := by
  rw [← k.n]; exact hp.2.2.trans k.thin

theorem germ_lane (hp : p ∈ g.field) (hs : |σ| = 1) (hy : |p 1 - σ| ≤ 0.1) :
    F =ᶠ[𝓝 p] s.bridge σ :=
  (k.agree hp (.inr ⟨_, hs, hy⟩)).trans (s.gapMix_lane_germ hs hy)

theorem return_germ (hp : p ∈ g.field) (hb : |F p 0| ≤ 1) :
    slope ∘ F =ᶠ[𝓝 p] s.cross ∘ slope := by
  rw [k.horizontal] at hb
  exact ((k.agree hp (.inl (.inr hb))).fun_comp slope).trans
    (s.cross_near hp.1 (k.shallow hp) hb)

theorem return_eq (hp : p ∈ g.field) (hb : |F p 0| ≤ 1) :
    length (F p) = s.zoom (p 1) * length p ∧
      F p 1 = s.strip 1 (p 1) ∧ g.n (F p) = s.a * g.n p := by
  rw [k.n, k.n]
  exact Clasp.coords_eq_of_vec_eq (k.return_germ hp hb).self_of_nhds

theorem works : Works s g F where
  gev := k.gev
  det := k.det
  inj := k.inj
  seam hp hx := (k.agree hp (.inl (.inl hx))).trans (s.seam_near k.wind hx (k.shallow hp))
  bound _ hx := by
    rw [k.horizontal]
    exact s.wall_small hx
  back hp hb := by
    obtain ⟨-, hy, hz⟩ := k.return_eq hp hb
    rw [hy, hz, abs_mul, abs_of_pos s.a_pos]
    exact ⟨s.strip_small hp.2.1, (mul_le_mul_of_nonneg_left hp.2.2 s.a_pos.le).trans_lt
      (mul_lt_of_lt_one_left g.pos s.a_one)⟩

theorem return_lane (hp : p ∈ g.field) (hb : |F p 0| ≤ 1)
    (hs : |σ| = 1) (hy : |p 1 - σ| ≤ 0.1) :
    |F p 1 - σ| < 0.1 := by rw [(k.return_eq hp hb).2.1]; exact s.strip_lane hs hy

theorem returns : Returns g F lanes := by
  intro p hp
  rintro ⟨σ, hs, hy⟩ hb
  exact interior_lanes hs (k.return_lane hp hb hs hy)

theorem stamps {r M} (h : Model s g F r M) (hp : volumeCoordinates p ∈ lit g r lanes) :
    ∀ᶠ z in 𝓝 p, Stamp s M (fun _ => 0) (fun _ => s.m) z := by
  apply h.stamps (fun _ _ => .of_forall fun _ => ⟨rfl, rfl⟩) _ hp
  rintro y hy ⟨σ, hs, hσ⟩
  filter_upwards [(k.germ_lane hy hs hσ).eventuallyEq_nhds] with z e
  rw [e.self_of_nhds, s.sqrt_m]
  exact ⟨by simp [Seed.bridge]; ring,
    fun v => by rw [e.fderiv_eq]; exact (s.bridge_shape σ z).vertical v,
    fun v hv => by rw [e.fderiv_eq]; exact (s.bridge_shape σ z).horizontal v hv⟩

end Craft

end

/-! ## Flag propagation in the two-bridge ribbon -/

section

def bar (p : R3) := vec 1 0 (tilt (p 1))
def vane (p : R3) := vec (-tilt (p 1)) 0 (1 - tilt (p 1) ^ 2)

/-- Frame starting with the coordinate directions for length and depth. -/
def rod (p : R3) : Mat 3 3 :=
  (EuclideanSpace.proj 0).smulRight (bar p) +
    (EuclideanSpace.proj 1).smulRight (vane p) +
    (EuclideanSpace.proj 2).smulRight (vec 0 (-1) 0)

theorem rod_bar (p) : rod p (unitVec 0) = bar p := by simp [rod]

theorem rod_vane (p) : rod p (unitVec 1) = vane p := by simp [rod]

theorem rod_det (p) : (rod p).det = 1 := by
  rw [det_cols]
  simp [rod, bar, vane, vol, ax]
  ring

theorem rod_continuous : Continuous rod := by
  have hc : Continuous tilt := LocallyGevrey.continuous tilt_gev
  unfold rod bar vane
  fun_prop

theorem slope_bar (p t) :
    slope (p + t • bar p) = vec (length p + t) (p 1) (depth p) := by
  have hz : depth (p + t • bar p) = depth p := by simp [depth, bar]; ring
  rw [slope, length, hz]
  simp [bar, length]
  ring_nf

theorem slope_vane (p t) :
    slope (p + t • vane p) = vec (length p) (p 1) (depth p + t) := by
  have hz : depth (p + t • vane p) = depth p + t := by simp [depth, vane]; ring
  rw [slope, length, hz]
  simp [vane, length]
  ring_nf

namespace Craft
variable {s : Seed} {g : Ribbon} {F : R3 → R3} (k : Craft s g F) {p : R3}
include k

theorem act (hp : p ∈ g.field) (hb : |F p 0| ≤ 1) :
    Action s (fderiv ℝ F p) (rod p) (rod (F p)) s.m := by
  have ha : s.a ≤ s.m := by linarith [s.a_one, s.m_one]
  have hz := k.wind (p 1)
  unfold Action
  rw [s.rates_m]
  refine ⟨s.zoom (p 1), ⟨by linarith [s.a_one], s.zoom_upper _⟩, s.a, ⟨le_rfl, ha⟩,
    deriv (s.strip 1) (p 1), ⟨s.strip_lower zero_le_one _, ?_⟩, ?_, ?_⟩
  · have hh := (le_div_iff₀ (s.strip_pos zero_le_one _)).mp hz
    nlinarith [s.m_pos, s.a_one]
  · rw [← s.mass, Seed.zoom]
    have := s.strip_pos zero_le_one (p 1)
    field_simp
  simp only [rod_bar, rod_vane]
  obtain ⟨he, hy, hn⟩ := k.return_eq hp hb
  rw [k.n, k.n] at hn
  have near (v : R3) : ∀ᶠ t : ℝ in 𝓝 0, slope (F (p + t • v)) = s.cross (slope (p + t • v)) :=
    (show Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) by
      simpa using (show ContinuousAt (fun t : ℝ => p + t • v) 0 by fun_prop).tendsto).eventually
      (k.return_germ hp hb)
  constructor <;> apply along_affine (k.gev _ hp)
  · filter_upwards [near (bar p)] with t ht
    apply slope_injective
    rw [ht, slope_bar, smul_smul, slope_bar, he, hy, hn]
    simp [Seed.cross]; ring_nf
  · filter_upwards [near (vane p)] with t ht
    apply slope_injective
    rw [ht, slope_vane, smul_smul, slope_vane, he, hy, hn]
    simp [Seed.cross]; ring_nf

theorem tracks (r) : Tracks s g F r (fun _ => s.m) rod where
  continuous := rod_continuous.continuousOn
  det p _ := rod_det p
  one _ _ := s.m_one
  room_eq _ _ := rfl
  back _ hp hb := k.act hp hb.le

end Craft

end

/-! ## The primitive two-room model and its lifted step -/

def box (a : ℝ) : Set R3 := {p | p 0 ∈ Icc (-a) (4 + a) ∧ |p 1| ≤ a}

/-- A chosen realization. -/
structure TwoBridgeRealization (s : Seed) where
  g : Ribbon
  F : R3 → R3
  r : ℝ
  M : Motion
  craft : Craft s g F
  setup : Model s g F r M
  thin : s.m * (2 * r) < 1

namespace TwoBridgeRealization
variable {s : Seed} (T : TwoBridgeRealization s) {p : R3} {σ : ℝ}

def home := lit T.g T.r lanes

/-- Step lifted to circular coordinates. -/
def tip := print s T.M (fun _ => 0)

@[simp] theorem tip_z (p) : T.tip p 2 = s.m * p 2 := by simp [tip, print]

theorem compact_home : IsCompact T.home := compact_lit _ _ closed_lanes

theorem room_home (hs : |σ| = 1) (hp : p - pole σ ∈ ctube 1 1) :
    volumeCoordinates p ∈ T.home := by
  refine Or.inl ⟨_, hs, ?_⟩
  rw [pole, ← volumeCoordinates_sub]
  exact volumeCoordinates_mem_room hp

theorem box_home (hp : volumeCoordinates p ∈ T.home) : p ∈ box 1 := by
  rw [box]
  norm_num
  exact T.setup.box hp

theorem radius_home (hp : volumeCoordinates p ∈ T.home) : -π < p 1 :=
  (neg_lt_neg one_lt_pi).trans_le (abs_le.mp (T.box_home hp).2).1

theorem placed_near (hp : volumeCoordinates p ∈ T.home) :
    ∀ᶠ q in 𝓝 p, volumeCoordinates (T.tip q) = Flux.next T.M s.L (volumeCoordinates q) :=
  (T.craft.stamps T.setup hp).mono fun _ h => h.placed

theorem horizontal_near (hp : volumeCoordinates p ∈ T.home) :
    ∀ᶠ q in 𝓝 p, ∀ v : R3, v 2 = 0 → fderiv ℝ T.tip q v = s.a • v := by
  filter_upwards [T.craft.stamps T.setup hp] with q hq
  simpa only [tip, s.sqrt_m, Seed.a] using hq.horizontal

theorem maps_home : MapsTo (Flux.next T.M s.L) T.home (interior T.home) :=
  T.setup.mapsLit T.craft.works T.setup.toSmall T.craft.returns

theorem tip_room (hs : |σ| = 1) (hp : p - pole σ ∈ ctube 1 1) :
    T.tip =ᶠ[𝓝 p] fun q => pole σ + s.wind (q - pole σ) :=
  T.setup.print_room hs hp (.of_forall fun _ => rfl)

theorem room_small (hs : |σ| = 1) (hp : p - pole σ ∈ ctube 1 1) :
    T.tip p - pole σ ∈ ctube 0.304 0.304 := by
  rw [(T.tip_room hs hp).self_of_nhds, add_sub_cancel_left]
  exact s.wind_mem hp

theorem tip_box (hp : volumeCoordinates p ∈ T.home) : T.tip p ∈ box 0.304 := by
  rcases hp with ⟨σ, hs, hp⟩ | ⟨q, ⟨hq, _⟩, he⟩
  · obtain ⟨hx, hy⟩ := T.room_small hs (room_ctube hp)
    simp [pole] at hx hy
    refine ⟨⟨?_, ?_⟩, hy⟩ <;> rcases sign_cases hs with rfl | rfl <;> linarith [abs_le.mp hx]
  · change Flux.next T.M s.L (volumeCoordinates p) 0 ∈ _ ∧
      |level (Flux.next T.M s.L (volumeCoordinates p))| ≤ _
    rw [← he, T.setup.gap_eq hq, board_x]
    have hx := abs_lt.mp (T.setup.works.close hq)
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      (T.setup.small_out hq).abs_level.le.trans (by norm_num)⟩

theorem tip_gap (hp : p ∈ T.g.field) (hy : p 1 ∈ lanes) :
    T.tip (mount T.r p) = mount T.r (T.F p) := by
  apply print_eq (T.setup.gap_eq hp) (T.setup.small_out hp).radius
  obtain ⟨σ, hs, hy⟩ := hy
  rw [(T.craft.germ_lane hp hs hy).self_of_nhds]
  simp [mount, Seed.bridge]
  ring

theorem room_step (hs : |σ| = 1) (hp : p - pole σ ∈ ctube 1 1) :
    T.tip p - pole σ ∈ ctube 1 1 := by
  obtain ⟨hx, hy⟩ := T.room_small hs hp
  exact ⟨hx.trans (by norm_num), hy.trans (by norm_num)⟩

/-- Half of the positive lane followed by the corresponding room. -/
def half (σ : ℝ) : Set R3 :=
  {p | p - pole σ ∈ ctube 1 1} ∪ mount T.r ''
    (T.g.field ∩ {q | |q 1 - 1| ≤ 0.1 ∧ 0 ≤ σ * q 2})

theorem cut_sign (s : Seed) (hs : |σ| = 1) {z} (hz : 0 ≤ σ * z) : 0 ≤ σ * s.cut z := by
  have he : s.cut 0 = 0 := by rw [Seed.cut, mul_zero, sat_middle (by norm_num)]
  have hm : Monotone s.cut :=
    fun _ _ h => sat_mono s.sat_c (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr
      (s.a_one.le.trans s.m_one)))
  rcases sign_cases hs with rfl | rfl
  · rw [one_mul] at *; exact he ▸ hm hz
  · have := hm (show z ≤ 0 by linarith)
    linarith

theorem maps_half (hs : |σ| = 1) : MapsTo T.tip (T.half σ) (T.half σ) := by
  rintro q (hq | ⟨p, ⟨hp, hy, hz⟩, rfl⟩)
  · exact .inl (T.room_step hs hq)
  have hl : |(1 : ℝ)| = 1 := abs_one
  have e := (T.craft.germ_lane hp hl hy).self_of_nhds
  rw [T.tip_gap hp ⟨_, hl, hy⟩]
  rcases le_or_gt |T.F p 0| 1 with hb | hb
  · have hk := T.craft.works.back hp hb
    refine .inr ⟨_, ⟨⟨hb, hk.1.le, hk.2.le⟩, (T.craft.return_lane hp hb hl hy).le, ?_⟩, rfl⟩
    rw [e]
    change 0 ≤ σ * (s.m * p 2)
    rw [mul_left_comm]
    exact mul_nonneg s.m_pos.le hz
  refine .inl ⟨?_, ?_⟩
  · have he : T.F p 0 = s.a * p 0 + s.cut (p 2) := by simp [e, Seed.bridge]
    have hseg : |s.a * p 0| ≤ 1 := by
      rw [abs_mul, abs_of_pos s.a_pos]
      exact ProductBound.le_one s.a_one.le (abs_nonneg _) hp.1
    simp [mount, pole]
    have hx := abs_lt.mp (T.craft.works.close hp)
    have hm := cut_sign s hs hz
    rw [abs_le] at hseg ⊢
    rcases lt_abs.mp hb with h | h <;> rcases sign_cases hs with rfl | rfl <;>
      constructor <;> linarith [hx.1, hx.2, hseg.1, hseg.2]
  · simp [mount, pole]
    simpa using (T.setup.small_out hp).1.le.trans (by norm_num : (0.3 : ℝ) ≤ 1)

theorem thick_half (hp : p ∈ T.half σ) (hz : 1 ≤ s.m * |p 2|) :
    p - pole σ ∈ ctube 1 1 := by
  rcases hp with hp | ⟨y, ⟨hy, -⟩, rfl⟩
  · exact hp
  change 1 ≤ s.m * |T.r * y 2| at hz
  rw [abs_mul, abs_of_pos T.setup.pos] at hz
  have := T.thin
  rw [mul_comm 2 T.r] at this
  exact (this.not_ge <| hz.trans <| mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (field_z hy) T.setup.pos.le) s.m_pos.le).elim

@[simp] theorem iterate_z (n : ℕ) (p) : T.tip^[n] p 2 = s.m ^ n * p 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', tip_z, ih, pow_succ', mul_assoc]

theorem traverse : ∀ᶠ p in 𝓝 (vec 2 T.r 0), volumeCoordinates p ∈ T.home ∧
    ∀ (σ : ℝ), |σ| = 1 → ∀ n : ℕ, 1 ≤ σ * (s.m ^ n * p 2) →
      T.tip^[n] p - pole σ ∈ ctube 0.304 0.304 := by
  let q := vec 0 1 0
  have hq : ∀ᶠ y in 𝓝 q, y ∈ T.g.field ∧ |y 1 - 1| ≤ 0.1 ∧ |mount T.r y 2| < 1 := by
    have hx : ∀ᶠ y in 𝓝 q, |y 0| < 1 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [q])
    have hy : ∀ᶠ y in 𝓝 q, |y 1 - 1| < 0.1 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num [q])
    have hn : ∀ᶠ y in 𝓝 q, |T.g.n y| < T.g.ε :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
        (by simpa [q, Ribbon.n] using T.g.pos)
    have hz : ∀ᶠ y in 𝓝 q, |mount T.r y 2| < 1 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [mount, q])
    filter_upwards [hx, hy, hn, hz] with y hx hy hn hz
    exact ⟨⟨hx.le, abs_le.mpr (by constructor <;> linarith [abs_lt.mp hy]), hn.le⟩, hy.le, hz⟩
  rw [show vec 2 T.r 0 = mount T.r q by simp [q, mount],
    ← (ratio_mount ..).map (pow_ne_zero _ T.setup.pos.ne'), eventually_map]
  filter_upwards [hq] with y hy
  refine ⟨.inr ⟨y, ⟨hy.1, 1, abs_one, hy.2.1⟩, rfl⟩, ?_⟩
  intro σ hs n hn
  have hp : mount T.r y ∈ T.half σ := by
    refine .inr ⟨y, ⟨hy.1, hy.2.1, ?_⟩, rfl⟩
    change 1 ≤ σ * (_ * (T.r * y 2)) at hn
    rw [mul_left_comm, mul_left_comm σ] at hn
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
      (zero_le_one.trans hn) (pow_pos s.m_pos n)) T.setup.pos
  have ha := hn.trans (le_abs_self _)
  rw [abs_mul, hs, one_mul, ← T.iterate_z] at ha
  cases n with
  | zero => exact (hy.2.2.not_ge ha).elim
  | succ n =>
    rw [Function.iterate_succ_apply', tip_z, abs_mul, abs_of_pos s.m_pos] at ha
    rw [Function.iterate_succ_apply']
    exact T.room_small hs (T.thick_half ((T.maps_half hs).iterate n hp) ha)

end TwoBridgeRealization

theorem Craft.realize {s g F} (k : Craft s g F) :
    ∀ᶠ r in 𝓝[>] 0, ∃ T : TwoBridgeRealization s, T.g = g ∧ T.r = r := by
  have ht : ∀ᶠ r in 𝓝 (0 : ℝ), s.m * (2 * r) < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  filter_upwards [k.works.model, eventually_nhdsWithin_of_eventually_nhds ht] with r hr ht
  obtain ⟨M, hM⟩ := hr
  exact ⟨⟨_, _, _, _, k, hM, ht⟩, rfl, rfl⟩

theorem Seed.rig (s : Seed) (h : s.Violent) : Nonempty (TwoBridgeRealization s) := by
  obtain ⟨_, _, k⟩ := s.craft h
  obtain ⟨_, T, -⟩ := k.realize.exists
  exact ⟨T⟩

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes

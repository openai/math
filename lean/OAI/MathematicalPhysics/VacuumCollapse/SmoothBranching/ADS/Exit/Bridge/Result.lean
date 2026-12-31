module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APISpan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIShip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APICoreRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Capsule
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bridge.Float
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend.BridgeSeparator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Span
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchFloating
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bridging to the leg

Exit assembly (ADd–ADe, also fold variant and ADS).

`CrossingAPI` (continuous cap families) and `RunAD` (propagation
from inlet, reaching an exit slab with marker and signal comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bridge

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Ultra Canvas
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Board: Constructing the exit chart

Combine lane and exterior solutions, using the germ agreements and
lane retention. Get validity, variation, formulas for reading.
Also handle updates, collecting the agreements needed to actually
sew this slab to a piece.
-/

section Board

structure Steps (k j n : ℕ∞ω) : Prop where
  low : 100 ≤ k
  shift : k + 1 ≤ j
  room : j + 100 ≤ n
  high : n ≤ ∞

namespace Steps

variable {k j n : ℕ∞ω} (h : Steps k j n)
include h

lemma kj : k ≤ j := le_self_add.trans h.shift
lemma jn : j ≤ n := le_self_add.trans h.room
lemma kn : k ≤ n := h.kj.trans h.jn
lemma upper : k ≤ ∞ := h.kn.trans h.high
lemma thirty : 30 ≤ k := le_trans (by norm_num) h.low
lemma two : 2 ≤ k := le_trans (by norm_num) h.low
lemma one : 1 ≤ j := one_le_two.trans (h.two.trans h.kj)
lemma mid : 32 ≤ j := le_trans (by norm_num) (h.low.trans h.kj)

end Steps

def curtain (M : Model) (e : ℝ) (p : V 4) :=
  Real.smoothTransition ((slip p - M.sl.early) / e + 1 / 2)

variable [Request] [Design] [Moment]

def cabin (M : Model) (e R : ℝ) (ext : Rep) (f : Rig) (X : V 4 → V 4) : Cabin :=
  ⟨R, fun p =>
    curtain M e p • coat m (Coord.pullback X f.phys) p +
    (1 - curtain M e p) • dilate m ext p⟩

/-- Real-variable setup, after the choice to trim and stop.
Orders: k output, j for chart, n for fields. -/
structure Board (M : Model) (d : Bend) (b : Band) (k j n : ℕ∞ω)
    (ρ a e R : ℝ) (ext : Rep) (f : Rig) (X : V 4 → V 4) (L : Set (V 4)) : Prop
    extends Phase M d b ρ a e R where
  order : Steps k j n
  earlyR : Early R
  compact : IsCompact M.K
  reach : Reach R d.anchor ext
  agree : d.Agree M.sl ρ R f (Align.corePhysical ext)
  regular : ∀ p ∈ M.Room ρ, ∀ᶠ q in 𝓝 p, f.Regular n q
  pier : PierOK M j ρ a R f X
  stop : Stopped M d n ρ e R f m X L

variable {M : Model} {d : Bend} {b : Band} {k j n : ℕ∞ω}
  {ρ a e R : ℝ} {ext y : Rep} {f : Rig} {X : V 4 → V 4} {L : Set (V 4)}
  {p : V 4} {x : V 3}

local notation "c" => cabin M e R ext f X

section
omit [Request] [Design] [Moment]

lemma curtain_left (he : 0 < e) (hu : slip p < M.sl.early - e) :
    ∀ᶠ q in 𝓝 p, curtain M e q = 0 := by
  have hc : ContinuousAt slip p := continuous_ret.continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hu)] with q (hq : slip q < _)
  apply Real.smoothTransition.zero_of_nonpos
  rw [← le_sub_iff_add_le, div_le_iff₀ he]
  linarith only [hq, he]

lemma curtain_right (he : 0 < e) (hu : M.sl.early + e < slip p) :
    ∀ᶠ q in 𝓝 p, curtain M e q = 1 := by
  have hc : ContinuousAt slip p := continuous_ret.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hu)] with q (hq : M.sl.early + e < slip q)
  apply Real.smoothTransition.one_of_one_le
  rw [← sub_le_iff_le_add, le_div_iff₀ he]
  linarith only [hq, he]

lemma curtain_cd (hx : sp p ≠ 0) : ContDiffAt ℝ ∞ (curtain M e) p := by
  have hc : ContDiffAt ℝ ∞ slip p :=
    (contDiffAt_apply _ _ _ _).sub ((contDiffAt_rad hx).comp p contDiff_sp.contDiffAt)
  exact Real.smoothTransition.contDiff.contDiffAt.comp p
    (((hc.sub contDiffAt_const).div_const _).add contDiffAt_const)

lemma phys_sliced (hv : Sliced (f.g p)) (hp : 0 < f.Ω p) : Sliced (f.phys p) :=
  hv.smul (sq_pos_of_pos (inv_pos.mpr hp))

lemma phys_regular (hv : ∀ᶠ q in 𝓝 p, f.Regular n q) (hp : 0 < f.Ω p) :
    ∀ᶠ q in 𝓝 p, Coord.IsMetricAt n f.phys q := by
  have ho := hv.self_of_nhds.cd_Ω.continuousAt.eventually (lt_mem_nhds hp)
  have hs : ∀ᶠ q in 𝓝 p, Sliced (f.phys q) := by
    filter_upwards [hv, ho] with q vr vq using phys_sliced vr.sliced vq
  filter_upwards [hv, eventually_eventually_nhds.mpr hs, ho] with q vr hs (hq : 0 < f.Ω q)
  exact ⟨((vr.cd_Ω.inv hq.ne').pow 2).smul vr.cd_g,
    hs.mono fun _ h => h.isSymm, hs.self_of_nhds.det_ne⟩

end

lemma interior_near (hp : m * rad (sp p) < π / 2) :
    ∀ᶠ q in 𝓝 p, m * rad (sp q) < π / 2 :=
  (continuous_const.mul (continuous_rad.comp continuous_sp)).continuousAt.eventually
    (gt_mem_nhds hp)

lemma phys_congr {f g : Rep} (he : f =ᶠ[𝓝 p] g) :
    phys m f =ᶠ[𝓝 p] phys m g :=
  he.mono fun _ h => by rw [phys, phys, h]

namespace Board

variable (h : Board M d b k j n ρ a e R ext f X L)
include h

lemma lane_at (hp : p ∈ (c).slab b) (hu : M.sl.early - e ≤ slip p) :
    p ∈ M.Lane a R :=
  h.lane hp.2.1 hp.2.2 hu

lemma inside (hp : p ∈ (c).slab b) (hu : M.sl.early - e ≤ slip p) :
    m * rad (sp p) < π / 2 :=
  h.earlyR.inner (h.little' hp.2.1 hu)

lemma overlap (hp : p ∈ (c).slab b) (hu : M.sl.early - e ≤ slip p)
    (hv : slip p ≤ M.sl.early + e) :
    coat m (Coord.pullback X f.phys) =ᶠ[𝓝 p] dilate m ext ∧
    (c).g =ᶠ[𝓝 p] dilate m ext := by
  have hmatch := (h.match_germ h.agree h.pier h.order.one hp.2.1 hp.2.2 hu hv).2
  have hc : coat m (Coord.pullback X f.phys) =ᶠ[𝓝 p] dilate m ext := by
    filter_upwards [hmatch, interior_near (h.inside hp hu)] with q he hi
    rw [coat, he]; exact coat_phys m_pos hi
  refine ⟨hc, ?_⟩
  filter_upwards [hc] with q he
  simp only [cabin, he, ← add_smul, add_sub_cancel, one_smul]

lemma outer (hp : p ∈ (c).slab b) (hv : slip p ≤ M.sl.early + e) :
    (c).g =ᶠ[𝓝 p] dilate m ext := by
  rcases lt_or_ge (slip p) (M.sl.early - e) with hu | hu
  · filter_upwards [curtain_left h.pos hu] with q he
    simp only [cabin, he, zero_smul, sub_zero, one_smul, zero_add]
  · exact (h.overlap hp hu hv).2

lemma inner (hp : p ∈ (c).slab b) (hu : M.sl.early - e ≤ slip p) :
    (c).g =ᶠ[𝓝 p] coat m (Coord.pullback X f.phys) := by
  rcases lt_or_ge (M.sl.early + e) (slip p) with hv | hv
  · filter_upwards [curtain_right h.pos hv] with q he
    simp only [cabin, he, one_smul, sub_self, zero_smul, add_zero]
  · obtain ⟨hc, hg⟩ := h.overlap hp hu hv
    exact hg.trans hc.symm

lemma inner_phys (hp : p ∈ (c).slab b) (hu : M.sl.early - e ≤ slip p) :
    (c).physical =ᶠ[𝓝 p] Coord.pullback X f.phys :=
  (phys_congr (h.inner hp hu)).trans
    ((interior_near (h.inside hp hu)).mono fun _ h => phys_coat m_pos h)

lemma outer_sound (hp : p ∈ (c).slab b) (hv : slip p ≤ M.sl.early + e) :
    Sound ∞ (dilate m ext) p :=
  h.reach p hp.1 (five_of_mem h.R_pos.le hp.2.1)
    (h.cut.wide.trans (h.remote hp.2.1 hv)).le

lemma hits (hp : p ∈ M.Lane a R) :
    X p ∈ M.Room ρ ∧ 0 < f.Ω (X p) := by
  have hc := h.pier.chart p hp
  exact ⟨interior_subset hc.1, lt_of_lt_of_le (pow_pos (inv_pos.mpr h.R_pos) _) hc.2.1⟩

lemma placement (hp : p ∈ M.Lane a R) :
    ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ (k + 1) X q ∧ (jacmat X q).det ≠ 0 ∧
      Coord.IsMetricAt k f.phys (X q) ∧
      Coord.IsMetricAt k (Coord.pullback X f.phys) q := by
  obtain ⟨hx, ho⟩ := h.hits hp
  have hm := phys_regular (h.regular _ hx) ho
  obtain ⟨hc, hd, -⟩ := (h.pier.chart p hp).2.2
  have hc₀ := hc.self_of_nhds
  filter_upwards [hc,
    (hc₀.jacmat h.order.shift).continuousAt.matrix_det.eventually_ne hd,
    hc₀.continuousAt.eventually hm] with q hc hd hm
  have hf := hc.of_le h.order.shift
  have hg := hm.of_le h.order.kn
  exact ⟨hf, hd, hg, hg.pullback hf hd⟩

lemma inner_sound [API] [CurvatureAPI] (hp : p ∈ (c).slab b)
    (hw : M.sl.early + e ≤ slip p) :
    Sound k (coat m (Coord.pullback X f.phys)) p := by
  have hu : M.sl.early - e ≤ slip p := by linarith only [hw, h.pos]
  have hl := h.lane_at hp hu
  have hf := h.placement hl
  have hg := hf.self_of_nhds.2.2.2
  have hs := hg.contDiffAt.continuousAt.eventually_sliced
    (h.pier.chart p hl).2.2.2.2.1 hg.eventually_isSymm
  have hv := hf.self_of_nhds.1.continuousAt.eventually (h.stop.slab p
    (h.retained hp.2.1 hp.2.2 hw))
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [eventually_eventually_nhds.mpr hf, eventually_eventually_nhds.mpr hs,
    interior_near (h.inside hp hu), hv] with q hf hs hi hv
  refine API.valid_coat m_pos h.order.two h.order.upper hi
    (hf.mono fun _ h => h.2.2.2.contDiffAt) hs ?_
  obtain ⟨hc, hd, hg, -⟩ := hf.self_of_nhds
  have hk : (3 : ℕ∞ω) ≤ k + 1 :=
    le_trans (by norm_num) (h.order.thirty.trans le_self_add)
  rw [(hg.of_le h.order.two).ricci_pullback (hc.of_le hk) hd, Coord.pullback, hv, smul_pull]
  rfl

lemma ok [API] [CurvatureAPI] : (c).Ok b k ext where
  R_pos := h.R_pos
  agree p hp hu :=
    h.outer hp (by change slip p ≤ _ at hu; linarith only [hu, h.early, h.pos])
  valid p hp := by
    rcases le_total (slip p) (M.sl.early + e) with hv | hv
    · exact ((h.outer_sound hp hv).low h.order.two h.order.upper).congr (h.outer hp hv).symm
    · exact (h.inner_sound hp hv).congr (h.inner hp (by linarith only [hv, h.pos])).symm

section Variation

variable {ι : Type*} {l : Filter ι} {F : ι → Rig} {Y : ι → V 4 → V 4}

omit h [Request] [Design] [Moment] in
lemma jac_tends (hy : TendsCAt ∞ l Y X p) :
    TendsCAt ∞ l (fun i => jacmat (Y i)) (jacmat X) p := by
  let matrix (L : V 4 →L[ℝ] V 4) : Mat 4 4 := Matrix.of fun i j => L (Pi.single j 1) i
  exact (hy.fderiv_right (m := ∞) (by simp)).post (g := matrix)
    (contDiffAt_matrix.mpr (fun i j =>
      contDiffAt_pi.mp (contDiffAt_id.clm_apply contDiffAt_const) i))

lemma pulled_tends [API] (hp : p ∈ M.Lane a R)
    (hv : Varies M ρ l F f)
    (hy : TendsCAt ∞ l Y X p) :
    TendsCAt ∞ l (fun i => coat m (Coord.pullback (Y i) (F i).phys))
      (coat m (Coord.pullback X f.phys)) p := by
  obtain ⟨hm, ho⟩ := h.hits hp
  have hf : TendsCAt ∞ l (fun i => (F i).phys) f.phys (X p) :=
    (hv _ hm).1.post
      (((CEFE.cd_rawIΩ contDiffAt_id).inv ho.ne').pow 2 |>.smul (CEFE.cd_rawmetric contDiffAt_id))
  have hg : TendsCAt ∞ l (fun i => Coord.pullback (Y i) (F i).phys)
      (Coord.pullback X f.phys) p :=
    ((hy.andThen hf).prodMk (jac_tends hy)).post (contDiffAt_id.fst.pull contDiffAt_id.snd)
  have hc : ContDiffAt ℝ ∞ (factor m) p :=
    API.smooth_factor.contDiffAt.comp p (contDiffAt_const.prodMk contDiffAt_id)
  exact (hc.pow 2).tendsCAt.smul hg

omit h [Request] [Design] [Moment] in
lemma zero_branch {w : V 4 → ℝ} (hw : ∀ᶠ q in 𝓝 p, w q = 0)
    {G : ι → Rep} {g : Rep} :
    TendsCAt ∞ l (fun i q => w q • G i q) (fun q => w q • g q) p :=
  (tendsCAt_fixed («c» := (0 : Mat 4 4))).congr
    ((tendsto_snd.eventually hw).mono fun _ h => by rw [h, zero_smul])
    (hw.mono fun _ h => by simp only [h, zero_smul])

lemma varies [API] (hp : p ∈ (c).slab b)
    (hv : Varies M ρ l F f)
    (hy : p ∈ M.Lane a R → TendsCAt ∞ l Y X p) :
    TendsCAt ∞ l (fun i => (cabin M e R ext (F i) (Y i)).g) (c).g p := by
  have hc : ContDiffAt ℝ ∞ (curtain M e) p := by
    rcases lt_or_ge (M.sl.early + e) (slip p) with hw | hw
    · exact contDiffAt_const.congr_of_eventuallyEq (curtain_right h.pos hw)
    · exact curtain_cd (rad_pos_iff.mp ((half_pos h.R_pos).trans (h.remote hp.2.1 hw)))
  apply TendsCAt.add
  · rcases lt_or_ge (slip p) (M.sl.early - e) with hu | hu
    · exact zero_branch (curtain_left h.pos hu)
    · have hl := h.lane_at hp hu
      exact hc.tendsCAt.smul (h.pulled_tends hl hv (hy hl))
  · rcases lt_or_ge (M.sl.early + e) (slip p) with hw | hw
    · exact zero_branch ((curtain_right h.pos hw).mono fun _ h => sub_eq_zero.mpr h.symm)
    · have hd := (h.outer_sound hp hw).self_of_nhdsWithin hp.1
      exact ((contDiffAt_const.sub hc).smul hd.cd).tendsCAt

end Variation
end Board

/-! ### Preparing to sew -/

def width : ℝ := π / 2 / m

lemma width_pos : 0 < width := div_pos Real.pi_div_two_pos m_pos

lemma width_eq : m * width = π / 2 :=
  mul_div_cancel₀ _ m_pos.ne'

lemma le_width {r : ℝ} : r ≤ width ↔ m * r ≤ π / 2 :=
  le_div_iff₀' m_pos

lemma lt_width {r : ℝ} : r < width ↔ m * r < π / 2 :=
  lt_div_iff₀' m_pos

namespace Board

variable (h : Board M d b k j n ρ a e R ext f X L)
include h

lemma fit : d.Fit M R width L where
  ok := h.bend
  cut := h.cut.good
  size := by
    apply lt_width.mpr
    have : m * (8 * R) < π / 2 := h.earlyR.macro_lt.trans
      (r0_lt_h.trans <| h_lt_d.trans <| d_lt_one.trans_le (by linarith only [Real.two_le_pi]))
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ m_pos.le) this
    linarith only [h.cut.good.mem.2, h.R_pos]
  compact := h.compact
  above := fun _ hp => (h.stop.mem _ hp).2.1
  bottom := h.stop.bottom

lemma widen (hp : p ∈ (c).seam b) : p ∈ (c).slab b :=
  Cabin.seam_subset h.R_pos.le h.band.pos.le hp

lemma core_seam (hp : p ∈ d.inner R ((c).seam b)) : p ∈ M.Lane a R :=
  h.lane_at (h.widen hp.1) (h.lower hp.1.2.1 hp.2)

lemma marker_sub : d.inner R ((c).seam b) ⊆ M.Marker d e R :=
  fun _ hp => h.marker hp.1.2.1 hp.1.2.2 hp.2

lemma located : d.Located R width L ((c).seam b) X where
  loc _ hp := ⟨hp.2.1, le_width.mpr hp.1⟩
  maps := fun _ hp => h.stop.marker _ (h.marker_sub hp)
  inj := h.stop.injOn.mono h.marker_sub
  cont _ hp := (h.placement (h.core_seam hp)).self_of_nhds.1.continuousAt
  below _ hp := h.stop.below _ (h.marker_sub hp)
  pos _ hp hr := h.stop.pos _ (h.marker_sub ⟨hp, hr.le⟩) hr
  edge p hp hr := by
    have hq := h.widen hp
    refine ⟨h.stop.seat _ (h.marker_sub ⟨hp, hr.le⟩) hr, ?_⟩
    exact (h.match_germ h.agree h.pier h.order.one hq.2.1 hq.2.2
      (h.lower hp.2.1 hr.le) (h.upper hp.2.1 hr.ge)).1

lemma wedge_short (hp : p ∈ d.wedge R width) : |p 0| ≤ 5 * R :=
  (abs_of_nonneg (h.bend.origin.trans hp.2.1.1)).trans_le
    (hp.2.1.2.trans (by linarith only [h.R_pos]))

lemma outer_marker (hy : Move ext y)
    (hp : p ∈ (c).seam b) (hr : d.cut R ≤ rad (sp p)) :
    (c).over y =ᶠ[𝓝 p] dilate m y :=
  over_eq hy hp.1 (h.earlyR.short (five_of_mem h.R_pos.le (h.widen hp).2.1)).le
    (h.outer (h.widen hp) (h.upper hp.2.1 hr))

lemma inner_marker (hp : p ∈ d.inner R ((c).seam b)) :
    phys m ((c).over y) =ᶠ[𝓝 p] Coord.pullback X f.phys := by
  have hu := h.lower hp.1.2.1 hp.2
  have hs := h.widen hp.1
  have hi := h.earlyR.small (h.little' hs.2.1 hu)
  exact (phys_congr (Cabin.over_inner (by linarith only [hi, r0_pos]))).trans
    (h.inner_phys hs hu)

lemma seam_radius (hp : p ∈ d.seam R) : rad (sp (d.esc p)) ≤ 8 * R := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [h.bend.sp_esc_seat hx.1]
  linarith only [hx.2, h.cut.good.mem.2, h.R_pos]

lemma meets (hy : Move ext y) (hp : p ∈ d.seam R) :
    f.phys =ᶠ[𝓝 p] Coord.pullback d.esc (Align.corePhysical y) := by
  have hs := phys_congr (h.earlyR.same hy (h.wedge_short (h.fit.seam_maps hp)) (h.seam_radius hp))
  obtain ⟨x, hx, rfl⟩ := hp
  filter_upwards [h.agree.seam _ ⟨hx.1, hx.2.trans h.cut.good.mem.2.le⟩,
    (h.bend.esc_diff hx.1).continuousAt.eventually hs] with q hq he
  have : Align.corePhysical y (d.esc q) = Align.corePhysical ext (d.esc q) := he
  rw [Coord.pullback, this]
  exact hq.2

lemma wing_alive [API] (hy : Move ext y) :
    Alive m k (dilate m y) (d.wedge R width) :=
  ⟨m_pos, h.order.two, h.order.upper, fun _ hp => le_width.mp hp.1.2,
    fun _ hp => (h.reach.move h.earlyR hy _ (le_width.mp hp.1.2) (h.wedge_short hp)
      hp.1.1).low h.order.two h.order.upper⟩

variable [API] [CurvatureAPI]

lemma port_props (hy : Move ext y) :
    Alive m k ((c).over y) ((c).seam b) ∧ ((c).port b y).Ok k :=
  over_port h.cut.toLate h.earlyR h.ok h.order.two h.order.upper hy

end Board

end Board

/-!
## Labels: Labels, sliced overlap, data and clock helpers for sewing

Differential-geometric arguments in real variables.
-/

section Labels

lemma data_congr [SurfaceAPI] {M : Mfd 4} {g g' : Lor M} {σ σ' : V 3 → M} {x : V 3}
    (hg : g.cone =ᶠ[𝓝 (σ x)] g'.cone) (he : σ =ᶠ[𝓝 x] σ') :
    g.data σ x = g'.data σ' x := by
  simp only [Lor.data]
  rw [Lor.first_congr (M := flat 3) (f := σ) hg he, Lor.dataK_congr (M := flat 3) (f := σ) hg he]

section Sliced

variable {μ : ℝ} {k : ℕ∞ω} {W X : Wall (flat 4)} {G H : Rep}
  {p : V 4} {t : ℝ} {x : V 3} {K : Set (V 4)}

/-- An interior point with a sliced representative (physical, in units μ). -/
structure Here (μ : ℝ) (k : ℕ∞ω) (W : Wall (flat 4)) (G : Rep) (p : V 4) : Prop where
  pos : 0 < μ
  inner : 0 < W.Ω p
  around : W.Around k {p}
  cont : ContinuousAt G p
  sliced : ∀ᶠ q in 𝓝 p, Sliced (G q)
  cone : ∀ᶠ q in 𝓝 p, W.g.cone q = Cone.ofSlice (μ ^ 2 • G q)

namespace Here

lemma interiorPt (h : Here μ k W G p) : p ∈ interior (W.region k) :=
  h.around.region.interior_iff.mpr ⟨h.around.subset_region rfl, h.inner⟩

lemma data [SecondAPI] [SurfaceAPI] (h : Here μ k W G (tx t x)) :
    W.g.data (tx t) x = (Coord.sliceData G t).scale μ x := by
  rw [← Coord.sliceData_smul h.pos]
  have he : W.g.cone =ᶠ[𝓝 (tx t x)] (Lor.ofSlice (μ ^ 2 • G)).cone := h.cone
  rw [data_congr (M := flat 4) (σ := tx t) he .rfl]
  have hs : Sliced ((μ ^ 2 • G) (tx t x)) :=
    h.sliced.self_of_nhds.smul (sq_pos_of_pos h.pos)
  simp only [Lor.data, Coord.sliceData, Lor.dataK, Lor.ofSlice_normal_tx _ _ _ hs,
    Lor.flat_first, Lor.flat_second, Coord.slice_pullback]
  rfl

/-- Copy criterion when the seam stays in the interior. -/
lemma copy_of_interior {M N : Mfd 4} {W : Wall M} {X : Wall N} {U : Set M} {V : Set N}
    (hW : W.Local k U) (hX : X.Local k V) {K : Set M} {f : M → N}
    (hc : IsCompact K) (hi : InjOn f K)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ interior U ∧ f y ∈ interior V ∧ CdAt M N (k + 1) f y ∧
      (jac M N f y).det ≠ 0 ∧ (X.g.cone (f y)).pull (jac M N f y) = W.g.cone y) :
    W.Copy X k K f := by
  have obtainO {P : M → Prop} (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
      ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ y ∈ O, P y :=
    ⟨interior {y | P y}, isOpen_interior, fun _ hx => mem_interior_iff_mem_nhds.mpr (h _ hx),
      fun _ hy => interior_subset hy⟩
  obtain ⟨O, ho, hk, hm⟩ := obtainO hp
  have hw := hW.mono (U' := O) ⟨fun _ hy => interior_subset (hm _ hy).1,
    fun _ hy => mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)⟩
  apply Wall.Imm.copy _ hw hX hk hc hi
  have hn : ∀ y ∈ W.face O, False :=
    fun _ hy => (hW.pos (hm _ hy.1).1).ne' hy.2
  have cd : CdOn M N (k + 1) f O := fun _ hy => (hm _ hy).2.2.1.cdWithinAt
  have det := fun y (hy : y ∈ O) => (hm _ hy).2.2.2.1
  refine ⟨⟨O, ho, subset_rfl, cd⟩, det, ?_, fun _ hy => (hn _ hy).elim, fun _ hy => (hn _ hy).elim⟩
  rw [ho.interior_eq]
  exact ⟨ho, fun _ hy => (hm _ hy).2.1, cd, fun _ hy => (hm _ hy).2.2.2.2, det⟩

lemma copy {F : V 4 → V 4} {v : V 4} (hw : Here μ k W G p) (hx : Here μ k X H (F p))
    (hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ (k + 1) F q)
    (hd : (jacmat F p).det ≠ 0)
    (he : G =ᶠ[𝓝 p] Coord.pullback F H)
    (ht : (Cone.ofSlice (G p)).time v) (hv : 0 < (jacmat F p *ᵥ v) 0) :
    W.Copy X k {p} F := by
  apply copy_of_interior hw.around.region hx.around.region isCompact_singleton
    (injOn_singleton _ _)
  intro p' hp
  rw [show p' = p from hp]
  obtain ⟨hn, hv₀⟩ := (Cone.ofSlice_time _ _).mp ht
  have ca := hc.self_of_nhds.continuousAt
  have cj := (hc.self_of_nhds.jacmat le_rfl).continuousAt
  have cb := hw.cont.bil (continuousAt_const (y:=v)) (continuousAt_const (y:=v))
  have cv : ContinuousAt (fun q => (jacmat F q *ᵥ v) 0) p :=
    (continuous_apply 0).continuousAt.comp (cj.matrix_mulVec continuousAt_const)
  filter_upwards [isOpen_interior.eventually_mem hw.interiorPt,
    ca.eventually (isOpen_interior.eventually_mem hx.interiorPt), hc,
    cj.matrix_det.eventually_ne hd, cb.eventually (gt_mem_nhds hn),
    cv.eventually (lt_mem_nhds hv), he, hw.sliced, ca.eventually hx.sliced,
    hw.cone, ca.eventually hx.cone] with q iw ix cq dq nq vq eq sw sx ew ex
  refine ⟨iw, ix, (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr cq, dq, ?_⟩
  rw [ex, ew]
  have pos := sq_pos_of_pos hw.pos
  have pullEq : pull (μ ^ 2 • H (F q)) (jacmat F q) = μ ^ 2 • G q := by rw [smul_pull, eq]; rfl
  have neg : bil (μ ^ 2 • G q) v v < 0 := by
    rw [smul_bil]
    exact mul_neg_of_pos_of_neg pos nq
  apply ((sx.smul pos).good.pull dq).eq_of_time (sw.smul pos).good pullEq _
    ((Cone.ofSlice_time _ _).mpr ⟨neg, hv₀⟩)
  apply (Cone.ofSlice_time _ _).mpr
  refine ⟨?_, vq⟩
  rw [← bil_pull, pullEq]
  exact neg

end Here

lemma here_core {f : Rig} {n : ℕ∞ω} (hm : 0 < μ)
    (ha : (f.wall μ).Around k K) (hp : p ∈ K)
    (hv : ∀ᶠ q in 𝓝 p, f.Regular n q) (ho : 0 < f.Ω p) :
    Here μ k (f.wall μ) f.phys p := by
  have oo := hv.self_of_nhds.cd_Ω.continuousAt.eventually (lt_mem_nhds ho)
  refine ⟨hm, div_pos ho hm, ha.mono (singleton_subset_iff.mpr hp),
    (phys_regular hv ho).self_of_nhds.contDiffAt.continuousAt, ?_, ?_⟩
  · filter_upwards [oo, hv] with q oq vq using phys_sliced vq.sliced oq
  · filter_upwards [oo] with q (oq : 0 < f.Ω q)
    have pos := div_pos oq hm
    change (Cone.ofSlice (f.g q)).scale
        (if 0 < f.Ω q / μ then ((f.Ω q / μ) ^ 2)⁻¹ else 1) =
      Cone.ofSlice (μ ^ 2 • ((f.Ω q)⁻¹ ^ 2 • f.g q))
    rw [ite_eq_left pos, ← Cone.ofSlice_smul (by positivity), smul_smul, div_pow, inv_div, inv_pow,
      div_eq_mul_inv]

lemma here_canvas [API] (h : Alive μ k G K) (hp : p ∈ K) (hi : μ * rad (sp p) < π / 2) :
    Here μ k (wall μ G) (phys μ G) p := by
  have hv := (h.valid hp).toBasic
  have ii : ∀ᶠ q in 𝓝 p, μ * rad (sp q) < π / 2 :=
    (continuous_const.mul (continuous_rad.comp continuous_sp)).continuousAt.eventually
      (gt_mem_nhds hi)
  refine ⟨h.1, div_pos (factor_pos h.1 hi) h.1, h.around.mono (singleton_subset_iff.mpr hp),
    (API.phys_regular hv hi).1.continuousAt, ?_,
    ii.mono fun _ iq => API.wall_phys G h.1 iq⟩
  filter_upwards [ii, hv.near_sliced] with q iq sq
  exact sq.smul (inv_pos.mpr (sq_pos_of_pos (factor_pos h.1 iq)))

end Sliced

section Maps

variable {M N : Mfd 4} {W : Wall M} {X : Wall N} {k : ℕ∞ω}
  {K : Set M} {F F' : M → N} {p : M} {σ : V 3 → M} {τ : V 3 → N} {x : V 3}

lemma copy_compact (h : W.Around k K) (h' : X.Around k (F '' K))
    (hc : IsCompact K) (hi : InjOn F K)
    (hp : ∀ p ∈ K, W.Copy X k {p} F) :
    W.Copy X k K F := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact Here.copy_of_interior h.region h'.region hc hi (fun _ he => he.elim)
  · exact Wall.Copy.of_pointwise hc hi hn hp

lemma copy_congr (h : W.Copy X k {p} F) (he : F' =ᶠ[𝓝 p] F) :
    W.Copy X k {p} F' := by
  apply h.congr _ (fun _ hq => by rw [mem_singleton_iff.mp hq]; exact he.filter_mono nhdsWithin_le_nhds)
  apply h.cdNear.congr
  rintro _ rfl; exact he

lemma face_iff (h : W.Copy X k K F) (hp : p ∈ K) :
    X.Ω (F p) = 0 ↔ W.Ω p = 0 := by
  obtain ⟨a, ha, he, -⟩ := h.conformalAt hp
  rw [he, mul_eq_zero, or_iff_right ha.ne']

/-- Spacelike label in a germ. -/
structure Label (k : ℕ∞ω) {M : Mfd 4} (W : Wall M) (σ : V 3 → M) (x : V 3) : Prop where
  cd : ∀ᶠ y in 𝓝 x, CdAt (flat 3) M k σ y
  space : (W.h.first (flat 3) σ x).PosDef

namespace Label

lemma copy [SurfaceAPI] (s : Label k W σ x) (h : W.Copy X k K F) (hx : σ x ∈ K)
    (he : τ =ᶠ[𝓝 x] F ∘ σ) :
    Label k X τ x := by
  constructor
  · have cd := h.cdNear.of_le le_self_add
    have cont := s.cd.self_of_nhds.continuousAt
    filter_upwards [s.cd, cont.eventually (cd.eventually hx),
      eventually_eventually_nhds.mpr he] with y cs cf eq
    exact (cf.comp (M := flat 3) y cs).congr_of_eventuallyEq eq
  · obtain ⟨_, _, hw, hx', hs, i⟩ := h
    obtain ⟨a, ha, ee⟩ := i.first hw.toBasic hx'.toBasic (hs hx)
      (s.cd.self_of_nhds.of_le hw.one_le)
    rw [Lor.first_congr .rfl he, ee]
    exact s.space.smul ha

lemma data [SurfaceAPI] (s : Label k W σ x) (h : W.Copy X k K F) (hx : σ x ∈ K)
    (hp : 0 < W.Ω (σ x)) (he : τ =ᶠ[𝓝 x] F ∘ σ) :
    X.g.data τ x = W.g.data σ x := by
  rw [data_congr .rfl he]
  obtain ⟨_, _, hw, hx', hs, i⟩ := h
  have hi := hw.interior_iff.mpr ⟨hs hx, hp⟩
  have hc := s.cd.self_of_nhds
  simp only [Lor.data]
  rw [i.phys.first_comp (hc.of_le hw.one_le) hi,
    (i.phys.of_le hw.one_le).dataK_comp (hx'.phys.of_le hw.one_le)
      (hc.of_le hw.low) hi (Wall.spacelike_phys s.space)]

lemma pre [SurfaceAPI] (hk : 1 ≤ k) {φ : V 3 → V 3} (s : Label k W σ (φ x))
    (hc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k φ y)
    (hd : (jacmat φ x).det ≠ 0) :
    Label k W (σ ∘ φ) x := by
  have hh : ∀ᶠ y in 𝓝 x, CdAt (flat 3) (flat 3) k φ y :=
    hc.mono fun _ h => (cdAt_iff_contDiffAt (flat 3) (flat 3)).mpr h
  constructor
  · filter_upwards [hh, hc.self_of_nhds.continuousAt.eventually s.cd] with y hy cy
    exact cy.comp (M := flat 3) y hy
  · rw [Lor.first_precomp W.h (s.cd.self_of_nhds.of_le hk) (hh.self_of_nhds.of_le hk)]
    exact s.space.pull_of_det_ne hd

lemma tx [SurfaceAPI] [SecondAPI] {W : Wall (flat 4)} {t : ℝ} (hs : Sliced (W.h.mat (tx t x))) :
    Label k W (tx t) x where
  cd := Eventually.of_forall (cd_tx _)
  space := by rw [Lor.flat_first, Coord.slice_pullback]; exact hs.sliceMetric_posDef

end Label

lemma copy_dilate [API] {μ : ℝ} {G : Rep} {S : Set (V 4)}
    (h : Alive μ k (dilate μ G) S) :
    (wall μ (dilate μ G)).Copy (wall 1 G) k S (μ • ·) := by
  obtain ⟨U, hu, ho, hv, -⟩ := h.hood h.2.2.2.2
  have hm := h.1
  let T := ball 1 ∩ ((μ⁻¹ • ·) ⁻¹' U)
  have tg (p : V 4) (hp : μ⁻¹ • p ∈ U) : Valid 1 k G p := by
    simpa only [dilate_dilate, mul_inv_cancel₀ hm.ne', dilate_one] using
      API.valid_dilate (inv_pos.mpr hm) (hv _ hp)
  have ht : Open 1 T := by
    refine ho.preimage (continuous_id'.const_smul μ⁻¹).continuousOn ?_
    intro p hp
    change μ * rad (sp (μ⁻¹ • p)) ≤ _
    rw [sp_smul, rad_smul, abs_of_pos (inv_pos.mpr hm), ← mul_assoc, mul_inv_cancel₀ hm.ne']
    exact hp
  refine ⟨U, T, (API.wall_good hm h.2.1 h.2.2.1 ho hv).toLocal,
    (API.wall_good one_pos h.2.1 h.2.2.1 ht (fun p hp => tg p hp.2)).toLocal, hu, ?_⟩
  have e := API.emb_dilate k G one_pos hm (U := U) (V' := T)
  rw [one_mul] at e
  apply e ho.subset
  intro p hp
  have hp' : μ⁻¹ • (μ • p) ∈ U := by rwa [inv_smul_smul₀ hm.ne']
  exact ⟨(tg _ hp').mem, hp'⟩

lemma placement {W : Wall (flat 4)} {K : Set (V 4)} {F : V 4 → N}
    (h : W.Copy X k K F) (hc : IsCompact K) :
    Bend.Placement F K where
  compact := hc
  inj := h.injOn
  continuousAt _ hp := (h.cdNear.cdAt hp).continuousAt
  inj_near p hp := by
    obtain ⟨e, rfl, hs, -⟩ := h.exists_oph
    exact ⟨_, e.open_source.mem_nhds (hs hp), e.injOn⟩

lemma near_tgt (h : W.Copy X k K F) (hp : p ∈ K) {P : N → Prop}
    (hs : ∀ᶠ q in 𝓝 p, P (F q)) :
    ∀ᶠ y in 𝓝 (F p), P y := by
  have : Nonempty M := ⟨p⟩
  obtain ⟨e, rfl, hm, -⟩ := h.exists_oph
  rw [← e.map_nhds_eq (hm hp)]
  exact hs

variable {t u : M → ℝ}

lemma clock_copy [Lor.PathCalc] (h : W.Copy X k K F) (hx : σ x ∈ K) (hc : ContinuousAt σ x)
    (he : τ =ᶠ[𝓝 x] F ∘ σ) (ht : W.Clock σ x t) :
    ∃ v, X.Clock τ x v ∧ v ∘ F =ᶠ[𝓝 (σ x)] t := by
  obtain ⟨v, ⟨hv, vz⟩, hh⟩ := ht.copy hc h hx
  exact ⟨v, ⟨he.eq_of_nhds.symm ▸ hv, (he.fun_comp v).trans vz⟩, hh⟩

/-- Two (possibly equal) clocks cutting the core from above. -/
lemma down [Lor.PathTheory] (h : W.Around k K) (hp : p ∈ K)
    (ht : W.h.TemporalAt t p) (hu : W.h.TemporalAt u p)
    (hm : ∀ᶠ q in 𝓝[{q | 0 ≤ W.Ω q}] p, t q ≤ t p → u q ≤ u p → q ∈ K) :
    W.Down K p := by
  obtain ⟨U, hU, hK⟩ := h
  have good := hU.around.goodOn
  have hn := (ht.eventually good (hK hp)).and (hu.eventually good (hK hp))
  rw [hU.isOpen.nhds_eq (hK hp)] at hn
  refine ⟨_, hn.and hm, fun q hq => ?_⟩
  exact hq.left_mem.2 (hq.temporal_le (fun _ hr => hr.1.1)) (hq.temporal_le (fun _ hr => hr.1.2))

end Maps

end Labels

/-!
## Sew: Sewing up to the marker port

Real-variable arguments.

* Wing piece, up to bend and marker
* Splicing this piece to the compact core piece
* Port, straddling both pieces
* Entry and data reads

See also `Board` (agreements of chart germs), `Separator` (geometry
of the proposed splice) and `Labels` (e.g., oriented isometry check).

-/

section Sew

variable [Request] [Design] [Moment]

/-- Output of the sewing step; charts at both ends, data,
and precise agreement for ray transfer. -/
structure Served (M : Model) (d : Bend) (b : Band) (k : ℕ∞ω) (c : Cabin) (y : Rep)
    (f : Rig) (X : V 4 → V 4) (L : Set (V 4))
    (P : Piece) (root : V 3 → P.M) (spout through : V 4 → P.M) : Prop where
  ok : P.Ok k
  foot : P.Foot k (d.patch M width) root
  top : P.Top k (c.port b y) spout
  starts (x : V 3) : rad x < d.anchor → root x = through (d.seat x)
  finish (p : V 4) : rad (sp p) < d.cut c.R → spout p = through (X p)
  copy : (f.wall m).Copy P.W k L through
  maps : MapsTo through L P.K
  rim (θ : sph 2) : width • θ.1 ∈ d.patch M width
  mark (θ : sph 2) : P.W.mark (root (width • θ.1)) = (m * d.origin, θ)
  face : ∀ x ∈ d.patch M width, P.W.Ω (root x) = 0 ↔ rad x = width
  data_core : ∀ x ∈ d.patch M width, rad x < d.anchor → d.seat3 =ᶠ[𝓝 x] id →
    P.W.g.data root x = (Coord.sliceData f.phys 0).scale m x
  data_wing (x : V 3) : rad x ∈ Ico d.anchor width →
    P.W.g.data root x = (Coord.sliceData (Align.corePhysical y) d.origin).scale m x
  data_slot (x : V 3) : rad (width • x) ∈ Ico d.anchor width →
    P.W.g.data (root ∘ (width • ·)) x =
      (wall 1 y).g.data (fun z => tx (m * d.origin) ((π / 2) • z)) x

def wing (d : Bend) (R : ℝ) (y : Rep) : Piece :=
  ⟨flat 4, wall m (dilate m y), d.wedge R width, d.base width⟩

variable {M : Model} {d : Bend} {b : Band} {k j n : ℕ∞ω}
  {ρ a e R : ℝ} {ext y : Rep} {f : Rig} {X : V 4 → V 4} {L : Set (V 4)}
  {p : V 4} {x : V 3}

local notation "c" => cabin M e R ext f X

local notation "G" => dilate m y
local notation "wc" => f.wall m
local notation "ww" => wall m G
local notation "S" => Cabin.seam c b
local notation "D" => Cabin.port c b y

namespace Board

variable (h : Board M d b k j n ρ a e R ext f X L)
include h

lemma wide : d.anchor < width := h.fit.anchor_cut.trans h.fit.size

lemma root_mem (hx : x ∈ d.patch M width) (hr : rad x < d.anchor) : d.seat x ∈ L :=
  h.fit.seat_in ⟨hr.le.trans h.fit.anchor_cut.le, hx.2⟩

lemma core_around : (wc).Around k L :=
  h.stop.piece.around.of_le h.order.two h.order.kn

lemma core_here (hp : p ∈ L) : Here m k (wc) f.phys p :=
  here_core m_pos h.core_around hp (h.regular _ (h.stop.mem p hp).1) (h.stop.mem p hp).2.2

lemma core_clock (hp : p ∈ L) :
    (wc).h.TemporalAt (fun q => q 0) p := by
  refine ⟨cd_eval _ _, fun v hv hn => ?_⟩
  rw [jac_eval]
  exact (h.stop.sliced p hp).causal_pos hv hn

/-! ### Oriented overlaps -/

variable [API] (hy : Move ext y)
include hy

lemma seam_here (hp : p ∈ d.seam R) :
    Here m k ww (Align.corePhysical y) (d.esc p) :=
  here_canvas (h.wing_alive hy) (h.fit.seam_maps hp) (h.earlyR.inner (h.seam_radius hp))

lemma seam_copy :
    (wc).Copy ww k (d.seam R) d.esc := by
  apply copy_compact (h.core_around.mono h.fit.seam_sub)
    ((h.wing_alive hy).around.mono h.fit.seam_maps.image_subset)
    h.fit.compact_seam h.fit.seam_inj
  rintro _ hp
  have hc := h.core_here (h.fit.seam_sub hp)
  apply hc.copy (h.seam_here hy hp) _ _ (h.meets hy hp)
    hc.sliced.self_of_nhds.sliceNormal_time
  · obtain ⟨x, hx, rfl⟩ := hp
    refine h.bend.preserves_normal (b := Align.corePhysical y) ?_ hx
    intro z hz
    have hp : d.seat z ∈ d.seam R := mem_image_of_mem d.seat hz
    have hc := h.core_here (h.fit.seam_sub hp)
    exact ⟨hc.cont, hc.sliced.self_of_nhds, (h.seam_here hy hp).sliced.self_of_nhds,
      (h.meets hy hp).eq_of_nhds⟩
  · obtain ⟨x, hx, rfl⟩ := hp
    exact (h.bend.cd x hx.1).mono fun _ g => g.of_le (h.order.shift.trans (h.order.jn.trans h.order.high))
  · obtain ⟨x, hx, rfl⟩ := hp
    exact h.bend.det x hx.1

lemma marker_copy [CurvatureAPI] (hp : p ∈ d.inner R S) :
    (D).W.Copy wc k {p} X := by
  have hi := lt_width.mp (hp.2.trans_lt h.fit.size)
  have hc := here_canvas (h.port_props hy).1 hp.1 hi
  have hl := h.core_seam hp
  have place := h.placement hl
  have he := h.inner_marker (y := y) hp
  apply hc.copy (v := Pi.single 0 1) (h.core_here (h.located.maps hp))
    (place.mono fun _ g => g.1) place.self_of_nhds.2.1 he
  · rw [he.eq_of_nhds, Cone.ofSlice_time]
    simpa [bil] using (h.pier.chart p hl).2.2.2.2.2
  · rw [jacmat_mulVec]
    exact h.stop.sign p (h.marker_sub hp)

lemma marker_wing [CurvatureAPI] (hp : p ∈ S) (hr : d.cut R ≤ rad (sp p)) :
    (D).W.Copy ww k {p} id := by
  obtain ⟨hm, hk, hl, hs, hv⟩ := (h.port_props hy).1
  have ha : Alive m k ((c).over y) {p} :=
    ⟨hm, hk, hl, singleton_subset_iff.mpr (hs hp), by rintro _ rfl; exact hv _ hp⟩
  apply ha.copy
  rintro _ rfl
  exact h.outer_marker hy hp hr

/-! ### Wing piece -/

lemma wing_clock (hp : p ∈ d.wedge R width) :
    (ww).h.TemporalAt (fun q => q 0 - d.origin) p :=
  ((h.wing_alive hy).valid hp).temporal _

variable [Lor.PathTheory]

lemma bend_clock (hp : p ∈ d.wedge R width) :
    ∃ t, (ww).h.TemporalAt t p ∧
      ∀ᶠ q in 𝓝 p, t q ≤ t p → d.sep p = 0 → d.sep q ≤ 0 := by
  by_cases hz : d.sep p = 0
  · obtain ⟨z, hs, rfl⟩ := h.fit.seam_covers hp hz
    have hc := h.seam_copy hy
    obtain ⟨t, ht, he⟩ := hc.push_temporalAt hs (h.core_clock (h.fit.seam_sub hs))
    refine ⟨t, ht, near_tgt hc hs ?_⟩
    obtain ⟨x, hx, rfl⟩ := hs
    filter_upwards [he, h.bend.sides hx.1] with q (eq : t (d.esc q) = q 0) sq hq _
    exact sq.1.mpr (eq ▸ hq.trans_eq he.eq_of_nhds)
  · exact ⟨_, h.wing_clock hy hp, Eventually.of_forall (fun _ _ he => (hz he).elim)⟩

lemma wing_ok : (wing d R y).Ok k where
  low := h.order.thirty
  around := (h.wing_alive hy).around
  compact := h.fit.compact_wedge
  temporal := ⟨_, fun _ hp => h.wing_clock hy hp⟩
  entry := h.fit.base_sub
  compact_entry := d.compact_base _
  down := by
    intro (p : V 4) (hp : p ∈ d.wedge R width \ d.base width)
    have hw := h.wing_alive hy
    obtain ⟨t, ht, he⟩ := h.bend_clock hy hp.1
    refine down hw.around hp.1 (h.wing_clock hy hp.1) ht ?_
    have ho := (API.wall_open G m_pos (RelOpen.refl _)).mem p (hw.valid hp.1).mem
    filter_upwards [ho, eventually_nhdsWithin_of_eventually_nhds he,
      eventually_nhdsWithin_of_eventually_nhds (h.fit.wedge_local hp)]
      with q bq eq wq (hq : q 0 - d.origin ≤ _) ht
    exact wq (le_width.mpr bq) ((sub_le_sub_iff_right _).mp hq |>.trans hp.1.2.1.2) (eq ht)

lemma splice [Piece.BasicAPI] [Piece.PasteAPI] :
    ∃ P u v, (wing d R y).Splice (f.piece m L) P k (d.seam R) (d.lip M) d.esc u v := by
  refine (h.wing_ok hy).splice (h.stop.piece.of_le h.order.kn h.order.thirty)
    h.fit.compact_seam h.fit.seam_sub h.fit.seam_maps (h.seam_copy hy)
    ?_ (fun _ hp => h.fit.seam_inter hp) h.fit.compact_lip h.fit.lip_sub
    (fun _ hp => h.fit.splits hp.1 hp.2)
  intro p hp
  refine ⟨_, h.core_clock (h.fit.seam_sub hp), ?_⟩
  obtain ⟨x, hx, rfl⟩ := hp
  exact h.fit.seam_below (mem_image_of_mem d.seat hx)

end Board

/-! ### After the splice -/

structure Join (M : Model) (d : Bend) (b : Band) (k j n : ℕ∞ω)
    (ρ a e R : ℝ) (ext : Rep) (f : Rig) (X : V 4 → V 4) (L : Set (V 4))
    (y : Rep) (P : Piece) (u v : V 4 → P.M) : Prop extends
    Board M d b k j n ρ a e R ext f X L where
  move : Move ext y
  glue : (wing d R y).Splice (f.piece m L) P k (d.seam R) (d.lip M) d.esc u v

namespace Join

variable {P : Piece} {u v : V 4 → P.M}
  (h : Join M d b k j n ρ a e R ext f X L y P u v)
include h

local notation "entry" => d.root u v
local notation "exit" => d.cover R X u v

lemma left : (ww).Copy P.W k (d.wedge R width) u := h.glue.left

lemma right : (wc).Copy P.W k L v := h.glue.right

lemma joined : d.Joined M R width L u v P.K P.E :=
  ⟨h.fit, placement h.left h.fit.compact_wedge, placement h.right h.stop.piece.compact,
    h.glue.germ, h.glue.inter, h.glue.core, h.glue.entry⟩

variable [API]

lemma top [CurvatureAPI] : P.Top k D exit := by
  have hj := h.joined
  have hl := h.located
  have hm := hj.cover_maps hl
  have ho := (h.port_props h.move).2
  refine ⟨ho, ?_, hm, ?_⟩
  · apply copy_compact ho.around
      (h.glue.ok.around.mono (hm.image_subset.trans sdiff_subset))
      ho.compact (hj.cover_inj hl)
    intro p hp
    rcases le_total (rad (sp p)) (d.cut R) with hr | hr
    · have hi : p ∈ d.inner R S := ⟨hp, hr⟩
      apply copy_congr _ (hj.cover_inside hl hi)
      exact h.right.comp (h.marker_copy h.move hi) (by rintro _ rfl; exact hl.maps hi)
    · apply copy_congr _ (hj.cover_outside hl hp hr)
      exact h.left.comp (h.marker_wing h.move hp hr)
        (by rintro _ rfl; exact (hj.in_wedge hl hp hr).1)
  · intro p hp
    filter_upwards [hj.below hl hp] with q hq hmem
    exact sub_nonpos.mpr (hq hmem)

omit [API] in
lemma base (hx : x ∈ d.rim width) : tx d.origin x ∈ d.wedge R width :=
  h.fit.base_sub (mem_image_of_mem _ hx)

lemma clock [Lor.PathCalc] (hx : x ∈ d.patch M width) :
    ∃ t, P.W.Clock entry x t ∧
      ∀ᶠ y in 𝓝 (entry x), y ∈ P.K → 0 ≤ t y ∧ (t y = 0 → y ∈ P.E) := by
  rcases lt_or_ge (rad x) d.anchor with hr | hr
  · have hs := h.root_mem hx hr
    have he : entry =ᶠ[𝓝 x] v ∘ d.seat := Bend.Joined.root_inside hr
    obtain ⟨t, ht, eq⟩ := clock_copy h.right hs h.bend.continuous_seat.continuousAt he
      ⟨h.core_clock hs, Eventually.of_forall (fun _ => rfl)⟩
    refine ⟨t, ht, ?_⟩
    rw [he.eq_of_nhds]
    exact h.joined.core_clock hs hr eq
  · have hw := h.base ⟨hr, hx.1⟩
    have he := h.joined.root_outside hr
    obtain ⟨t, ht, eq⟩ := clock_copy h.left hw
      (continuous_const.tx continuous_id).continuousAt he
      ⟨h.wing_clock h.move hw, Eventually.of_forall (fun _ => sub_self _)⟩
    refine ⟨t, ht, ?_⟩
    rw [he.eq_of_nhds]
    exact h.joined.wedge_clock (mem_image_of_mem _ ⟨hr, hx.1⟩) eq

omit [API] in
lemma face (hx : x ∈ d.patch M width) :
    P.W.Ω (entry x) = 0 ↔ rad x = width := by
  rcases lt_or_ge (rad x) d.anchor with hr | hr
  · have hs := h.root_mem hx hr
    rw [h.joined.root_seat hr.le, face_iff h.right hs]
    exact iff_of_false (h.core_here hs).inner.ne' (hr.trans h.wide).ne
  · rw [(h.joined.root_outside hr).eq_of_nhds, Function.comp_apply,
      face_iff h.left (h.base ⟨hr, hx.1⟩)]
    change factor m (tx d.origin x) / m = 0 ↔ _
    rcases hx.1.lt_or_eq with hl|he
    · exact iff_of_false (div_pos (factor_pos m_pos (by rw [sp_tx]; exact lt_width.mp hl)) m_pos).ne'
        hl.ne
    · rw [factor_eq_zero (by rw [sp_tx, he, width_eq]), zero_div, he]
      simp

omit [API] in
lemma rim (θ : sph 2) : width • θ.1 ∈ d.rim width := by
  show rad (width • θ.1) ∈ Icc d.anchor width
  rw [rad_smul, abs_of_pos width_pos, rad_eq_one.mpr θ.2, mul_one]
  exact ⟨h.wide.le, le_rfl⟩

lemma mark (θ : sph 2) :
    P.W.mark (entry (width • θ.1)) = (m * d.origin, θ) := by
  have hedge : tx d.origin (width • θ.1) = edge m (m * d.origin, θ) := by
    simp only [edge, mul_div_cancel_left₀ _ m_pos.ne', width]
  have he : (ww).Ω (edge m (m * d.origin, θ)) = 0 :=
    div_eq_zero_iff.mpr (.inl (factor_eq_zero (API.edge_radius m_pos _)))
  rw [← hedge] at he
  rw [(h.joined.root_outside (h.rim θ).1).eq_of_nhds, Function.comp_apply,
    h.left.mark ⟨h.base (h.rim θ), he⟩, hedge]
  exact API.mark_edge m_pos _

variable [SecondAPI] [SurfaceAPI]

omit [API] in
lemma core_label (hx : tx 0 x ∈ L) : Label k wc (tx 0) x :=
  Label.tx (h.stop.sliced _ hx)

lemma wing_label (hx : tx d.origin x ∈ d.wedge R width) : Label k ww (tx d.origin) x :=
  Label.tx ((h.wing_alive h.move).valid hx).sliced

lemma label (hx : x ∈ d.patch M width) : Label k P.W entry x := by
  rcases lt_or_ge (rad x) d.anchor with hr | hr
  · have hs := h.root_mem hx hr
    have hl : Label k wc d.seat x :=
      (h.core_label hs).pre (one_le_two.trans h.order.two)
        ((h.bend.seat_cd x hr.le).mono fun _ g => g.of_le h.order.upper)
        (h.bend.seat_det x hr.le)
    exact hl.copy h.right hs (Bend.Joined.root_inside hr)
  · have hw := h.base ⟨hr, hx.1⟩
    exact (h.wing_label hw).copy h.left hw (h.joined.root_outside hr)

lemma foot [Lor.PathCalc] : P.Foot k (d.patch M width) entry :=
  ⟨⟨h.fit.compact_patch _,
      h.joined.root_entry.symm ▸ h.glue.ok.around.mono h.glue.ok.entry,
      cdNear_iff.mpr (fun _ hx => (h.label hx).cd),
      fun _ hx => (h.label hx).space, h.joined.root_inj⟩,
    h.joined.root_entry, fun _ hx => h.clock hx⟩

/-! ### Entry data -/

omit [API] in
lemma core_data (hx : x ∈ d.patch M width) (hr : rad x < d.anchor)
    (hs : d.seat3 =ᶠ[𝓝 x] id) :
    P.W.g.data entry x = (Coord.sliceData f.phys 0).scale m x := by
  have he : d.seat =ᶠ[𝓝 x] tx 0 := hs.fun_comp _
  have hp : tx 0 x ∈ L := he.eq_of_nhds ▸ h.root_mem hx hr
  have hc := h.core_here hp
  exact ((h.core_label hp).data h.right hp hc.inner
    ((Bend.Joined.root_inside hr).trans (he.fun_comp v))).trans hc.data

omit [SecondAPI] [SurfaceAPI] in
lemma wing_here (hx : rad x ∈ Ico d.anchor width) :
    Here m k ww (Align.corePhysical y) (tx d.origin x) :=
  here_canvas (h.wing_alive h.move) (h.base ⟨hx.1, hx.2.le⟩) (by rw [sp_tx]; exact lt_width.mp hx.2)

lemma wing_data (hx : rad x ∈ Ico d.anchor width) :
    P.W.g.data entry x = (Coord.sliceData (Align.corePhysical y) d.origin).scale m x := by
  have hw := h.base ⟨hx.1, hx.2.le⟩
  have hc := h.wing_here hx
  exact ((h.wing_label hw).data h.left hw hc.inner (h.joined.root_outside hx.1)).trans hc.data

lemma slot_data (hx : rad (width • x) ∈ Ico d.anchor width) :
    P.W.g.data (entry ∘ (width • ·)) x =
      (wall 1 y).g.data (fun z => tx (m * d.origin) ((π / 2) • z)) x := by
  have hw := h.base ⟨hx.1, hx.2.le⟩
  have hp := (h.wing_here hx).inner
  have hc : ContDiff ℝ k (fun z : V 3 => width • z) := contDiff_id.const_smul width
  have hl : Label k ww (tx d.origin ∘ (width • ·)) x := by
    refine (h.wing_label hw).pre (one_le_two.trans h.order.two)
      (Eventually.of_forall (fun _ => hc.contDiffAt)) ?_
    have hj : jacmat (width • ·) x = width • (1 : Mat 3 3) := by
      refine mat_ext_mulVec (fun z => ?_)
      rw [jacmat_mulVec]
      change fderiv ℝ (width • id) x z = _
      rw [((hasFDerivAt_id (𝕜 := ℝ) x).const_smul width).fderiv,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hj, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ width_pos.ne'
  refine (hl.data h.left hw hp ((h.joined.root_outside hx.1).comp_tendsto
    hc.continuous.continuousAt)).trans ?_
  symm
  apply hl.data (copy_dilate (h.wing_alive h.move)) hw hp
  refine Eventually.of_forall (fun z => ?_)
  rw [Function.comp_apply, Function.comp_apply, ← tx_smul, smul_smul, width_eq]

lemma served [Lor.PathCalc] [CurvatureAPI] : Served M d b k c y f X L P entry exit v where
  ok := h.glue.ok
  foot := h.foot
  top := h.top
  starts _ hr := h.joined.root_seat hr.le
  finish _ hr := ite_eq_left hr
  copy := h.right
  maps := fun _ hp => h.glue.core.symm ▸ Or.inr (mem_image_of_mem v hp)
  rim θ := h.fit.rim_patch (h.rim θ)
  mark := h.mark
  face _ hx := h.face hx
  data_core _ hx := h.core_data hx
  data_wing _ := h.wing_data
  data_slot _ := h.slot_data

end Join

lemma Board.sew [API] [SecondAPI] [SurfaceAPI] [CurvatureAPI] [Lor.PathTheory]
    [Piece.BasicAPI] [Piece.PasteAPI]
    (h : Board M d b k j n ρ a e R ext f X L) (hy : Move ext y) :
    ∃ P r s v, Served M d b k c y f X L P r s v := by
  obtain ⟨P, u, v, glue⟩ := h.splice hy
  have hj := Join.mk h hy glue
  exact ⟨_, _, _, _, hj.served⟩

end Sew

/-!
## Voyage: Exit passage and crossing

Bridge to the long leg in the AD/ADS propagation (from the core,
via a radiation zone). With margins, pilot lane chart and its
trimming, obtain the `Board` for constructing spacetime pieces.
Verify asymptotics on the exit slab, including two types of
comparison of emitted signal:

* with calibrated news of compact core, through cheap times;
* in the firm regime, conormal convergence to reference news
  in a window.

One conclusion here is `CrossingAPI` for continuous cap families.
-/

section Voyage

open Align
variable [Request] [Design]

section
variable [Scene] [Arenas]

/-- Common situation for a single exit. -/
structure Voyage (M : Model) (d : Bend) (b : Band) (k j n : ℕ∞ω) (ρ δ e : ℝ)
    (z : Depth) (u : Use) (f : Hy Rig) (π₀ : Pilot) (L : Hy (Set (V 4))) : Prop
    extends Margin M d b ρ (padding δ) e where
  steps : Steps k j n
  radius : GoodR z.R
  scale : @Eq (Hy ℝ) z.h h
  blend : Blend M n ρ z f
  pad : M.Pad n ρ δ
  drives : Drives π₀ M n j ρ (padding δ) z f
  board : Ev (Board M d b k j n ρ (padding δ) e z.R (arena.ext u) f (π₀ M (padding δ) f) L)

variable {M : Model} {d : Bend} {b : Band} {k j n : ℕ∞ω} {ρ : ℝ} {z : Depth} {u : Use}

lemma passage [Sparse] [ArenaAPI] [API] [PadAPI] [PilotAPI] [TrimAPI]
    (steps : Steps k j n) (ha : Shape M d b) (hv : M.Valid n) (hs : M.Strict) (hr : 0 < ρ)
    (fore : u.bottomRadius Arenas.δ < d.anchor)
    (radius : GoodR z.R) (scale : @Eq (Hy ℝ) z.h h) :
    ∃ δ e π₀, ∀ f : Hy Rig, Blend M n ρ z f → Retain M ρ z f m →
      Ev (d.Agree M.sl ρ z.R f (arena.corePhy u)) →
      ∃ L : Hy (Set (V 4)), Voyage M d b k j n ρ δ e z u f π₀ L := by
  obtain ⟨δ, hδ⟩ := (PadAPI.pad hv hr).exists
  have hp : 0 < padding δ := div_pos hδ.pos (by norm_num)
  obtain ⟨e, he⟩ := ha.margin hr hp
  obtain ⟨π₀, work⟩ := PilotAPI.works
  refine ⟨δ, e, π₀, fun f blend retain agree => ?_⟩
  have hd := work blend hδ steps.room steps.mid
  obtain ⟨L, hL⟩ := ev_exists.mp
    (TrimAPI.trim blend hs ha.bend retain hd.pier steps.one hp he.pos)
  have reg : Ev (∀ p ∈ M.Room ρ, ∀ᶠ q in 𝓝 p, f.Regular n q) :=
    ev_forall.mpr fun p => ev_imp.mpr (blend.regular p)
  refine ⟨L, he, steps, radius, scale, blend, hδ, hd, ?_⟩
  filter_upwards [(top radius).ev he.lateCut, early radius, arena_reach u fore radius,
    agree, reg, hd.pier.ok, hL] with i cut ea reach ag reg pier stop
  exact ⟨⟨he, cut⟩, steps, ea, hv.compact, reach, ag, reg, pier, stop⟩

omit [Request] [Design] [Scene] [Arenas] in
lemma tiny_eq {x y : Hy ℝ} {w : Budget} (hy : y ≺[w] 1) (he : Ev (x = y)) :
    x ≺[w] 1 := fun h => hy (h.trans (w.of_bound (.of_ev_eq he)))

structure Observer (M : Model) (b : Band) (news : V 4 → Mat 3 3) : Prop where
  sees (p : V 4) : sp p ≠ 0 → M.sl.early ≤ slip p → b.test (8 * b.gap) p →
    ∀ᶠ q in 𝓝 p, news (tx (slip q) (angle q)) = (2 : ℝ) • M.line.P M.f (M.sl.view q)
  black (q : V 4) : sp q ≠ 0 → q 0 ≤ M.sl.early → news =ᶠ[𝓝 q] 0

namespace Voyage
variable {δ e : ℝ} {f : Hy Rig} {π₀ : Pilot} {L : Hy (Set (V 4))}
  (v : Voyage M d b k j n ρ δ e z u f π₀ L)
include v
local notation "C" => cabin M e z.R (arena.ext u) f (π₀ M (padding δ) f)

lemma scale_ev : Ev (z.h = h) := by
  filter_upwards with i using congrFun v.scale i

lemma cheap : z.cheap = Launch.bh := congrArg (fun a : Hy ℝ => Budget.poly 0 a⁻¹) v.scale

section
variable [Trek.Capsule] [SpanAPI]

lemma estimates (p : Hy (V 4)) (hp : Ev (p ∈ (C).slab b)) (hu : Ev (b.early ≤ slip p)) :
    ExitBounds k b z.R (C).physical p ∧
    (slip p ≲[z.cheap] 1 → ‖(C).signal p - calNews M.sl f (slip p) (angle p)‖ ≺[z.cheap] 1) ∧
    (Firm M n ρ f → Ev (b.test (8 * b.gap) p) →
      ∀ news, Observer M b news → ClearSignal k b (C).physical news p) := by
  have ht : Ev (Past.LR.t (b.shifted p) ≠ 0) := by
    filter_upwards [hu] with i hi
    rw [Past.LR.t, Band.time_shifted, Band.shift]
    rw [slip] at hi
    linarith only [hi, rad_nonneg (sp p)]
  have lim (D : ℝ) (hD : Ev (slip p ≤ D)) : slip p ≲ 1 := by
    refine (Bound.of_abs_le ?_).trans (.const (max D (-b.early)))
    filter_upwards [hD, hu] with i hi hi'
    exact (abs_le'.mpr ⟨le_max_of_le_left hi, le_max_of_le_right (neg_le_neg hi')⟩).trans
      (le_abs_self _)
  have off (hz : Ev (b.test (8 * b.gap) p)) : Ev (sp p ≠ 0) := by
    filter_upwards [v.board, hp, hz] with i h hp hz
    exact h.cut.off hp.2.1.1 hz
  rcases ev_or.mp (.of_forall (le_or_gt M.sl.early (slip p))) with ha | ha
  · have hw : Ev (M.sl.early - e ≤ slip p) :=
      ha.mono fun h => (sub_le_self _ v.pos.le).trans h
    have hl := (v.board.and (hp.and hw)).mono fun h => h.1.lane_at h.2.1 h.2.2
    have he := (v.board.and (hp.and hw)).mono fun h => h.1.inner_phys h.2.1 h.2.2
    have hs := (v.board.and hl).mono fun h =>
      (h.1.placement h.2).self_of_nhds.2.2.2.eventually_isSymm
    have sp := SpanAPI.point v.blend v.pad v.steps.room v.steps.mid v.scale_ev hl hs
      (v.drives.score p hl) b
    refine ⟨(Span.bounds_congr sp.bounds ht he).of_le v.steps.kj, fun hw => ?_,
      fun hf hz news ho => ?_⟩
    · apply tiny_eq (sp.signal hw)
      filter_upwards [ha, he] with i hi hi'
      rw [Cabin.signal, Span.screenSignal_eq hi', calNews, ite_eq_left hi]
      rfl
    · obtain ⟨D, hD⟩ := v.band.bdd
      have small := lim (D + 8 * b.gap)
        (hz.mono fun h => h.trans (add_le_add_left (le_of_abs_le (hD _)) _))
      have same := ((off hz).and (ha.and hz)).mono fun h => ho.sees p h.1 h.2.1 h.2.2
      have clear := Span.clear_congr (sp.clear hf small news same) ht he
        (news' := news) (.of_forall (.of_forall fun _ => rfl))
      exact fun _ hn => clear _ (hn.trans v.steps.kj)
  · have he : Ev ((C).physical =ᶠ[𝓝 p] arena.corePhy u) := by
      filter_upwards [v.board, hp, ha] with i h hp ha
      exact phys_congr (h.outer hp (ha.le.trans (le_add_of_nonneg_right v.pos.le)))
    obtain ⟨hb, hc, hs⟩ := Trek.Capsule.estimates u b _ v.radius p
      ((hp.mono fun h => h.2.1).and hu) (lim _ (ha.mono fun h => h.le))
    refine ⟨(Span.bounds_congr hb ht he).of_le v.steps.upper, fun _ => ?_,
      fun _ hz news ho => ?_⟩
    · rw [v.cheap]
      apply tiny_eq hs
      filter_upwards [ha, he] with i hi hi'
      rw [Cabin.signal, Span.screenSignal_eq hi', calNews, ite_eq_right hi.not_ge, sub_zero]
    · intro _ hn
      refine Span.clear_congr hc ht he ?_ _ (hn.trans v.steps.upper)
      filter_upwards [off hz, ha] with i hi hi'
      filter_upwards [continuous_sp.continuousAt.eventually_ne hi,
        continuous_ret.continuousAt.eventually (gt_mem_nhds hi')] with q hq hq'
      refine (ho.black _ ?_ (by rw [tx_zero]; exact le_of_lt hq')).self_of_nhds
      rw [sp_tx, angle, ← rad_pos_iff, rad_dir hq]
      exact zero_lt_one

lemma ready [API] [CurvatureAPI] : Ready k (arena.ext u) b C where
  band_ok := v.band
  low := v.steps.low
  high := v.steps.upper
  radius := v.radius
  ok := v.board.mono fun h => h.ok
  bounds p hp hu := (v.estimates p hp hu).1

lemma emits (h : Firm M n ρ f) {news} (ho : Observer M b news) :
    Emits k b C news :=
  fun p hp hu hz => (v.estimates p hp hu).2.2 h hz _ ho

lemma reads (hf : b.full = true) : Reads M.sl z f b C := by
  intro θ t ht hw
  let p : Hy (V 4) := tx (2 * z.R) ((2 * z.R - t) • θ)
  have small : t ≺[z.cheap] z.R := fun h => z.gap (h.trans hw)
  have hm : Ev (p ∈ (C).slab b ∧ slip p = t ∧ angle p = θ) := by
    filter_upwards [v.board, ht, small.strict.lt] with i h ht hs
    have hR := h.R_pos
    rw [abs_of_pos hR, abs_lt] at hs
    have hpos : 0 < 2 * z.R - t := by linarith only [hs.2, hR]
    have hr : rad (sp p) = 2 * z.R - t := by
      rw [sp_tx, rad_smul, abs_of_pos hpos, ht.1, mul_one]
    have time : p 0 = 2 * z.R := tx_zero ..
    refine ⟨⟨h.earlyR.mem ?_, ?_, .inl hf⟩, ?_, ?_⟩
    · linarith only [hr, hs.1, hR]
    · change p 0 ∈ Icc z.R (4 * z.R)
      rw [time]
      constructor <;> linarith only [hR]
    · rw [slip, time, hr, sub_sub_cancel]
    · rw [angle, sp_tx, dir_smul hpos, dir, ht.1, inv_one, one_smul]
  have hu : Ev (b.early ≤ slip p) :=
    (ht.and hm).mono fun h => h.1.2.trans_eq h.2.2.1.symm
  have ws : slip p ≲[z.cheap] 1 :=
    (z.cheap.of_bound (.of_ev_eq (hm.mono fun h => h.2.1))).trans hw
  apply tiny_eq ((v.estimates p (hm.mono fun h => h.1) hu).2.1 ws)
  filter_upwards [hm] with i hi
  rw [hi.2.1, hi.2.2]
  rfl

end

lemma varies [API] (high : n = ∞) {ι : Type} {l : Hy (Filter ι)} {F : Hy (ι → Rig)}
    (hv : Ev (Varies M ρ l F f)) :
    Ev (∀ p ∈ (C).slab b, TendsCAt ∞ l
      (fun x => (cabin M e z.R (arena.ext u) (F x) (π₀ M (padding δ) (F x))).g)
      (C).g p) := by
  filter_upwards [v.board, v.drives.varies high, hv] with _ h cont hv p hp
  exact h.varies hp hv fun hx => cont _ hx hv

end Voyage
end

/-! ### The anchored entry for quiet families -/

variable {M : Model} {d : Bend} {b : Band}

omit [Request] [Design] in
lemma seats {k : ℕ∞ω} (h : M.Valid k) (hq : M.quiet = true) (hd : d.Ok M) :
    ∀ x, d.seat x ∈ M.K := by
  have hc : IsClosed (d.seat ⁻¹' M.K) := h.compact.isClosed.preimage hd.continuous_seat
  have ho : IsOpen (d.seat ⁻¹' M.K) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change d.seat x ∈ M.K at hx
    have nt : ¬ M.Tip (d.seat x) := fun ht =>
      (h.time_pos ht).ne' (tx_zero ..)
    have pos := (h.Ω_nonneg hx).lt_of_ne' fun he => by
      have hh := (h.rim _).mp ⟨hx, he⟩
      rw [hd.rad_seat3] at hh
      exact (hd.index_lt (rad_nonneg x)).ne hh
    have cont := (h.exact_ hx).self_of_nhds.cd_Ω.continuousAt
    filter_upwards [hd.continuous_seat.continuousAt.eventually
      ((h.local_iff hx nt).and (cont.eventually (lt_mem_nhds pos)))] with y hy
    exact hy.1.mpr ⟨(tx_zero ..).ge, le_of_lt hy.2, (h.no_top hq _).symm ▸ zero_le_one⟩
  have ne : (d.seat ⁻¹' M.K).Nonempty := by
    let θ : sph 2 := sph.toSph 0
    refine ⟨d.anchor • θ.1, (hd.seat_bottom ?_).1⟩
    rw [rad_smul, abs_of_pos hd.anchor, rad_eq_one.mpr θ.2, mul_one]
  exact fun x => (IsClopen.eq_univ ⟨hc, ho⟩ ne).ge (mem_univ x)

lemma Served.anchored [Moment] [Piece.BasicAPI] {c y f X L P r s v}
    (h : Served M d b ∞ c y f X L P r s v)
    (full : ∀ x, d.seat x ∈ M.K) {δ : ℝ}
    (ha : d.anchor = 2 - δ / 2) (ho : d.origin = 2 - δ) :
    Sky.Anchored δ y P := by
  let ϕ : V 3 ≃ₜ V 3 := Homeomorph.smulOfNeZero width width_pos.ne'
  have eqn (x) : rad (ϕ x) = width * rad x :=
    (rad_smul width x).trans (by rw [abs_of_pos width_pos])
  have hf : P.Foot ∞ disk (r ∘ ϕ) := by
    have he : disk = ϕ ⁻¹' d.patch M width := by
      ext x
      rw [mem_disk, mem_preimage, Bend.patch, mem_ofPred, and_iff_left (full _), eqn,
        mul_le_iff_le_one_right width_pos]
    rw [he]
    exact h.foot.reparam (contDiff_id.const_smul width) (contDiff_id.const_smul width⁻¹)
  have hd (x) (hx : rad x < 1) (hr : m * (2 - δ / 2) ≤ π / 2 * rad x) :
      P.W.g.data (r ∘ ϕ) x = (wall 1 y).g.data (Sky.slot (2 - δ)) x := by
    rw [← ho]
    apply h.data_slot
    change rad (ϕ x) ∈ _
    rw [eqn, ha]
    refine ⟨(mul_le_mul_iff_right₀ m_pos).mp ?_, (mul_lt_iff_lt_one_right width_pos).mpr hx⟩
    rwa [← mul_assoc, width_eq]
  refine ⟨_, hf, fun θ => ?_, fun θ => ?_, fun x hx hr => ?_, fun x hx hr => ?_⟩
  · apply (h.face _ (h.rim θ)).mpr
    rw [rad_smul, abs_of_pos width_pos, rad_eq_one.mpr θ.2, mul_one]
  · rw [← ho]
    exact h.mark θ
  · exact congrArg Prod.fst (hd x hx hr)
  · exact congrArg Prod.snd (hd x hx hr)

variable [Scene] [Arenas]

public theorem makeCrossing [Sparse] [ArenaAPI] [API] [SecondAPI] [SurfaceAPI]
    [CurvatureAPI] [Lor.PathTheory] [Piece.BasicAPI] [Piece.PasteAPI]
    [Trek.Capsule] [PadAPI] [PilotAPI] [SpanAPI] [TrimAPI] :
    CrossingAPI where
  cross {T} _ {U M d ρ z f} h := by
    let b : Band := ⟨true, M.sl.early - 100, fun _ => M.sl.early, 1⟩
    have ha : Shape M d b :=
      ⟨⟨zero_lt_one, le_rfl, fun _ _ => contDiffAt_const, fun _ => rfl,
        fun _ _ => by dsimp [b]; linarith only⟩,
        h.ok, h.quiet, (sub_add_cancel _ _).le, by simp [h.quiet]⟩
    obtain ⟨x₀, hx₀⟩ := h.nonempty
    have blend := h.blend x₀ (.of_forall hx₀)
    have hs : M.Strict := by
      intro p _ he
      rw [blend.valid.no_top h.quiet] at he
      cases one_ne_zero he
    have steps : Steps ∞ ∞ ∞ := by constructor <;> decide
    have fore : Use.cap.bottomRadius Arenas.δ < d.anchor := by
      rw [h.anchor, Use.bottomRadius]
      linarith only [ArenaAPI.δ_pos]
    obtain ⟨δ, e, π₀, pass⟩ :=
      passage steps ha blend.valid hs blend.pos fore h.radius h.shape
    have voyage (x : Hy T) (hx : Ev (x ∈ U)) :=
      pass _ (h.blend x hx) (h.retain x hx) (h.agree x hx)
    let c : Hy (T → Cabin) := fun x =>
      cabin M e z.R arena.cap (f x) (π₀ M (padding δ) (f x))
    have ready : FleetReady U arena.cap b z.R c := by
      refine ⟨rfl, .of_forall (fun _ _ => rfl), fun x hx => ?_, ?_⟩
      · obtain ⟨L, v⟩ := voyage x hx
        exact v.ready
      · refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
        obtain ⟨L, v⟩ := voyage x hx
        exact v.varies rfl ((h.cont.and hx).mono fun g => g.1 x g.2)
    refine ⟨b, c, ready, sub_le_self _ (by norm_num), fun x hx => ?_, ?_⟩
    · obtain ⟨L, v⟩ := voyage x hx
      exact v.reads rfl
    · have full := seats blend.valid h.quiet h.ok
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      obtain ⟨L, v⟩ := voyage x hx
      filter_upwards [v.board, (Launch.EqualClose.arena_ext .cap).move] with i hi move
      obtain ⟨P, r, s, w, hp⟩ := hi.sew move
      exact ⟨P, hp.ok, hp.anchored full h.anchor h.origin, s, hp.top⟩

end Voyage

/-!
## Ride: Exit from a trial

ADd (including the fold variant); deducing the passage for given input
at center, through a slab with window margins, marker for the next leg,
and solution from entry to marker.

* AF preparation (model box and bend), compact evolution (including
  matching), core rays; accounting for regularity.
* Exit Bridge, just as for cap families; here emitting prescribed news.
* Checking the entry conditions, in particular coverage of the fold
  annulus, verification of prescription also after exterior updates.
  And carrying the ray and sheet markers on the sewn piece.
-/

section Ride
open Ultra.Extensions

open Align Direct

def baseOrder (T : Trial) (k : ℕ) := T.mode.order (k + 132)
def chartOrder (T : Trial) (k : ℕ) := T.mode.order (k + 32)

structure Prep (T : Trial) (k : ℕ) (M : Model) (d : Bend) (b : Band) : Prop
    extends Portfolio T (baseOrder T k) M d b where
  high : 100 ≤ k
  valid : T.Valid (toll k)

variable {T : Trial} {k : ℕ} {M : Model} {d : Bend} {b : Band}

namespace Prep
variable (h : Prep T k M d b)
include h

lemma steps : Steps (T.mode.order k) (chartOrder T k) (baseOrder T k) := by
  unfold chartOrder baseOrder Mode.order
  split
  · constructor <;> decide
  · refine ⟨by exact_mod_cast h.high, ?_, ?_, ?_⟩
    · norm_cast; omega
    · norm_cast
    · exact WithTop.coe_le_coe.mpr le_top

lemma shape : Shape M d b :=
  ⟨h.aim.ok, h.bend, h.quiet, h.early.symm ▸ h.aim.early, h.late⟩

lemma large : 20000 < d.anchor := by rw [h.play.anchor]; linarith only [h.valid.radius]

lemma one : 1 < d.anchor := (by norm_num : (1 : ℝ) < 20000).trans h.large

lemma seat_here {x : V 3} (hx : rad x ≤ d.anchor) : d.seat x = tx 0 x :=
  congrArg (tx 0) (h.seat x (by linarith only [hx, h.valid.radius]))

lemma gap (hf : T.mode = .fold) {e} (he : e < b.gap) (θ : sph 2) :
    T.b.last θ.1 + 2 * e ≤ M.late θ.1 := by
  have hn : M.quiet = false :=
    Bool.eq_false_iff.mpr fun hq => by
      have he := h.aim.full.mp (h.quiet.symm.trans hq)
      rw [hf] at he
      cases he
  have hx : θ.1 ≠ 0 := rad_pos_iff.mp ((rad_eq_one.mpr θ.2).symm ▸ zero_lt_one)
  linarith only [he, h.aim.last hf θ.1 hx, h.late hn θ.1 hx, h.aim.ok.pos]

end Prep

/-! ### Fold entry coverage -/

/-- Bottom coverage with room for actual section. -/
structure Doors (M : Model) (d : Bend) (s : Sample) : Prop where
  bounds (θ : sph 2) : s.sec θ ∈ Ioo 0 1
  cover (x : V 3) : s.sec (sph.toSph x) ≤ rad x → ∀ᶠ y in 𝓝 x, d.seat y ∈ M.K

lemma Prep.doors (h : Prep T k M d b) (hf : T.mode = .fold)
    {s : Hy Sample} (hc : Ray.CutTends (toll k) s.sec T.sec) :
    Ev (Doors M d s) := by
  obtain ⟨c, hpos, hb⟩ := h.bottom hf
  have hm : Ev (∀ θ, s.sec θ ∈ Ioo 0 1 ∧ T.sec θ - c < s.sec θ) := by
    apply ev_forall.mpr
    intro θ
    obtain ⟨x, hx, hn⟩ := (isCompact_rad_eq 1).exists_near (.of_forall (sph.rad_incl θ))
    have h₁ := hc x (rad_pos_iff.mp (show 0 < rad x by rw [show rad x = 1 from hx]; norm_num))
    have ha := h₁.tendsto.comp (tendsto_id.prodMk hn.tendsto)
    have hv := h₁.contDiffAt.continuousAt.tendsto.comp hn.tendsto
    simp only [Function.comp_def, id_eq, sph.toSph_incl] at ha hv
    have lo : 0 < T.sec (sph.toSph x) := by
      linarith only [h.valid.lower hf (sph.toSph x), h.valid.delta hf]
    have hi := (h.valid.upper hf (sph.toSph x)).trans_lt (by norm_num : (0.125 : ℝ) < 1)
    exact (ha.eventually (Ioo_mem_nhds lo hi)).and
      ((hv.sub_const c).eventually_lt ha (sub_lt_self _ hpos))
  filter_upwards [hm] with _ hm
  refine ⟨fun θ => (hm θ).1, fun x hx => ?_⟩
  have ne := rad_pos_iff.mp ((hm _).1.1.trans_le hx)
  have gap := (hm _).2.trans_le hx
  filter_upwards [((hc x ne).contDiffAt.continuousAt.tendsto.sub_const c).eventually_lt
    continuous_rad.continuousAt gap] with y hy
  rcases le_total d.anchor (rad y) with hr | hr
  · exact (h.bend.seat_bottom hr).1
  rw [h.seat_here hr]
  refine hb y ⟨hy.le, hr.trans ?_⟩
  rw [h.play.radius, h.play.anchor]
  linarith only [h.valid.radius]

variable [Request] [Design]

section
variable [Moment]

def Fed (T : Trial) (d : Bend) (R C : ℝ) (f : Rig) (X : V 4 → V 4) (L : Set (V 4)) : Prop :=
  T.mode = .quiet → Ray.Feed (f.wall m) L (tx 0) {x | rad x ≤ 1 / 5}
    (X ∘ Ray.seam (2 * R) 1) {p ∈ Ray.cap T.b.catchBound C |
       rad (sp (Ray.seam (2 * R) 1 p.1)) < d.cut R}

def Sailed (T : Trial) (k : ℕ) (s : Sample) (d : Bend) (R : ℝ) (cut : sph 2 → ℝ)
    (f : Rig) (X : V 4 → V 4) (L : Set (V 4)) : Prop :=
  T.mode = .fold →
    Ray.OnCut (2 * R) 1 cut {p | rad (sp p) < d.cut R} ∧
      Ray.Sail (f.wall m) L k (tx 0 ∘ Ray.shell) (-s.sec) (X ∘ Ray.seam (2 * R) 1) cut

structure Manifest (T : Trial) (k : ℕ) (s : Sample) (M : Model) (d : Bend) (b : Band)
    (ρ a e R : ℝ) (ext : Rep) (f : Rig) (X : V 4 → V 4) (L : Set (V 4))
    (C : ℝ) (cut : sph 2 → ℝ) : Prop extends Prep T k M d b where
  board : Board M d b (T.mode.order k) (chartOrder T k) (baseOrder T k) ρ a e R ext f X L
  data : ∀ x, tx 0 x ∈ M.Room ρ → rad x ≤ d.anchor + 0.01 * T.b.R →
    f.Ω (tx 0 x) = 1 ∧ Coord.sliceData f.phys 0 x = s.d x
  connect : ∀ x, rad x ∈ Ico (1.25 * T.b.R) (1.5 * T.b.R) → s.d x = base ext x
  doors : T.mode = .fold → Doors M d s
  fed : Fed T d R C f X L
  sailed : Sailed T k s d R cut f X L

namespace Manifest

variable {s : Sample} {ρ a e R : ℝ} {ext y : Rep} {f : Rig} {X : V 4 → V 4}
  {L : Set (V 4)} {C : ℝ} {cut : sph 2 → ℝ}
  (h : Manifest T k s M d b ρ a e R ext f X L C cut) {x : V 3}
include h
local notation "D" => d.patch M width
local notation "c" => cabin M e R ext f X

lemma full (hne : T.mode ≠ .fold) : D = entryDisk := by
  refine Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx, h.disk hne _ ?_⟩)
  rw [h.bend.rad_seat3]
  exact (h.bend.index_lt (rad_nonneg x)).le

lemma absent (hf : T.mode = .fold) : (0 : V 3) ∉ D := by
  intro hx
  apply h.miss hf
  rw [← h.seat_here (by simpa using h.bend.anchor.le)]
  exact hx.2

lemma cover (hf : T.mode = .fold) (hx : s.sec (sph.toSph x) ≤ rad x) :
    D ∈ 𝓝[entryDisk] x := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((h.doors hf).cover x hx)]
    with _ hx hs using ⟨hx, hs⟩

lemma inner [SecondAPI] (hy : Move ext y) (hx : x ∈ D) (hr : rad x < d.anchor) :
    Coord.sliceData f.phys 0 x = T.plug s y x := by
  have mem : tx 0 x ∈ M.Room ρ := by
    rw [← h.seat_here hr.le]
    exact (h.board.stop.mem _ (h.board.root_mem hx hr)).1
  rw [(h.data x mem (by linarith only [hr, h.valid.radius])).2, Trial.plug]
  split
  · rfl
  rename_i hi
  have rim : rad x ∈ Ico (1.25 * T.b.R) (1.5 * T.b.R) := by
    constructor <;> linarith only [hi, hr, h.play.anchor, h.valid.radius]
  rw [h.connect x rim]
  symm
  apply Coord.sliceData_congr
  apply phys_congr
  apply h.board.earlyR.same hy
  · rw [tx_zero, abs_zero]
    exact mul_nonneg (by norm_num) h.board.R_pos.le
  · rw [sp_tx]
    linarith only [hr, h.board.cut.wide, h.board.R_pos]

lemma outer (y : Rep) (hr : d.anchor ≤ rad x) :
    Coord.sliceData (corePhysical y) d.origin x = T.plug s y x := by
  rw [Trial.plug, ite_eq_right (by linarith only [hr, h.play.anchor, h.valid.radius]), h.origin]
  rfl

variable {P : Piece} {r : V 3 → P.M} {t v : V 4 → P.M}
  (hs : Served M d b (T.mode.order k) (cabin M e R ext f X) y f X L P r t v)
include hs

lemma lands [SecondAPI] (hy : Move ext y) : T.Lands (T.mode.order k) s y ⟨P, D, r⟩ where
  ok := by
    refine ⟨hs.ok, hs.foot, fun _ hx => hx.1, hs.face, hs.rim, fun θ => ?_, fun x hx hr => ?_⟩
    · have he := hs.mark θ
      rw [h.origin, mul_zero] at he
      exact he
    change P.W.g.data r x = (T.plug s y).scale m x
    rcases lt_or_ge (rad x) d.anchor with ha | ha
    · have germ : d.seat3 =ᶠ[𝓝 x] id := by
        filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds ha)] with y hy
        exact h.seat y ((le_of_lt hy).trans (by linarith only [h.valid.radius]))
      rw [hs.data_core x hx ha germ, Data.scale, h.inner hy hx ha]
      rfl
    · rw [hs.data_wing x ⟨ha, hr⟩, Data.scale, h.outer y ha]
      rfl
  full := h.full
  miss := h.absent
  cover hf _ _ := h.cover hf

/-! ### Transport of the core rays -/

local notation "σ" => Ray.seam (2 * R) 1

lemma starts (hx : rad x ≤ 1) : r x = v (tx 0 x) := by
  have hr := hx.trans_lt h.one
  rw [hs.starts x hr, h.seat_here hr.le]

omit h in
lemma ends {z : cyl} (hz : rad (sp (σ z)) < d.cut R) :
    t ∘ σ =ᶠ[𝓝 z] v ∘ X ∘ σ := by
  have cont := continuous_rad.comp (continuous_sp.comp (Ray.continuous_seam (2 * R) 1))
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds hz)] with _ hx
  exact hs.finish _ hx

lemma arrival [SecondAPI] [Ray.API] (hy : Move ext y) :
    Arrival k T s y b c C cut ⟨P, D, r⟩ t where
  lands := h.lands hs hy
  top := hs.top
  rays hq := by
    have ride := (h.fed hq).copy hs.copy hs.maps
    refine (ride.congr ?_ ?_).mono_right (fun _ hz => hz.1)
    · exact fun x hx => h.starts hs (le_trans hx (by norm_num))
    · exact fun _ hz => ends hs hz.2
  sheet hf := by
    obtain ⟨last, sailed⟩ := h.sailed hf
    have copy := hs.copy
    rw [hf] at copy
    refine (sailed.copy copy hs.maps).congr (fun θ => ?_) (fun θ => ends hs (last θ))
    have hz : rad (Ray.shell ((-s.sec) θ, θ)) < 1 := by
      have bd := (h.doors hf).bounds θ
      simp only [Ray.shell, Pi.neg_apply, neg_neg, rad_smul, rad_eq_one.mpr θ.2,
        abs_of_pos bd.1, mul_one]
      exact bd.2
    have cont : Continuous Ray.shell :=
      continuous_fst.neg.smul (continuous_subtype_val.comp continuous_snd)
    filter_upwards [(continuous_rad.comp cont).continuousAt.eventually (gt_mem_nhds hz)] with _ hw
    exact h.starts hs (le_of_lt hw)

end Manifest
end

variable [Scene] [Arenas]

omit [Arenas] in
lemma records [CoreRayAPI] (h : Prep T k M d b) {ρ a e : ℝ} {z : Depth} {f : Hy Rig}
    {s : Hy Sample} {X : Hy (V 4 → V 4)} {L : Hy (Set (V 4))}
    (rs : RaySet M (baseOrder T k) (chartOrder T k) d ρ a e z f m X L)
    (entry : T.mode = .fold → Ray.CutTends (toll k) s.sec T.sec) (he : e < b.gap) :
    ∃ C, ∃ cut : Hy (sph 2 → ℝ),
      (T.mode = .fold → Ray.CutTends k cut (fun θ => T.b.last θ.1)) ∧
      Ev (Fed T d z.R C f X L) ∧ Ev (Sailed T k s d z.R cut f X L) := by
  obtain ⟨C, hC⟩ : ∃ C, Ev (Fed T d z.R C f X L) := by
    by_cases hq : T.mode = .quiet
    · obtain ⟨C, hC⟩ := CoreRayAPI.quiet rs (h.quietLens hq)
      exact ⟨C, hC.mono fun g _ => g⟩
    · exact ⟨0, .of_forall (fun g => (hq g).elim)⟩
  by_cases hf : T.mode = .fold
  · have cost : (k : ℕ∞ω) + 32 ≤ chartOrder T k := by
      unfold chartOrder; rw [hf]
      change _ ≤ ((k + 32 : ℕ) : ℕ∞ω)
      norm_cast
    obtain ⟨cut, ht, hs⟩ := CoreRayAPI.fold rs (h.foldLens hf) (h.gap hf he)
      (le_trans (by decide) h.high) cost ((entry hf).of_le (by unfold toll; omega))
    exact ⟨C, cut, fun _ => ht, hC, hs.mono fun g _ => g⟩
  · exact ⟨C, fun _ => 0, fun g => (hf g).elim, hC, .of_forall (fun g => (hf g).elim)⟩

public theorem makeRun [Sparse] [ArenaAPI] [API] [SecondAPI] [SurfaceAPI]
    [CurvatureAPI] [Lor.PathTheory] [Piece.BasicAPI] [Piece.PasteAPI]
    [Trek.Capsule] [PadAPI] [PilotAPI] [SpanAPI] [TrimAPI]
    [PreAPI] [EvolveAPI] [CoreRayAPI] [Ray.API] [InletAPI] :
    RunAD where
  run k T s hk hv ha := by
    have hk' : 100 ≤ k + 132 := by omega
    obtain ⟨M, d, b, pf⟩ := PreAPI.prepare hv (t := k + 132)
      (by unfold toll; omega) (by omega)
    let h : Prep T k M d b := ⟨pf, hk, hv⟩
    have cost : 10 * (k + 132) + 1100 ≤ toll k := by unfold toll; omega
    obtain ⟨ρ, z, f, hf⟩ := EvolveAPI.evolve _ hk'
      (InletAPI.valid_mono hv cost) (InletAPI.ac_mono ha cost)
      pf.model pf.bend pf.play
    let u := Use.seed T.mode.pol
    have fore : u.bottomRadius Arenas.δ < d.anchor := by
      change 12000 < _
      linarith only [h.large]
    obtain ⟨δ, e, π₀, pass⟩ :=
      passage h.steps h.shape pf.model pf.strict hf.blend.pos fore hf.goodR hf.depth
    obtain ⟨L, v⟩ := pass f hf.blend hf.retain hf.agree
    let X : Hy (V 4 → V 4) := π₀ M (padding δ) f
    have rs : RaySet M (baseOrder T k) (chartOrder T k) d ρ (padding δ) e z f m X L :=
      ⟨pf.model, pf.bend, h.steps.mid, h.steps.jn, hf.blend.pos, v.pos.trans v.width, v.pos,
        .of_forall m_pos, hf.extended, v.drives.pier, v.drives.tends hf.firm,
        v.board.mono fun g => g.stop⟩
    obtain ⟨C, cut, ht, fed, sailed⟩ := records (s := s) h rs ha.sec v.gap
    have doors : Ev (T.mode = .fold → Doors M d s) :=
      ev_imp.mpr fun fold => h.doors (ev_const.mp fold) (ha.sec (ev_const.mp fold))
    refine ⟨b, cabin M e z.R (arena.ext u) f X, C, cut, pf.aim, v.ready,
      v.emits hf.firm ⟨pf.news, pf.news_zero⟩, ht, ?_⟩
    filter_upwards [v.board, hf.data, ha.agree, doors, fed, sailed]
      with i board data connect doors fed sailed y hy
    have man : Manifest T k s M d b ρ (padding δ) e z.R (arena.ext u) f X L C cut :=
      ⟨h, board, data, connect, doors, fed, sailed⟩
    obtain ⟨P, r, t, w, hs⟩ := board.sew hy
    exact ⟨_, _, man.arrival hs hy⟩

end Ride

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Bridge.makeCrossing
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Bridge.makeRun

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bridge

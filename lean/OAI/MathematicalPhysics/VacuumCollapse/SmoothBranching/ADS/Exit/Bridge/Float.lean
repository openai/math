module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchFloating
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APITrim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Ports at exit

The overlap with the long leg includes a marker (constant-time port).
It is both very early (on macroscopic scales) and very late (on core scales).
We manage possible updates in the exterior. This proves the port
assertion in `ReadyAPI` and will also be used when constructing the
exit solution in the first place.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
open scoped Ultra.Auction

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Large enough in core units for the band. -/
structure Late (b : Band) (R : ℝ) : Prop extends b.Ok where
  through : ∃ C, (∀ x, b.hi x ≤ C) ∧ C + 8 * b.gap < R
  abs_le : |b.early| < R

variable {b : Band} {R : ℝ}

theorem late (hb : b.Ok) : ∀ᶠ R in atTop, Late b R := by
  obtain ⟨C, hC⟩ := hb.bdd
  filter_upwards [eventually_gt_atTop (C + 8 * b.gap), eventually_gt_atTop |b.early|]
    with R hR hR'
  exact ⟨hb, ⟨C, fun x => (le_abs_self _).trans (hC x), hR⟩, hR'⟩

theorem Late.off (hb : Late b R) {p : V 4} (ht : R ≤ p 0)
    (hz : b.test (8 * b.gap) p) : sp p ≠ 0 := by
  obtain ⟨C, hC, hR⟩ := hb.through
  have : ret p < p 0 := hz.trans_lt
    (lt_of_le_of_lt (add_le_add_left (hC _) _) (hR.trans_le ht))
  exact rad_pos_iff.mp ((sub_lt_self_iff _).mp this)

variable [Request] [Design]

open Canvas

section Real
variable [Moment] {p : V 4}

/-- Small enough in macroscopic units. -/
structure Early (R : ℝ) : Prop where
  pos : 0 < R
  macro_lt : m * (8 * R) < r0

theorem rad_dilate : rad (sp (m • p)) = m * rad (sp p) := by
  rw [sp_smul, rad_smul, abs_of_pos m_pos]

namespace Early
variable (he : Early R)
include he

/-- In the short time slab. -/
theorem short (ht : |p 0| ≤ 5 * R) : |(m • p) 0| < 8 * r0 := by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos m_pos]
  calc
    _ ≤ m * (8 * R) := mul_le_mul_of_nonneg_left (by linarith only [ht, he.pos]) m_pos.le
    _ < 8 * r0 := by linarith only [he.macro_lt, r0_pos]

theorem small (hr : rad (sp p) ≤ 8 * R) : m * rad (sp p) < r0 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr m_pos.le) he.macro_lt

theorem inner (hr : rad (sp p) ≤ 8 * R) : m * rad (sp p) < π / 2 := by
  exact (he.small hr).trans (r0_lt_h.trans (h_lt_d.trans (d_lt_one.trans_le
    (by linarith only [Real.two_le_pi]))))

theorem mem (hr : rad (sp p) ≤ 8 * R) : p ∈ ball m :=
  (he.inner hr).le

end Early

/-- Effect of a move through the collar. -/
theorem through {ext y : Rep} (hy : Move ext y) (hp : p ∈ ball m)
    (ht : |(m • p) 0| ≤ 8 * r0) (hr : m * rad (sp p) ≤ 500 * r0) :
    dilate m y =ᶠ[𝓝 p] dilate m ext :=
  ((hy _ ht (by rwa [rad_dilate])).1 (by rwa [rad_dilate])).comp_tendsto
    (continuous_const_smul m).continuousAt

theorem Early.same {ext y : Rep} (he : Early R) (hy : Move ext y)
    (ht : |p 0| ≤ 5 * R) (hr : rad (sp p) ≤ 8 * R) :
    dilate m y =ᶠ[𝓝 p] dilate m ext :=
  through hy (he.mem hr) (he.short ht).le (by linarith only [he.small hr, r0_pos])

/-- Validity with margin. -/
def Sound (k : ℕ∞ω) (g : Rep) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝[ball m] p, Valid m k g q

theorem Sound.congr [API] {k : ℕ∞ω} {g g' : Rep}
    (h : Sound k g p) (he : g =ᶠ[𝓝 p] g') : Sound k g' p := by
  filter_upwards [h, eventually_nhdsWithin_of_eventually_nhds he.eventuallyEq_nhds]
    with q hq he using API.valid_congr hq he

theorem Sound.low {k j : ℕ∞ω} {g : Rep} (h : Sound k g p)
    (h₁ : 2 ≤ j) (h₂ : j ≤ k) : Sound j g p :=
  h.mono fun _ hv => hv.of_le h₁ h₂

private theorem dilate_sound [API] {k : ℕ∞ω} {g : Rep}
    (hv : ∀ᶠ q in 𝓝[ball m] p, Valid 1 k g (m • q)) : Sound k (dilate m g) p := by
  filter_upwards [hv] with q hq
  simpa only [one_mul] using API.valid_dilate m_pos hq

private theorem macro_near (ht : |(m • p) 0| < 8 * r0) :
    ∀ᶠ q in 𝓝[ball m] p, |(m • q) 0| ≤ 8 * r0 ∧ rad (sp (m • q)) ≤ π / 2 :=
  (eventually_nhdsWithin_of_eventually_nhds
    ((((continuous_apply 0).comp (continuous_const_smul m)).abs).continuousAt.eventually
      (ge_mem_nhds ht))).and
    (eventually_mem_nhdsWithin.mono fun _ hq => by rw [rad_dilate]; exact hq)

private theorem rad_near {r : ℝ} (hr : r < rad (sp (m • p))) :
    ∀ᶠ q in 𝓝[ball m] p, r ≤ rad (sp (m • q)) :=
  eventually_nhdsWithin_of_eventually_nhds
    (((continuous_rad.comp continuous_sp).comp
      (continuous_const_smul m)).continuousAt.eventually (le_mem_nhds hr))

private theorem far_sound [API] {ext y : Rep} (hy : Move ext y)
    (ht : |(m • p) 0| < 8 * r0) (hr : 100 * r0 < m * rad (sp p)) :
    Sound ∞ (dilate m y) p := by
  rw [← rad_dilate] at hr
  apply dilate_sound
  filter_upwards [macro_near ht, rad_near hr] with q hm hr
  exact (hy _ hm.1 hm.2).2 hr

/-- Exterior provided on the short slab. -/
def Reach (R l : ℝ) (y : Rep) : Prop :=
  ∀ p ∈ ball m, |p 0| ≤ 5 * R → l ≤ rad (sp p) → Sound ∞ (dilate m y) p

theorem Reach.move [API] {l : ℝ} {ext y : Rep} (hv : Reach R l ext)
    (he : Early R) (hy : Move ext y) : Reach R l y := by
  intro p hp ht hr
  rcases lt_or_ge (100 * r0) (m * rad (sp p)) with h | h
  · exact far_sound hy (he.short ht) h
  exact (hv p hp ht hr).congr
    (through hy hp (he.short ht).le (by linarith only [h, r0_pos])).symm

private theorem reach [API] {l a : ℝ} {ext : Rep} (hl : l < a)
    (hv : ∀ p ∈ Align.short, m * l ≤ rad (sp p) → Valid 1 ∞ ext p) (he : Early R) :
    Reach R a ext := by
  intro p hp ht hr
  have hr : m * l < rad (sp (m • p)) := by
    rw [rad_dilate]
    exact mul_lt_mul_of_pos_left (hl.trans_le hr) m_pos
  apply dilate_sound
  filter_upwards [macro_near (he.short ht), rad_near hr] with q hm hr
  exact hv _ ⟨hm.1.trans (by linarith only [r0_pos]), hm.2⟩ hr

variable {c : Cabin} {k : ℕ∞ω} {ext y : Rep}

/-- At any point of exterior agreement. -/
theorem over_eq (hy : Move ext y) (hp : p ∈ ball m)
    (ht : |(m • p) 0| ≤ 8 * r0) (ha : c.g =ᶠ[𝓝 p] dilate m ext) :
    c.over y =ᶠ[𝓝 p] dilate m y := by
  rcases lt_or_ge (300 * r0) (m * rad (sp p)) with hr | hr
  · exact Cabin.over_outer hr
  exact (Cabin.over_congr (ha.trans (through hy hp ht (by linarith only [hr, r0_pos])).symm)).2

omit [Request] [Design] [Moment] in
theorem five_of_mem (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ Icc R (4 * R)) :
    |t| ≤ 5 * R :=
  (abs_of_nonneg (hR.trans ht.1)).trans_le (ht.2.trans (by gcongr; norm_num))

/-- Going to a newer exterior preserves the slab chart conditions. -/
theorem over_ok [API] (hl : Late b c.R) (he : Early c.R) (hv : c.Ok b k ext)
    (hk : 2 ≤ k) (hi : k ≤ ∞) (hy : Move ext y) :
    Cabin.Ok ⟨c.R, c.over y⟩ b k y := by
  refine ⟨he.pos, fun p hp => ?_, fun p hp hu => ?_⟩
  · change p ∈ c.slab b at hp
    have ht := he.short (five_of_mem he.pos.le hp.2.1)
    rcases lt_or_ge (m * rad (sp p)) (300 * r0) with hr | hr
    · exact Sound.congr (hv.valid p hp) (Cabin.over_inner hr).symm
    have hr' : 8 * c.R < rad (sp p) := lt_of_not_ge fun hn => by
      linarith only [he.small hn, hr, r0_pos]
    have hu : ret p ≤ b.early + 3 := by
      unfold ret
      linarith only [hp.2.1.2, hr', (abs_lt.mp hl.abs_le).1, he.pos]
    exact ((far_sound hy ht (by linarith only [hr, r0_pos])).low hk hi).congr
      (over_eq hy hp.1 ht.le (hv.agree _ hp hu)).symm
  · change p ∈ c.slab b at hp
    exact over_eq hy hp.1 (he.short (five_of_mem he.pos.le hp.2.1)).le (hv.agree p hp hu)

/-- Horizontal section compactness. -/
theorem compact_slice (t : ℝ) : IsCompact {p ∈ ball m | p 0 = t} := by
  have e : {p ∈ ball m | p 0 = t} = tx t '' {x | rad x ≤ π / 2 / m} := by
    ext p
    refine ⟨fun hp => ⟨sp p, (le_div_iff₀' m_pos).mpr hp.1, by rw [← hp.2, tx_sp]⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    refine ⟨?_, tx_zero _ _⟩
    change m * rad (sp _) ≤ _
    rw [sp_tx]
    exact (le_div_iff₀' m_pos).mp hx
  rw [e]
  exact (isCompact_rad_le _).image (continuous_const.tx continuous_id')

theorem seam_compact (hl : Late b c.R) (hR : 0 ≤ c.R) : IsCompact (c.seam b) := by
  have e : c.seam b =
      {p ∈ {p ∈ ball m | p 0 = 2 * c.R} | b.zone (4 * b.gap) p} :=
    Set.ext fun _ => and_assoc.symm
  rw [e]
  obtain ⟨C, hC, hc⟩ := hl.through
  exact hl.toOk.compact_zone hC (compact_slice _) (fun p hp => by
    rw [hp.2]; linarith only [hc, hR, hl.pos])

theorem seam_alive (hl : Late b c.R) (hv : c.Ok b k y) (hk : 2 ≤ k) (hi : k ≤ ∞) :
    Alive m k c.g (c.seam b) :=
  ⟨m_pos, hk, hi, fun _ hp => hp.1,
    fun _ hp => hv.valid _ (Cabin.seam_subset hv.R_pos.le hl.pos.le hp)⟩

theorem over_port [API] (hl : Late b c.R) (he : Early c.R) (hv : c.Ok b k ext)
    (hk : 2 ≤ k) (hi : k ≤ ∞) (hy : Move ext y) :
    Alive m k (c.over y) (c.seam b) ∧ (c.port b y).Ok k := by
  have ha : Alive m k (c.over y) (c.seam b) :=
    seam_alive (c := ⟨c.R, c.over y⟩) hl (over_ok hl he hv hk hi hy) hk hi
  exact ⟨ha, ha.port (seam_compact hl he.pos.le) _ fun _ hp => hp.2.1⟩

end Real

variable [Scene] {z : Hy ℝ}

attribute [local price_def] r0

theorem big (h : GoodR z) : 1 ≺ z := h.large.strict

theorem top (h : GoodR z) : Near atTop z := by
  apply tendsto_atTop.2
  intro x
  change Ev (x ≤ z)
  price [big h, h.positive]

theorem early [Sparse] (h : GoodR z) : Ev (Early z) := by
  have hh : Huge 0 z := by
    intro x hx
    obtain ⟨x, e⟩ := std_zero_iff.mp hx
    filter_upwards [e, top h (eventually_gt_atTop x)] with i e hz using lt_of_eq_of_lt e hz
  have hr : Ev (m * (8 * z) < r0) := by
    price [h.positive, hh.same_poly, h.small]
  filter_upwards [h.positive, hr] with i hz hr using ⟨hz, hr⟩

theorem makeReady [API] [Sparse] : ReadyAPI where
  update {k ext b c} h := by
    have hk : (2 : ℕ∞ω) ≤ k := le_trans (by norm_num) h.low
    have hl : Ev (Late b c.R) := top h.radius (late h.band_ok)
    filter_upwards [hl, early h.radius, h.ok] with i hl he hv y hy
    exact ⟨over_ok hl he hv hk h.high hy, (over_port hl he hv hk h.high hy).2⟩

open Align

theorem arena_reach [Sparse] [API] [Arenas] [ArenaAPI] (u : Use)
    {a : ℝ} (ha : u.bottomRadius Arenas.δ < a) (h : GoodR z) :
    Ev (Reach z a (arena.ext u)) := by
  filter_upwards [early h, ArenaAPI.valid u] with i he hv using reach ha hv he

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Bridge.makeReady

open _root_.Filter _root_.Set Canvas
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Geometry for the cabin construction

* `a`: retarded-time margin in the placement chart
* `e`: margin for trimming to get the vacuum and a stopped piece
* `R`: marker half-time

First work out some real-variable arrangements.
-/

structure Shape (M : Model) (d : Bend) (b : Band) : Prop where
  band : b.Ok
  bend : d.Ok M
  quiet : M.quiet = b.full
  early : b.early + 100 ≤ M.sl.early
  end_le : M.quiet = false → ∀ x, x ≠ 0 → b.hi x + 9 * b.gap ≤ M.late x

/-- Specification of the trim margin. -/
structure Margin (M : Model) (d : Bend) (b : Band) (ρ a e : ℝ) : Prop
    extends Shape M d b where
  pos : 0 < e
  gap : e < b.gap
  width : e < a
  rho : 2 * e < ρ
  sleeve : ∀ q ∈ M.sl.Collar (2 * e), 0 < zed q →
    d.esc (M.sl.map q) = tx (q 0 + (zed q)⁻¹) ((zed q)⁻¹ • dir (sp q)) ∧
    DifferentiableAt ℝ d.esc (M.sl.map q)

/-- The marker is late enough. -/
structure LateCut (M : Model) (d : Bend) (b : Band) (e R : ℝ) : Prop
    extends Late b R where
  good : d.GoodCut R
  close : |2 * R - d.cut R - M.sl.early| ≤ e
  far : |M.sl.early| + e < R / 2
  wide : d.anchor < R / 2
  high : e⁻¹ < R / 2

variable {M : Model} {d : Bend} {b : Band} {ρ a e R : ℝ}

theorem Shape.margin (hs : Shape M d b) (hr : 0 < ρ) (ha : 0 < a) : ∃ e, Margin M d b ρ a e := by
  obtain ⟨δ, hδ, h⟩ := hs.bend.esc_sleeve
  obtain ⟨e, he, he'⟩ := exists_between
    (lt_min (lt_min hs.band.pos ha) (lt_min (half_pos hr) (half_pos hδ)))
  obtain ⟨⟨hg, hw⟩, hr, hδ⟩ := (show
    (e < b.gap ∧ e < a) ∧ e < ρ / 2 ∧ e < δ / 2 by simpa only [lt_min_iff] using he')
  refine ⟨e, hs, he, hg, hw, by linarith only [hr], fun q hq => h q ?_⟩
  have : 2 * e < δ := by linarith only [hδ]
  exact ⟨hq.1.trans this, hq.2.trans this⟩

theorem Margin.lateCut (hm : Margin M d b ρ a e) :
    ∀ᶠ R in atTop, LateCut M d b e R := by
  have later (c : ℝ) : ∀ᶠ R in atTop, c < R / 2 :=
    (eventually_gt_atTop (c * 2)).mono fun _ h => (lt_div_iff₀ (by norm_num)).mpr h
  filter_upwards [late hm.band, hm.bend.goodCut, hm.bend.cut_lim.eventually
    (Metric.closedBall_mem_nhds _ hm.pos), later (|M.sl.early| + e), later d.anchor, later e⁻¹]
    with R hl hg hc hf hw hh
  exact ⟨hl, hg, hc, hf, hw, hh⟩

structure Phase (M : Model) (d : Bend) (b : Band) (ρ a e R : ℝ) : Prop
    extends Margin M d b ρ a e where
  cut : LateCut M d b e R

variable {p : V 4}

namespace Phase

variable (h : Phase M d b ρ a e R)
include h

theorem R_pos : 0 < R := h.bend.anchor.trans h.cut.good.late

/-- Early slips in the slab are in exterior radii. -/
theorem remote (ht : p 0 ∈ Icc R (4 * R)) (hu : slip p ≤ M.sl.early + e) :
    R / 2 < rad (sp p) := by
  unfold slip at hu
  linarith only [ht.1, hu, h.cut.far, le_abs_self M.sl.early]

/-- Late slips are in core radii. -/
theorem little (ht : p 0 ∈ Icc R (4 * R)) (hu : M.sl.early - e ≤ slip p) :
    rad (sp p) < 5 * R := by
  unfold slip at hu
  linarith only [ht.2, hu, h.cut.far, neg_le_abs M.sl.early, h.R_pos]

theorem little' (ht : p 0 ∈ Icc R (4 * R)) (hu : M.sl.early - e ≤ slip p) :
    rad (sp p) ≤ 8 * R := by
  linarith only [h.little ht hu, h.R_pos]

theorem lower (ht : p 0 = 2 * R) (hr : rad (sp p) ≤ d.cut R) :
    M.sl.early - e ≤ slip p := by
  unfold slip
  linarith only [ht, hr, (abs_le.mp h.cut.close).1]

theorem upper (ht : p 0 = 2 * R) (hr : d.cut R ≤ rad (sp p)) :
    slip p ≤ M.sl.early + e := by
  unfold slip
  linarith only [ht, hr, (abs_le.mp h.cut.close).2]

theorem bound (ht : p 0 ∈ Icc R (4 * R)) (hz : b.zone (8 * b.gap) p)
    (fin : M.quiet = false) :
    slip p ≤ M.late (angle p) - e := by
  have hu : b.test (8 * b.gap) p := hz.resolve_left (by rw [← h.quiet, fin]; decide)
  have ne := h.cut.toLate.off ht.1 hu
  have hn : angle p ≠ 0 := rad_pos_iff.mp ((rad_dir ne).symm ▸ zero_lt_one)
  change slip p ≤ b.hi (angle p) + 8 * b.gap at hu
  linarith only [hu, h.end_le fin _ hn, h.gap]

theorem lane (ht : p 0 ∈ Icc R (4 * R)) (hz : b.zone (8 * b.gap) p)
    (hu : M.sl.early - e ≤ slip p) :
    p ∈ M.Lane a R :=
  ⟨ht, by linarith only [hu, h.width],
    fun fin => by linarith only [h.bound ht hz fin, h.pos, h.width]⟩

theorem retained (ht : p 0 ∈ Icc R (4 * R)) (hz : b.zone (8 * b.gap) p)
    (hu : M.sl.early + e ≤ slip p) :
    p ∈ M.Lane (-e) R :=
  ⟨ht, by rwa [sub_neg_eq_add], fun fin => by rw [← sub_eq_add_neg]; exact h.bound ht hz fin⟩

theorem marker (ht : p 0 = 2 * R) (hz : b.zone (4 * b.gap) p)
    (hr : rad (sp p) ≤ d.cut R) : p ∈ M.Marker d e R :=
  ⟨ht, hr, h.bound (by constructor <;> linarith only [ht, h.R_pos])
    (hz.mono (by linarith only [h.band.pos]))⟩

/-! ## Exact match on the overlap -/

variable {f : Rig} {γ : Rep}

private theorem through
    (ha : d.Agree M.sl ρ R f γ)
    (hu : |slip p - M.sl.early| < 2 * e) (hr : rad (sp p) ∈ Ioo (R / 2) (5 * R)) :
    d.Meets f γ (M.sl.entry p) ∧ d.esc (M.sl.entry p) = p ∧
      DifferentiableAt ℝ d.esc (M.sl.entry p) := by
  let q := plot (slip p) (rad (sp p))⁻¹ (sp p)
  have hr' : 0 < rad (sp p) := (half_pos h.R_pos).trans hr.1
  have hz : 0 < (rad (sp p))⁻¹ := inv_pos.mpr hr'
  have hp : 0 < 1 + (rad (sp p))⁻¹ := add_pos one_pos hz
  have he : zed q = (rad (sp p))⁻¹ := zed_plot (rad_pos_iff.mp hr') hp.le _
  have ht : q 0 = slip p := tx_zero ..
  have hi : (zed q)⁻¹ = rad (sp p) := by rw [he, inv_inv]
  have hq : q ∈ M.sl.Collar (2 * e) := by
    refine ⟨by rwa [ht], ?_⟩
    rw [he, abs_of_pos hz]
    exact lt_trans ((inv_lt_comm₀ hr' h.pos).mpr (h.cut.high.trans hr.1))
      (by linarith only [h.pos])
  have hz' : 0 < zed q := he.symm ▸ hz
  obtain ⟨he', hd⟩ := h.sleeve q hq hz'
  refine ⟨ha.collar q ⟨hq.1.trans h.rho, hq.2.trans h.rho⟩ hz'
    (by rw [hi]; exact Ioo_subset_Icc_self hr), ?_, hd⟩
  have hw : dir (sp q) = dir (sp p) := by
    unfold q plot
    rw [sp_tx, dir_smul hp, dir_dir]
  exact he'.trans (by rw [ht, hi, hw, slip, sub_add_cancel, rad_smul_dir, tx_sp])

theorem match_germ {j : ℕ∞ω} {X : V 4 → V 4}
    (ha : d.Agree M.sl ρ R f γ) (hx : PierOK M j ρ a R f X) (hj : 1 ≤ j)
    (ht : p 0 ∈ Icc R (4 * R)) (hz : b.zone (8 * b.gap) p)
    (hu : M.sl.early - e ≤ slip p) (hv : slip p ≤ M.sl.early + e) :
    d.esc ∘ X =ᶠ[𝓝 p] id ∧ Coord.pullback X f.phys =ᶠ[𝓝 p] γ := by
  have hu' : |slip p - M.sl.early| ≤ e := abs_le.mpr (by constructor <;> linarith only [hu, hv])
  have hx' : ∀ᶠ q in 𝓝 p, d.Meets f γ (X q) ∧ d.esc (X q) = q ∧
      DifferentiableAt ℝ d.esc (X q) := by
    have hc : Continuous (fun q => |slip q - M.sl.early|) :=
      (continuous_ret.sub continuous_const).abs
    filter_upwards [hx.sleeve p ht (hu'.trans h.width.le), hc.continuousAt.eventually
        (gt_mem_nhds (show |slip p - M.sl.early| < 2 * e by linarith only [hu', h.pos])),
      (continuous_rad.comp continuous_sp).continuousAt.eventually
        (Ioo_mem_nhds (h.remote ht hv) (h.little ht hu))] with q he hu hr
    rw [he]; exact h.through ha hu hr
  have he : d.esc ∘ X =ᶠ[𝓝 p] id := hx'.mono fun _ h => h.2.1
  refine ⟨he, ?_⟩
  filter_upwards [hx', he.eventuallyEq_nhds, (hx.chart _ (h.lane ht hz hu)).2.2.1]
    with q hq he hd
  rw [Coord.pullback, hq.1.2, Coord.pullback, ← pull_mul,
    ← jacmat_comp hq.2.2 (hd.differentiableAt (ne_of_gt (zero_lt_one.trans_le hj))), he.jacmat_eq,
    jacmat_id, pull_one, hq.2.1]

end Phase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bridge

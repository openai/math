module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Ensemble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastNullAPISlotsDemod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice

/-!
# Motion of labels in the core patch

On our window, a relevant label is accurately described by straight line
motion in chart coordinates. We compute its tag based on the momentum,
and verify that this coding matches path tests (see `Codes`).

The argument uses flatness at the nearby vertex and Lipschitz
dependence for short legs. Conversions for the chart need only a
first-order expansion at the north pole.

Then we treat a single packet pulled to the chart. We show that any
non-negligible spatial Fourier coefficient is in the component
of the label and has velocity close to the tagged velocity.
This uses all-order spatial packet estimates. In particular,
we check bounds for jets in the chart after modulation by the
constant chart frequency specified by the label. Combine this
with `Motion.follows` and we will obtain localization of wave shards.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Years Front WGeo

section Geography
/-! ## Straight-line motion in ambient space -/

section
open WGeo.Ray

private theorem glide [FlowTheory] {g : Ray.Metric} {t₀ a b K : ℝ} (hk : 0 ≤ K)
    (hg : Good g) (hf : ∀ s ξ, hroot (g (t₀, 1)) s ξ = rad ξ)
    (h : Ray.Estimates g 1 1 1 1 K 1) (s : Sense) (q : S3) {ξ : V 3} (hξ : ξ ≠ 0)
    (hb : |b - a| ≤ 1) :
    ‖(flow g s a b (q, ξ)).1.1 - q.1 - (b - a) • packQ (s.val • dir ξ) 0‖ ≤
      K * (|b - a| + |a - t₀| + dist q 1) * |b - a| := by
  let u := dir ξ
  have hu : rad u = 1 := rad_dir hξ
  have hn (z : S3) : (z, u).2 ≠ 0 := rad_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have band (z : S3) : Ray.band 1 1 (pack (z, u)) :=
    let hz : rad z.1 = 1 := by simp [rad, z.2]
    ⟨⟨hz.ge, hz.le⟩, ⟨hu.ge, hu.le⟩⟩
  let y : Args := (t₀, t₀, pack (1, u))
  have hy : y ∈ legs 1 1 1 := ⟨show |t₀ - t₀| ≤ 1 by simp, band _⟩
  have flat : (Ray.speed g s y).1 = packQ (s.val • dir ξ) 0 := by
    rw [Ray.speed, Ray.joint]
    dsimp only [y]
    rw [liftFlow_pack, hg.flow_self s t₀ (hn 1), hg.field_velocity s _ (pack_valid (hn 1))]
    change Ray.frame oneQ (space (rootRay (lift g (incl (t₀, 1))) s u)) = _
    have he : dir u = dir ξ := by rw [dir, hu, inv_one, one_smul]
    rw [lift_incl, ray_flat (hg.reg _) hf, Ray.frame, mulQ_one, he]
  have eq : (flow g s a b (q, u)).1 = (flow g s a b (q, ξ)).1 :=
    (congrArg Prod.fst (hg.flow_smul s a b (p := (q, ξ)) hξ
      (inv_pos.mpr (rad_pos_iff.mpr hξ))) : _)
  rw [← eq, ← flat]
  refine Ray.norm_of_deriv
    (f := fun t => (flow g s a t (q, u)).1.1 - q.1 - (t - a) • (Ray.speed g s y).1)
    (fun t => (Ray.speed g s (a, t, pack (q, u))).1 - (Ray.speed g s y).1) ?_ ?_ ?_
  · intro t _
    apply HasDerivAt.sub
    · simpa only [Ray.speed, Ray.joint, liftFlow_pack] using
        (hg.flow_fst_deriv s a t (hn q)).sub_const q.1
    · simpa using (((hasDerivAt_id' t).sub_const a).smul_const (Ray.speed g s y).1)
  · intro t ht
    let x : Args := (a, t, pack (q, u))
    have ht' := Set.abs_sub_left_of_mem_uIcc ht
    have hx : x ∈ legs 1 1 1 := ⟨ht'.trans hb, band _⟩
    have hf : ‖(Ray.speed g s x - Ray.speed g s y).1‖ ≤ ‖Ray.speed g s x - Ray.speed g s y‖ :=
      le_max_left ..
    refine (hf.trans ((h.speed s).lip hx hy)).trans (mul_le_mul_of_nonneg_left ?_ hk)
    change max |a - t₀| (max |t - t₀| (max (dist q 1) ‖u - u‖)) ≤ _
    rw [sub_self, norm_zero, max_eq_left dist_nonneg]
    refine max_le ?_ (max_le ?_ (le_add_of_nonneg_left (by positivity)))
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) dist_nonneg
    · exact le_add_of_le_of_nonneg ((abs_sub_le t a t₀).trans (add_le_add_left ht' _)) dist_nonneg
  · rw [hg.flow_self s _ (hn q)]
    simp

end

/-! ## Linearization of the chart at the north pole -/

section
open Matrix
namespace Cell

def arm (C : Cell) : Mat 3 3 := C.chart.sp.cot (C.chart.sp.loc 1)

/-- Linearized spatial displacement in ambient space. -/
def drift (C : Cell) : V 3 →ₗ[ℝ] V 4 where
  toFun x := packQ (C.armᵀ *ᵥ x) 0
  map_add' x y := by
    rw [mulVec_add]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (zero_add 0).symm
    · simp only [packQ_castSucc, Pi.add_apply]
  map_smul' c x := by
    rw [mulVec_smul]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (mul_zero c).symm
    · simp only [packQ_castSucc, Pi.smul_apply, RingHom.id_apply]

def Plumb (C : Cell) : Prop :=
  ∀ x, rad (C.arm *ᵥ x) = 16 * rad x

theorem plumb [LocalGeoAPI] [StagePt] {C : Cell} (h : C.head.Spherical) : Plumb C := by
  intro x
  have e := h.spatial (C.arm *ᵥ x)
  change rad (C.chart.sp.freq _ *ᵥ C.chart.sp.cot _ *ᵥ x) = _ at e
  rw [mulVec_mulVec, C.chart.sp.freq_cot, one_mulVec] at e
  linarith only [e]

variable {C : Cell} (h : Plumb C)
include h

theorem Plumb.orthogonal (x) :
    C.armᵀ *ᵥ C.arm *ᵥ x = (256 : ℝ) • x := by
  apply Ray.eq_of_dot
  intro y
  rw [mulVec_transpose, ← dotProduct_mulVec, smul_dotProduct, smul_eq_mul]
  have eq (z) : C.arm *ᵥ z ⬝ᵥ C.arm *ᵥ z = 256 * (z ⬝ᵥ z) := by
    rw [← rad_sq, h z, ← rad_sq]
    ring
  have e := eq (x + y)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_comm y x,
    dotProduct_comm (C.arm *ᵥ y) (C.arm *ᵥ x), eq] at e
  linarith only [e]

theorem Plumb.drift_rad [LocalGeoAPI] (x) :
    rad (C.drift x) = 16 * rad x := by
  obtain ⟨y, rfl⟩ : ∃ y, C.arm *ᵥ y = x := by
    refine ⟨C.chart.sp.freq (C.chart.sp.loc 1) *ᵥ x, ?_⟩
    rw [mulVec_mulVec, arm, C.chart.sp.cot_freq, one_mulVec]
  have eq (z : V 3) : rad (packQ z 0) = rad z := by
    rw [rad, dot_packQ, mul_zero, add_zero]
    rfl
  change rad (packQ _ 0) = _
  rw [eq, h.orthogonal, rad_smul, h y, abs_of_pos (by norm_num : (0:ℝ) < 256)]
  ring

theorem Plumb.drift_velocity (s : Sense) (x : V 3) :
    C.drift ((8 : ℝ)⁻¹ • velocity s (C.arm *ᵥ x)) = packQ (s.val • dir x) 0 := by
  change packQ (C.armᵀ *ᵥ _) 0 = _
  rw [velocity, mulVec_smul, mulVec_smul, h.orthogonal, h x, dir]
  simp only [smul_smul, div_eq_mul_inv, _root_.mul_inv_rev]
  ring_nf

end Cell

private theorem drift_error (q : S3) (z : V 3) :
    ‖packQ z 0 - (q.1 - (1 : S3).1)‖ ≤ ‖z - imQ q.1‖ + 2 * dist q 1 ^ 2 := by
  have h : 1 - reQ q.1 = rad (q.1 - (1 : S3).1) ^ 2 / 2 := by
    have e : q.1 ⬝ᵥ (1 : S3).1 = reQ q.1 := by
      change q.1 ⬝ᵥ packQ 0 1 = _
      nth_rw 1 [← packQ_imQ_reQ q.1]
      rw [dot_packQ, dotProduct_zero, zero_add, mul_one]
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, q.2, (1 : S3).2,
      dotProduct_comm (1 : S3).1, e]
    ring
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  refine Fin.lastCases ?_ (fun j => ?_)
  · change |0 - (reQ q.1 - 1)| ≤ _
    rw [zero_sub, neg_sub, h, abs_of_nonneg (by positivity)]
    apply le_add_of_nonneg_of_le (norm_nonneg _)
    have e := rad_le (q.1 - (1 : S3).1)
    norm_num at e
    change _ ≤ 2 * ‖q.1 - (1 : S3).1‖ ^ 2
    have he := pow_le_pow_left₀ (rad_nonneg _) e 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at he
    linarith only [he]
  · change ‖packQ z 0 _ - (q.1 _ - packQ 0 1 _)‖ ≤ _
    rw [packQ_castSucc, packQ_castSucc, Pi.zero_apply, sub_zero]
    exact le_add_of_le_of_nonneg (norm_le_pi_norm (z - imQ q.1) j) (by positivity)

end

/-! ## Coordinates -/

namespace Cell
variable [Period]

-- Time and spatial offsets, for use on the unwrapped patch.

def beat (C : Cell) (t : ℝ) : ℝ := (t - C.c.1) / (8 * C.R)
def downbeat (C : Cell) (u : ℝ) : ℝ := C.c.1 + u * (8 * C.R)
def seats (C : Cell) (q : S3) : V 3 := C.R⁻¹ • (C.focus .space q - C.base .space)
def stand (C : Cell) (x : V 3) : S3 := C.pt .space (C.base .space + C.R • x)

end Cell

variable [Request] [Design] [Scene] [LocalGeoAPI] {C : Hy Cell}
section

theorem Here.north_pole {q : Hy S3} (hq : Here .space C ⊤ q) (hc : Studio C) :
    Dist.dist q 1 ≲ C.R :=
  hq.dist (hc.peg .space)

theorem Here.axis {q : Hy S3} (hq : Here .space C ⊤ q) (hc : Studio C) :
    ‖C.drift (C.focus .space q - C.focus .space 1) - (q.1 - (1 : S3).1)‖ ≲ C.R ^ 2 := by
  obtain ⟨K, hk, ε, hε, h⟩ := SPatch.loc_mul
  have hn := hq.north_pole hc
  have hd : Ev (Dist.dist q 1 ≤ ε) := by ugrow [hn, hc.scale.radius_small, hε]
  suffices Ev (‖C.drift (C.focus .space q - C.focus .space 1) - (q.1 - (1 : S3).1)‖ ≤
      (K + 2) * Dist.dist q 1 ^ 2) by ugrow [this, hn]
  filter_upwards [hd, (hc.peg .space).chart hc.toArena] with _ he ⟨hv, hx⟩
  have e := (h C.chart.sp (C.chart.sp.loc 1) (hx.trans (by norm_num)) q he).2
  change C.chart.sp.valid 1 at hv
  rw [SPatch.pt_loc _ hv, mul_one] at e
  exact (drift_error q _).trans (by rw [add_mul]; exact add_le_add_left e _)

variable {q z : Hy S3}

theorem Here.seats (hq : Here .space C ⊤ q) (hc : Arena C) :
    ‖C.seats q‖ ≲ 1 := by
  unfold Cell.seats
  vgrow [hq.near hc, hc.scale.radius]

omit [LocalGeoAPI] in
theorem Arena.seats_eq (hc : Arena C) (q z : Hy S3) :
    Ev (C.R • (C.seats q - C.seats z) = C.focus .space q - C.focus .space z) := by
  filter_upwards [hc.scale.radius] with _ ⟨h, _⟩
  rw [Cell.seats, Cell.seats, ← smul_sub, smul_inv_smul₀ h.ne', sub_sub_sub_cancel_right]

theorem Here.seats_rate (hq : Here .space C ⊤ q) (hz : Here .space C ⊤ z)
    (hc : Arena C) :
    Dist.dist q z ≐ C.R * ‖C.seats q - C.seats z‖ := by
  apply ((hq.paired hc).rate (hz.paired hc)).trans
  vgrow! [hc.seats_eq q z]

theorem Here.drift (hq : Here .space C ⊤ q) (hz : Here .space C ⊤ z)
    (hc : Studio C) :
    ‖C.R • C.drift (C.seats q - C.seats z) - (q.1 - z.1)‖ ≲ C.R ^ 2 := by
  have e : Ev (C.R • C.drift (C.seats q - C.seats z) - (q.1 - z.1) =
      (C.drift (C.focus .space q - C.focus .space 1) - (q.1 - (1 : S3).1)) -
      (C.drift (C.focus .space z - C.focus .space 1) - (z.1 - (1 : S3).1))) := by
    filter_upwards [hc.seats_eq q z] with _ he
    rw [← map_smul, he, map_sub, map_sub, map_sub]
    abel
  vgrow [e, hq.axis hc, hz.axis hc]

theorem Arena.stand (hc : Arena C) {x : Hy (V 3)} (hx : ‖x‖ ≲ 1) :
    Here .space C ⊤ (C.stand x) ∧ Ev (C.seats (C.stand x) = x) := by
  have h : Ev (‖C.base .space + C.R • x‖ ≤ 25/64) := by
    have hs : Ev (‖C.R • x‖ ≤ 0.1) := by vgrow [hx, hc.scale.radius_small]
    filter_upwards [hc.base .space, hs] with _ ⟨_, hb⟩ ht
    exact (norm_add_le ..).trans ((add_le_add hb ht).trans (by norm_num))
  refine ⟨hc.here_top ?_, ?_⟩
  · apply ((paired_pt C h).rate (hc.paired .space)).1.trans
    simp only [add_sub_cancel_left]
    vgrow [hx]
  · filter_upwards [hc.scale.radius] with _ ⟨hr, _⟩
    change C.R⁻¹ • (C.chart.sp.loc (C.chart.sp.pt (C.base .space + C.R • x)) - _) = x
    rw [SPatch.loc_pt, add_sub_cancel_left, inv_smul_smul₀ hr.ne']

end

omit [Request] [Design] [Scene] [LocalGeoAPI] in
theorem rad_rate {n : ℕ} (x : Hy (V n)) : rad x ≐ ‖x‖ := by
  have h : Ev (‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖) :=
    .of_forall ⟨norm_le_rad _, rad_le _⟩
  ugrow [h]

omit [Request] [Design] [Scene] in
theorem drift_rate (h : Ev C.Plumb) (x : Hy (V 3)) :
    ‖C.drift x‖ ≐ ‖x‖ := by
  have e : Ev (rad (C.drift x) = 16 * rad x) := h.mono fun he => he.drift_rad _
  ugrow [e, rad_rate x, rad_rate (C.drift x)]

variable {t : Hy ℝ}

def During (C : Hy Cell) (t : Hy ℝ) : Prop := Ev (t ∈ C.scale.time)

section
omit [LocalGeoAPI]

theorem BasicScale.during (hc : BasicScale C) : During C C.c.1 := by
  unfold During
  filter_upwards [hc.radius] with _ ⟨h, _⟩
  change |C.c.1 - C.c.1| ≤ 0.001 * C.R
  rw [sub_self, abs_zero]; positivity

omit [Request] [Design] [Scene] in
theorem During.wide (ht : During C t) : Ev (t ∈ dWide C.R C.c.1) :=
  Ev.mono ht (fun h => dTime_sub h)

omit [Request] [Design] [Scene] in
theorem During.now (ht : During C t) : Now C ⊤ t :=
  ⟨0.001, WithTop.coe_lt_top _, ht⟩

theorem During.one (ht : During C t) (hc : BasicScale C) :
    Ev (|t - C.c.1| ≤ 1) := by
  ugrow [ht.now.cost, hc.radius_small]

omit [Request] [Design] [Scene] in
theorem During.beat (ht : During C t) :
    C.beat t ≲ 1 := by
  unfold Cell.beat
  ugrow [ht.now.cost]

theorem BasicScale.downbeat (hc : BasicScale C) {u : Hy ℝ} (hu : Ev (|u| ≤ 0.00011)) :
    During C (C.downbeat u) ∧ Ev (C.beat (C.downbeat u) = u) := by
  unfold During
  constructor
  · filter_upwards [hc.radius, hu] with _ ⟨h, _⟩ h'
    change |C.c.1 + u * (8 * C.R) - C.c.1| ≤ 0.001 * C.R
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 8 * C.R)]
    linarith only [mul_le_mul_of_nonneg_right h' h.le, h]
  · filter_upwards [hc.radius] with _ ⟨h, _⟩
    rw [Cell.beat, Cell.downbeat, add_sub_cancel_left, mul_div_cancel_right₀ _ (by positivity)]

theorem offset_seat {q : Hy S3} {Y : Hy (V 4)}
    (h : Ev (intoCube Y 0 = C.tick t))
    (hx : Ev (intoCube (space Y) = C.focus .space q)) :
    Ev (C.offset Y 0 = C.beat t ∧ space (C.offset Y) = C.seats q) := by
  filter_upwards [h, hx] with _ h0 hs
  constructor
  · change C.R⁻¹ * (intoCube Y 0 - C.base .cyl 0) = _
    rw [h0, Cell.tick, Cell.beat]; ring
  · have eb : space (C.base .cyl) = C.base .space := space_vecT ..
    change C.R⁻¹ • (intoCube (space Y) - space (C.base .cyl)) = _
    rw [hs, eb, Cell.seats]

end

/-! ## Labels -/

namespace Cell
variable [RakePt]

abbrev seat (C : Cell) (p : ℝ) (l : C.PlayerId p) (t : ℝ) : S3 :=
  (C.rake p).center t l

abbrev ref (C : Cell) (p : ℝ) (l : C.PlayerId p) : V 3 :=
  (C.rake p).mom C.c.1 l

def tone (C : Cell) (p : ℝ) (l : C.PlayerId p) : V 3 :=
  C.arm *ᵥ C.ref p l

-- `Period` is supplied by `Scene` at each index in hyper statements;
-- here we just need the pointwise version.

def tag [Period] (C : Cell) (p : ℝ) (l : C.PlayerId p) : Tag where
  q := C.seats (C.seat p l C.c.1)
  v := velocity ((C.rake p).side l) (C.tone p l)
  t := 0
  line := true

omit [Request] [Design] [Scene] [LocalGeoAPI] in
theorem tag_sound [Period] (C : Cell) (p l) : (C.tag p l).sound :=
  velocity_rad_le ..

end Cell

variable [RakeData] [Stage]

/-- Setup for a cell and a frequency, with good labels. -/
structure Seating (C : Hy Cell) (p : Hy ℝ) : Prop extends Studio C where
  high : High C p
  labels : Ev (GoodLabels p C.R C.c.1 (C.rake p))
  plumb : Ev C.Plumb

/-- In addition we ask for straight motion for relevant labels. -/
structure Motion (C : Hy Cell) (p : Hy ℝ) : Prop extends Seating C p where
  straight {l : Handle C p} (hl : Ev (l ∈ C.players p)) {t : Hy ℝ} (ht : During C t) :
    ‖C.seats (C.seat p l t) - (C.tag p l).atTime (C.beat t)‖ ≲ C.R

variable {p : Hy ℝ} {l : Handle C p}

theorem InTune.seating [KitSym] [LabelAPI] (hc : InTune C) (hp : High C p) :
    Seating C p where
  toStudio := hc.toStudio
  high := hp
  labels := LabelAPI.labels (hp.rakeScale hc.scale) _
  plumb := hc.round.spherical.mono fun h => Cell.plumb h

namespace Seating
variable (h : Seating C p)
include h

section
omit [LocalGeoAPI]

theorem rakeScale : RakeScale p C.R := h.high.rakeScale h.scale

theorem tight : Ev ((C.rake p).Tight p) :=
  h.labels.mono fun hl => hl.toTight

theorem mom (ht : During C t) (l : Handle C p) :
    ‖(C.rake p).mom t l‖ ≐ p := by
  suffices Ev (p / 2^44 ≤ ‖(C.rake p).mom t l‖ ∧ ‖(C.rake p).mom t l‖ ≤ 2^44 * p) by
    ugrow [this, h.high.pos]
  filter_upwards [h.labels, ht.wide] with _ ha ht
  exact ha.freq_band t ht _ _

theorem ref (l : Handle C p) : ‖C.ref p l‖ ≐ p :=
  h.mom h.scale.during l

theorem bend (ht : During C t) (l : Handle C p) :
    ‖(C.rake p).mom t l - C.ref p l‖ ≲ p * C.R := by
  have hf : Ev (‖(C.rake p).mom t l - C.ref p l‖ ≤
      0.01 * rad ((C.rake p).mom t l) * |t - C.c.1|) := by
    filter_upwards [h.labels, ht.one h.scale] with _ hg he
    exact (norm_le_rad _).trans (hg.freq_lip he _ _)
  ugrow [hf, h.mom ht l, ht.now.cost, rad_rate ((C.rake p).mom t l)]

theorem tone (l : Handle C p) : ‖C.tone p l‖ ≐ p := by
  have he : Ev (rad (C.tone p l) = 16 * rad (C.ref p l)) :=
    h.plumb.mono fun ha => ha _
  ugrow [he, h.ref l, rad_rate (C.tone p l), rad_rate (C.ref p l)]

theorem seat (hl : Ev (l ∈ C.players p)) (ht : During C t) :
    Here .space C ⊤ (C.seat p l t) := by
  refine ⟨0.005, WithTop.coe_lt_top _, ?_⟩
  unfold During at ht
  filter_upwards [hl, ht, h.labels] with _ hl ht hg
  obtain ⟨u, hu, hq⟩ := Cell.mem_players.mp hl
  change |t - C.c.1| ≤ 0.001 * C.R at ht
  change |u - C.c.1| ≤ 0.001 * C.R at hu
  rw [abs_sub_comm] at hu
  apply (dist_triangle (C.seat p l t) (C.seat p l u) C.c.2).trans
  apply (add_le_add (hg.pos_lip t u _ _) hq).trans
  change _ + 0.001 * C.R ≤ _
  linarith only [ht, hu, abs_sub_le t C.c.1 u]

end

theorem origin (hl : Ev (l ∈ C.players p)) : ‖(C.tag p l).q‖ ≲ 1 :=
  (h.seat hl h.scale.during).seats h.toArena

end Seating

/-! ## Obtaining straight motion -/

namespace InTune
variable [KitSym] [Pace] [Yard] [YardOptics] [Soft.Geo.Match]
  [Ray.FlowTheory] [Ray.ShortTheory] [Kit] [RakeDynamics]
  (hc : InTune C)
include hc

omit [LocalGeoAPI] [RakeData] [Pace] [YardOptics] [Ray.FlowTheory] [Ray.ShortTheory]
    [Kit] [RakeDynamics] in
theorem dome : Ev (∀ s ξ, hroot (Yard.dome C.vertex) s ξ = rad ξ) := by
  filter_upwards [Soft.Geo.Match.both, hc.round.root] with _ he hr s ξ
  rw [← he]
  exact hr s ξ

theorem glide_tag (h : Seating C p)
    (hl : Ev (l ∈ C.players p)) (ht : During C t) :
    ‖(C.seat p l t).1 - (C.seat p l C.c.1).1 -
      (t - C.c.1) • C.drift ((8 : ℝ)⁻¹ • (C.tag p l).v)‖ ≲ C.R ^ 2 := by
  have yard := YardOptics.circ.close
  obtain ⟨K, hk, est⟩ := yard.short 1 1 1 one_pos
  have hb : Ev (‖(C.seat p l t).1 - (C.seat p l C.c.1).1 -
      (t - C.c.1) • C.drift ((8 : ℝ)⁻¹ • (C.tag p l).v)‖ ≤
      K * (|t - C.c.1| + (|C.c.1 - C.epoch| : ℝ) + dist (C.seat p l C.c.1) 1) * |t - C.c.1|) := by
    have rays := RakeDynamics.rays h.rakeScale C.c.1
    filter_upwards [rays, h.labels, h.plumb, ht.one h.scale, hc.dome, yard.good,
      est 1 one_pos] with _ hr hl' hp ht hf hg he
    have flow : Ray.flow Yard.dome ((C.rake p).side l) C.c.1 t (C.seat p l C.c.1, C.ref p l) =
        (C.seat p l t, (C.rake p).mom t l) := hr _ _ _ _
    have gap := glide (t₀ := C.epoch) hk.le hg hf he ((C.rake p).side l) (C.seat p l C.c.1)
      (ξ := C.ref p l) (hl'.freq_ne _ _ _) ht
    rw [flow, ← hp.drift_velocity] at gap
    exact gap
  have hc₁ : Ev ((|C.c.1 - C.epoch| : ℝ) ≤ dist C.c C.vertex) :=
    .of_forall (le_max_left _ _)
  ugrow [hb, ht.now.cost, hc₁, hc.near, (h.seat hl h.scale.during).north_pole h.toStudio]

theorem motion [LabelAPI] (hp : High C p) : Motion C p := by
  have h := hc.seating hp
  refine ⟨h, ?_⟩
  intro l hl t ht
  let z : Hy (V 3) := C.seats (C.seat p l t) - (C.tag p l).atTime (C.beat t)
  change ‖z‖ ≲ C.R
  have eq : Ev (C.R • C.drift z =
      C.R • C.drift (C.seats (C.seat p l t) - C.seats (C.seat p l C.c.1)) -
        (t - C.c.1) • C.drift ((8 : ℝ)⁻¹ • (C.tag p l).v)) := by
    filter_upwards [hc.scale.radius] with _ ⟨hr, _⟩
    change C.R • C.drift (_ - (C.seats _ + C.beat t • (C.tag p l).v)) = _
    rw [← sub_sub, map_sub, smul_sub, map_smul, map_smul, smul_smul, smul_smul]
    rw [show C.R * C.beat t = (t - C.c.1) * 8⁻¹ by rw [Cell.beat]; field_simp]
  have h₁ := hc.glide_tag h hl ht
  have h₂ := (h.seat hl ht).drift (h.seat hl h.scale.during) h.toStudio
  have he : Ev (C.R • C.drift z =
      (C.R • C.drift (C.seats (C.seat p l t) - C.seats (C.seat p l C.c.1)) -
        ((C.seat p l t).1 - (C.seat p l C.c.1).1)) +
      ((C.seat p l t).1 - (C.seat p l C.c.1).1 -
        (t - C.c.1) • C.drift ((8 : ℝ)⁻¹ • (C.tag p l).v))) :=
    eq.mono (fun a => by rw [a, sub_add_sub_cancel])
  vgrow [h₁, h₂, he, hc.scale.radius, drift_rate h.plumb z]

end InTune

/-! ## Test lines -/

section
omit [LocalGeoAPI] [RakeData] [Stage]

open scoped Years.TimePrice RM.BudgetPrice SessionPrice in
theorem crossing_scale {δ} (hδ : δ = cross₁ ∨ δ = cross₂) :
    Ev (0 < N ^ (-δ)) ∧
    (pitch ≺ N ^ (-δ)) ∧
    (N ^ (-δ) ≺ 1) ∧
    (N ^ (-2 * δ) ≺ N ^ (-δ)) := by
  rcases hδ with rfl | rfl <;> price []

theorem BasicScale.radius_pitch (hc : BasicScale C) :
    C.R ≺ pitch := by
  ugrow [hc.fast, hc.high.pitch_sep, pitch_scale]

omit [Request] [Design] [Scene] in
theorem sound_bound {a : Hy Tag} (ha : Ev a.sound) : ‖a.v‖ ≲ 1 := by
  unfold Tag.sound at ha
  have he : Ev (‖a.v‖ ≤ rad a.v) := .of_forall (norm_le_rad _)
  ugrow [ha, he]

omit [Request] [Design] [Scene] in
theorem sound_at {a : Hy Tag} (ha : Ev a.sound) {u : Hy ℝ} (hu : u ≲ 1) :
    ‖a.atTime u‖ ≲ 1 ↔ ‖a.q‖ ≲ 1 := by
  unfold Tag.atTime
  constructor <;> intro h <;> vgrow! [h, sound_bound ha, hu]

end

section
omit [RakeData] [Stage]
variable {δ : ℝ} {a : Hy Tag}

theorem trial_speed (hc : Studio C) (hp : Ev C.Plumb)
    (hδ : δ = cross₁ ∨ δ = cross₂)
    (ha : Ev a.sound) (hl : ‖a.q‖ ≲ 1) :
    Ev (C.scale.Speed (fun t => C.stand (a.atTime (C.beat t))) δ) := by
  unfold LocalScale.Speed
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  let q : Hy S3 := C.stand (a.atTime (C.beat t))
  let z : Hy S3 := C.stand (a.atTime (C.beat s))
  obtain ⟨hq, eq⟩ := hc.stand ((sound_at ha (During.beat ht)).mpr hl)
  obtain ⟨hz, ez⟩ := hc.stand ((sound_at ha (During.beat hs)).mpr hl)
  let v : Hy (V 4) := C.R • C.drift (C.seats q - C.seats z)
  have hv : Ev (rad v ≤ |t - s|) := by
    filter_upwards [eq, ez, hp, ha, hc.scale.radius] with _ eq ez hp ha ⟨hr, _⟩
    change rad (C.R • C.drift (C.seats (C.stand _) - C.seats (C.stand _))) ≤ _
    rw [eq, ez, Tag.atTime, Tag.atTime, add_sub_add_left_eq_sub, ← sub_smul, map_smul,
      smul_smul, show C.R * (C.beat t - C.beat s) = (t - s) / 8 by
        unfold Cell.beat
        field_simp
        ring,
      rad_smul, hp.drift_rad, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
    unfold Tag.sound at ha
    linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg (t - s))]
  have he : Ev (rad (v - (q.1 - z.1)) ≤ C.R * N ^ (-δ)) := by
    have hd : ‖v - (q.1 - z.1)‖ ≲ C.R ^ 2 := hq.drift hz hc
    ugrow [hd, rad_rate (v - (q.1 - z.1)), hc.scale.radius,
      hc.scale.radius_pitch, crossing_scale hδ]
  filter_upwards [hv, he] with _ hv he
  have hb := rad_sub_le v (v - (q.1 - z.1))
  rw [sub_sub_cancel] at hb
  exact hb.trans (add_le_add (hv.trans (le_mul_of_one_le_left (abs_nonneg _)
    (by split <;> norm_num))) he)

omit [LocalGeoAPI] in
theorem trial_far (hc : BasicScale C) (hδ : δ = cross₁ ∨ δ = cross₂) :
    Ev (C.scale.Speed (fun _ => 1) δ) := by
  filter_upwards [hc.radius, (crossing_scale hδ).1] with _ ⟨hr, _⟩ hd t _ s _
  rw [sub_self, rad_zero]
  change 0 ≤ _ + C.R * N ^ (-δ)
  split <;> positivity

end

/-! ## Crossings -/

namespace Motion
variable (h : Motion C p) {δ : ℝ} (hδ : δ = cross₁ ∨ δ = cross₂)
include h

omit h [LocalGeoAPI] [Stage] in
theorem sound (l : Handle C p) : Ev (C.tag p l).sound :=
  .of_forall (Cell.tag_sound ..)

include hδ in
theorem approach (hl : Ev (l ∈ C.players p)) (ht : During C t)
    {z : Hy S3} (hz : Here .space C ⊤ z)
    (hc : ‖(C.tag p l).atTime (C.beat t) - C.seats z‖ ≺ N ^ (-δ)) :
    Ev (dist (C.seat p l t) z ≤ C.R * N ^ (-δ) / 4) := by
  have e : Ev (C.seats (C.seat p l t) - C.seats z =
      (C.seats (C.seat p l t) - (C.tag p l).atTime (C.beat t)) +
      ((C.tag p l).atTime (C.beat t) - C.seats z)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  vgrow [e, hc, h.straight hl ht, (h.seat hl ht).seats_rate hz h.toArena,
    h.scale.radius, h.scale.radius_pitch, crossing_scale hδ]

include hδ in
theorem crowds {a : Hy Tag} (ha : Ev a.sound)
    (hl : Ev (l ∈ C.players p)) (hc : Ev (Crowds δ a (C.tag p l))) :
    ‖a.q‖ ≲ 1 ∧ Ev (l ∈ C.scale.crossings (C.rake p)
      (fun t => C.stand (a.atTime (C.beat t))) δ) := by
  obtain ⟨u, hu⟩ := ev_exists.mp (hc.mono fun hh => hh rfl)
  obtain ⟨ht, eq⟩ := h.scale.downbeat (hu.mono fun hh => hh.1)
  let t : Hy ℝ := C.downbeat u
  have hg : ‖(C.tag p l).atTime (C.beat t) - a.atTime (C.beat t)‖ ≺ N ^ (-δ) := by
    suffices Ev (‖(C.tag p l).atTime (C.beat t) - a.atTime (C.beat t)‖ ≤ N ^ (-2 * δ)) by
      ugrow [this, crossing_scale hδ]
    filter_upwards [eq, hu] with _ he ⟨_, hg⟩
    rw [show C.beat t = u from he, ← dist_eq_norm, dist_comm]
    exact hg
  have hlm := (sound_at (sound l) ht.beat).mpr (h.origin hl)
  have ham : ‖a.atTime (C.beat t)‖ ≲ 1 := by
    vgrow! [hg, hlm, crossing_scale hδ]
  refine ⟨(sound_at ha ht.beat).mp ham, ?_⟩
  obtain ⟨hz, ez⟩ := h.stand ham
  let z : Hy S3 := C.stand (a.atTime (C.beat t))
  have hc' : ‖(C.tag p l).atTime (C.beat t) - C.seats z‖ ≺ N ^ (-δ) := by
    have e : Ev ((C.tag p l).atTime (C.beat t) - C.seats z =
        (C.tag p l).atTime (C.beat t) - a.atTime (C.beat t)) :=
      ez.mono (fun he => congrArg (_ - ·) he)
    vgrow [e, hg]
  have hb := h.approach hδ hl ht hz hc'
  unfold During at ht
  filter_upwards [hb, hl, ht] with _ hb hl ht
  refine ⟨Cell.mem_players.mp hl, t, ht, ?_⟩
  exact hb.trans (by
    have e := dist_nonneg.trans hb
    change _ ≤ C.R * N ^ (-δ)
    linarith only [e])

theorem tracks {q : Hy (ℝ → S3)}
    (hl : Ev (l ∈ C.players p)) (hc : Ev (Tracks C q (C.tag p l))) :
    Ev (l ∈ C.scale.crossings (C.rake p) q cross₂) := by
  obtain ⟨y, hy⟩ := ev_exists.mp (hc.mono fun hh => hh rfl)
  have ht : During C y.1 := by
    unfold During
    filter_upwards [hy, h.scale.radius] with _ hy ⟨hr, _⟩
    apply (show |y.1 - C.c.1| ≤ dist y C.c from le_max_left ..).trans
    exact hy.1.1.trans (mul_le_mul_of_nonneg_right (by norm_num) hr.le)
  have hz : Here .space C ⊤ y.2 :=
    ⟨0.0003, WithTop.coe_lt_top _, hy.mono fun hy => (le_max_right ..).trans hy.1.1⟩
  have hm := (hz.join h.toArena ht.now).focus h.toArena
  have e : Ev (intoCube (C.focus .cyl y) 0 = C.tick y.1) := by
    filter_upwards [hm.eq, ht.now.focus h.toArena y.2] with _ ha hb
    exact congrFun (ha.trans hb) 0
  have off := offset_seat e hm.space.eq
  have near : ‖(C.tag p l).atTime (C.beat y.1) - C.seats y.2‖ ≺ N ^ (-cross₂) := by
    suffices Ev (‖(C.tag p l).atTime (C.beat y.1) - C.seats y.2‖ ≤ pitch) by
      ugrow [this, crossing_scale (.inr rfl)]
    filter_upwards [hy, off] with _ hy ⟨e, e'⟩
    have hf : (C.tag p l).gap (C.offset (C.focus .cyl y)) ≤ pitch := hy.2
    rw [Tag.gap, ite_eq_left (by rfl), add_zero, e, e', dist_eq_norm] at hf
    exact hf
  have hb := h.approach (.inr rfl) hl ht hz near
  unfold During at ht
  filter_upwards [hy, ht, hl, hb] with _ hy ht hl hb
  refine ⟨Cell.mem_players.mp hl, y.1, ht, (dist_triangle _ y.2 _).trans ?_⟩
  apply (add_le_add hb hy.1.2).trans
  change _ ≤ C.R * N ^ (-cross₂)
  exact le_of_eq (by ring)

variable [RakePositive]
attribute [local instance] Cell.inh

theorem codes : Codes C p (C.tag p) where
  line δ hδ a ha := by
    by_cases hl : ‖a.q‖ ≲ 1
    · refine ⟨fun t => C.stand (a.atTime (C.beat t)),
        (trial_speed h.toStudio h.plumb hδ ha hl).and ?_⟩
      exact ev_forall'.mpr fun _ => ev_imp.mpr fun hj => ev_imp.mpr fun hc =>
        (h.crowds hδ ha hj hc).2
    · refine ⟨fun _ => 1, (trial_far h.scale hδ).and ?_⟩
      exact ev_forall'.mpr fun _ => ev_imp.mpr fun hj => ev_imp.mpr fun hc =>
        (hl (h.crowds hδ ha hj hc).1).elim
  path _ _ := ev_forall'.mpr fun _ => ev_imp.mpr fun hj => ev_imp.mpr (h.tracks hj)

end Motion

/-! ## Following a seat -/

theorem Motion.follows (h : Motion C p)
    (hl : Ev (l ∈ C.players p)) {Y : Hy (V 4)} {q : Hy S3} (ht : During C t)
    (hs : Ev (|C.beat t| ≤ 0.00008))
    (hm : Match .space C ⊤ q (space Y))
    (he : Ev (intoCube Y 0 = C.tick t))
    (hd : dist (C.seat p l t) q ≺ C.R * pitch) :
    Follows (C.tag p l) (C.offset Y) := by
  have off := offset_seat he hm.eq
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · have e : Ev ((C.tag p l).gap (C.offset Y) =
        ‖(C.seats (C.seat p l t) - C.seats q) -
          (C.seats (C.seat p l t) - (C.tag p l).atTime (C.beat t))‖) := by
      filter_upwards [off] with _ ⟨e, e'⟩
      rw [Tag.gap, ite_eq_left (by rfl), add_zero, e, e', dist_eq_norm, sub_sub_sub_cancel_left]
    vgrow [e, h.straight hl ht, hd, (h.seat hl ht).seats_rate hm.here h.toArena,
      h.scale.radius, h.scale.radius_pitch]
  · have m : Match .cyl C ⊤ (t, q) Y := by
      refine ⟨hm.here.join h.toArena ht.now, ?_⟩
      filter_upwards [he, hm.eq, ht.now.focus h.toArena q] with _ he eq hf
      rw [hf, ← he, ← eq]
      exact (vecT_space (intoCube Y)).symm
    exact m.offset h.toArena
  · refine ⟨0.00008, by norm_num, ?_⟩
    filter_upwards [off, hs] with _ h hs
    rwa [h.1]

end Geography

/-! ## Packets -/

open Filter
open scoped ContDiff Topology

/-- Synthesis column. -/
def finger (r : Rake) (t : ℝ) (l : r.Label) : SField WaveIx :=
  (r.matrix t)†.col l

/-- Corresponding spatial packet, and tests by shifted derivatives. -/
def touch (r : Rake) (w t : ℝ) (l : r.Label) (m : List (Fin 3)) : S3 → WaveVal :=
  stoFn (packetTest w (r.mom t l) m (finger r t l))

theorem touch_nil (r : Rake) (w t : ℝ) (l : r.Label) :
    touch r w t l [] = stoFn (finger r t l) := by
  rw [touch, packetTest_nil, MatOp.one_ap]

section
variable [BaseAPI]

theorem packet_fin {I : Type} {x : SField I} (hx : FinSupp x) (w ξ m) :
    FinSupp (packetTest w ξ m x) := by
  induction m with
  | nil => rwa [packetTest_nil, MatOp.one_ap]
  | cons i m ih =>
    rw [packetTest_cons, MatOp.smul_ap, MatOp.mul_ap_finSupp hx, MatOp.sub_ap,
      MatOp.smul_ap, MatOp.one_ap]
    exact (((colFin_sframeOp i).ap ih).sub (ih.smul _)).smul _

variable {p : ℝ} {r : Rake} (h : r.Tight p) (w t : ℝ) (l : r.Label) (m : List (Fin 3))
include h

theorem finger_fin : FinSupp (finger r t l) := h.matrix_rowFin t l

theorem touch_cm (n : ℕ) : Cm S3 n (touch r w t l m) :=
  cm_stoFn ((packet_fin (finger_fin h t l) ..).fits _)

theorem touch_cons (i q a) :
    touch r w t l (i :: m) q a =
      w * (Qderiv i (touch r w t l m) q a - Complex.I * r.mom t l i * touch r w t l m q a) := by
  have hf := finger_fin h t l
  simp only [touch]
  rw [packetTest_cons, MatOp.smul_ap, MatOp.mul_ap_finSupp hf, MatOp.sub_ap,
    MatOp.smul_ap, MatOp.one_ap, map_smul, map_sub, map_smul,
    Qderiv_stoFn ((packet_fin hf ..).fits _)]
  rfl

variable [LocalGeoAPI] (s : SPatch) (κ : V 3) (a : WaveIx)

theorem touch_chart (n : ℕ) : ContDiff ℝ n (fun x => touch r w t l m (s.pt x)) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (s.cmAt_pt (WithTop.coe_le_coe.mpr le_top)).mp ((touch_cm h w t l m n) _)

theorem touch_component (n : ℕ) : ContDiff ℝ n (fun x => touch r w t l m (s.pt x) a) :=
  contDiff_pi.mp (touch_chart h w t l m s n) a

/-- Packet after modulating away a reference chart frequency. -/
def hum (r : Rake) (w t : ℝ) (l : r.Label) (s : SPatch) (κ : V 3) (a : WaveIx)
    (m : List (Fin 3)) (x : V 3) : ℂ :=
  cis (-κ ⬝ᵥ x) * touch r w t l m (s.pt x) a

theorem hum_cd (n : ℕ) : ContDiff ℝ n (hum r w t l s κ a m) :=
  (contDiff_cis.comp (by unfold dotProduct; fun_prop : ContDiff ℝ n (fun x => -κ ⬝ᵥ x))).mul
    (touch_component h w t l m s a n)

theorem touch_pd (j : Fin 3) (x : V 3) :
    pd j (fun y => touch r w t l m (s.pt y) a) x =
      ∑ i, (s.cot x j i : ℂ) * Qderiv i (touch r w t l m) (s.pt x) a := by
  have cd := touch_chart h w t l m s 1
  have cm := touch_cm h w t l m 1
  rw [Nat.cast_one] at cd cm
  rw [pd_apply (cd.differentiable one_ne_zero x) a, pd, s.fderiv_pt (cm _), Finset.sum_apply]
  simp only [Pi.smul_apply, Complex.real_smul]

omit [BaseAPI] [LocalGeoAPI] h in
private theorem hum_ring (α k z c w : ℂ) (u v f : Fin 3 → ℂ) :
    w * (α * -k * z * c + z * ∑ i, u i * f i) =
      α * (w * (∑ i, u i * v i - k)) * (z * c) +
      ∑ i, u i * (z * (w * (f i - α * v i * c))) := by
  rw [mul_add, mul_sub, mul_sub, sub_mul, sub_eq_add_neg, add_comm (_ * (z * c)), add_assoc]
  refine congrArg₂ (· + ·) (by ring) ?_
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem hum_pd_aux (j : Fin 3) (x : V 3) :
    (w : ℂ) * pd j (hum r w t l s κ a m) x =
      Complex.I * ((w * ((s.cot x *ᵥ r.mom t l) j - κ j) : ℝ) : ℂ) * hum r w t l s κ a m x +
      ∑ i, (s.cot x j i : ℂ) * hum r w t l s κ a (i :: m) x := by
  have d : DifferentiableAt ℝ (fun y => cis (-κ ⬝ᵥ y)) x :=
    (contDiff_cis.differentiable (n := 1) one_ne_zero _).comp x (by unfold dotProduct; fun_prop)
  have cd := touch_component h w t l m s a 1
  rw [Nat.cast_one] at cd
  change _ * pd j ((fun y => cis (-κ ⬝ᵥ y)) * (fun y => touch r w t l m (s.pt y) a)) x = _
  rw [pd_mul d (cd.differentiable one_ne_zero x), touch_pd h, pd_cis_dot]
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_sum, hum, touch_cons h]
  exact hum_ring _ _ _ _ _ (fun i => s.cot x j i) (fun i => r.mom t l i)
    (fun i => Qderiv i (touch r w t l m) (s.pt x) a)

omit [BaseAPI] [LocalGeoAPI] h in
private theorem pd_scale {f : V 3 → ℂ} (hf : ContDiff ℝ 1 f) (w : ℝ) (j : Fin 3) (x : V 3) :
    pd j (fun y => f (w • y)) x = w • pd j f (w • x) := by
  have d : DifferentiableAt ℝ (w • (id : V 3 → V 3)) x := differentiableAt_id.const_smul _
  change pd j (f ∘ (w • id)) x = _
  rw [pd_comp (hf.differentiable one_ne_zero _) d, pd_const_smul, pd_id, map_smul]
  rfl

-- Recursion at scale w; write it using real scalar multiplications.

theorem hum_pd (j : Fin 3) (x : V 3) :
    pd j (fun y => hum r w t l s κ a m (w • y)) x =
      (w • (s.cot (w • x) *ᵥ r.mom t l - κ)) j •
        (Complex.I * hum r w t l s κ a m (w • x)) +
      ∑ i, s.cot (w • x) j i • hum r w t l s κ a (i :: m) (w • x) := by
  have cd := hum_cd h w t l m s κ a 1
  rw [Nat.cast_one] at cd
  rw [pd_scale cd]
  simp only [Complex.real_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hum_pd_aux h, mul_comm Complex.I, mul_assoc]

end

private theorem jet_pd {f : Hy (V 3 → ℂ)} {x : Hy (V 3)} {b : Budget} {A : Hy ℝ} {k : ℕ}
    (hc : Ev (ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) f)) (hv : ‖f x‖ ≲[b] A)
    (hg : ∀ j : Fin 3, JetAt b k A (pd j f) x) :
    JetAt b (k + 1) A f x := by
  refine JetAt.of_pds (hc.mono fun h => h.contDiffAt) ?_ (.const _)
  intro l hl
  obtain ⟨w, e⟩ := fixed_list hl
  have hw : w.length ≤ k + 1 := by
    obtain ⟨i, eq, h⟩ := (e.and hl).exists
    rwa [← eq]
  have ee : Ev (pds l f x = pds w f x) := e.mono fun he => by rw [he]
  suffices ‖pds w f x‖ ≲[b] A by vgrow [this, ee]
  clear e ee
  induction w using List.reverseRecOn with
  | nil => simpa only [pds_nil] using hv
  | append_singleton w j _ =>
    simp only [pds_append, pds_cons, pds_nil]
    apply (JetAt.pds (k := 0) w _).val
    exact (hg j).of_le (.of_forall (by simpa using hw))

/-! ## Width and decay -/

variable [Request] [Design] [Scene]

abbrev Cell.width (C : Cell) (p : ℝ) := rakeWidth p C.R

variable {C : Hy Cell} {p t : Hy ℝ}

theorem High.width (hp : High C p) (hc : BasicScale C) :
    Ev (0 < C.width p) ∧
    (C.width p ≐[coarse] 1) ∧
    (C.width p ≺[faint] C.R * pitch) ∧
    (1 ≺[faint] C.width p * p * pitch) ∧
    (C.width p * p * C.R ≺ 1) := by
  have he : Ev (0 < C.width p ∧ C.width p ^ 2 = C.R / p) := by
    filter_upwards [hp.pos, hc.radius] with _ a ⟨b, _⟩
    exact ⟨rakeWidth_pos a b, rakeWidth_sq a b⟩
  ugrow [he, hc.fast, hp.fast, hp.pitch_sep, pitch_scale, faint_coarse]

variable [RakeData] [Stage]

/-- Add packet estimates to the motion data. -/
structure Flute (C : Hy Cell) (p : Hy ℝ) : Prop extends Motion C p where
  profile {t : Hy ℝ} (ht : During C t) :
    RakeProfile (I := WaveIx) (C.rake p) (C.width p) t Prod.fst

theorem Motion.flute [Kit] [Yard] [RakeDynamics] (h : Motion C p) : Flute C p where
  toMotion := h
  profile ht := RakeDynamics.profile h.rakeScale ht.wide _

abbrev Cell.fing [RakePt] (C : Cell) (p t : ℝ) (l : C.PlayerId p) :=
  finger (C.rake p) t l

def Cell.steps [RakePt] (C : Cell) (p t : ℝ) (l : C.PlayerId p) (q : S3) : ℝ :=
  1 + dist q (C.seat p l t) / C.width p

namespace Flute
open scoped Ultra.JPrice
variable (h : Flute C p) {l : Handle C p} {q : Hy S3}
include h

theorem width_pos : Ev (0 < C.width p) :=
  (h.high.width h.scale).1

theorem width_small : C.width p ≺ 1 := by
  ugrow [h.high.width h.scale, h.scale.radius_small, pitch_scale]

theorem steps (t : Hy ℝ) (l : Handle C p) (q : Hy S3) :
    Ev (1 ≤ C.steps p t l q ∧ dist q (C.seat p l t) ≤ C.width p * C.steps p t l q) := by
  filter_upwards [h.width_pos] with _ w
  unfold Cell.steps
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [mul_add, mul_one, mul_div_cancel₀ _ w.ne']
    exact le_add_of_nonneg_left w.le

theorem touch_cost (ht : During C t) (l : Handle C p) (m : List (Fin 3))
    (q : Hy S3) (n : ℕ) :
    ‖touch (C.rake p) (C.width p) t l m q‖ ≲[faint]
      (C.width p ^ 2)⁻¹ / C.steps p t l q ^ n := by
  obtain ⟨K, hK, hk, he⟩ := (h.profile ht).packet m n
  have hf : Ev (C.steps p t l q ^ n * ‖touch (C.rake p) (C.width p) t l m q‖ ≤
      K / √(C.width p ^ 3)) :=
    he.mono fun he => he l.1 l.2 q
  have hn : Ev (0 < C.steps p t l q ^ n) :=
    (h.steps t l q).mono fun hh => pow_pos (zero_lt_one.trans_le hh.1) _
  ugrow [hf, hK, hn, h.width_pos, h.width_small]

theorem fing_cost (ht : During C t) (l : Handle C p) (q : Hy S3) (n : ℕ) :
    ‖stoFn (C.fing p t l) q‖ ≲[faint] (C.width p ^ 2)⁻¹ / C.steps p t l q ^ n := by
  simpa only [touch_nil] using h.touch_cost ht l [] q n

/-- Physical localization, whether the label is relevant or not. -/
theorem fing_loc (ht : During C t)
    (ha : ¬ ‖stoFn (C.fing p t l) q‖ ≺[coarse] 1) :
    dist q (C.seat p l t) ≺ C.R * pitch := by
  have hs : ¬ (1 ≺[faint] C.steps p t l q) := by
    intro hx
    apply ha
    exact power_decay hx (by ugrow [h.high.width h.scale]) (h.fing_cost ht l q)
  have hd : Ev (0 ≤ dist q (C.seat p l t)) := .of_forall dist_nonneg
  ugrow [hd, hs, h.steps t l q, h.high.width h.scale]

/-! ## Detuning -/

-- A zoom affine function has good jets upon subtracting a nearby constant.

omit [Request] [Design] [Scene] [RakeData] [Stage] h in
private theorem affine {b : Budget} {w D : Hy ℝ} {x z : Hy (V 3)}
    (hw : w ≲[b] D) (hz : ‖w • x - z‖ ≲[b] D) :
    AllJetAt b D (fun y => w • y - z) x := by
  have base : AllJetAt b 1 (fun y => y - x) x := by
    simp only [sub_eq_neg_add]
    apply AllJetAt.comp_add_left (-x) (f := fun y => y)
    simp only [neg_add_cancel]
    exact .id (by simp only [norm_zero]; ugrow [])
  have hh := (base.const_smul hw).mono (show D * 1 ≲[b] D by ugrow [])
  apply (hh.add (.const hz)).congr
  exact .of_forall (Eventually.of_forall (fun y => by simp only [smul_sub, sub_add_sub_cancel]))

variable [LocalGeoAPI] {x : Hy (V 3)}

omit [LocalGeoAPI] in
theorem zoom (hx : Ev (‖C.width p • x‖ ≤ 1/4)) :
    AllJetAt faint 1 (fun y => C.width p • y) x := by
  simpa only [sub_zero] using (affine (b := faint) (x := x) (w := C.width p) (z := 0)
    (D := 1) (by ugrow [h.width_small]) (by simp only [sub_zero]; ugrow [hx]))

theorem zoom_cot (hx : Ev (‖C.width p • x‖ ≤ 1/4)) :
    AllJetAt faint 1 (fun y => C.chart.sp.cot (C.width p • y)) x :=
  (h.zoom hx).comp_left (SPatch.jet_cot _ _ (hx.mono fun he => he.trans (by norm_num)))

/-- Detuning: difference between local and reference chart frequencies.
In units of inverse width it costs at most the number of steps,
also in jets at the width scale. -/
theorem detune (hl : Ev (l ∈ C.players p)) (ht : During C t)
    (hx : Ev (‖C.width p • x‖ ≤ 1/4)) :
    AllJetAt faint (C.steps p t l (C.pt .space (C.width p • x)))
      (fun y => C.width p •
        (C.chart.sp.cot (C.width p • y) *ᵥ (C.rake p).mom t l - C.tone p l)) x := by
  let z : Hy (V 3) := C.focus .space 1
  let q : Hy S3 := C.pt .space (C.width p • x)
  have hz : Paired .space C 1 z := (h.peg .space).paired h.toArena
  have hb : ‖C.width p • x - z‖ ≲ C.R * C.steps p t l q := by
    have hq : Paired .space C q (C.width p • x) :=
      paired_pt C (hx.mono fun v => v.trans (by norm_num))
    have e : dist q 1 ≐ ‖C.width p • x - z‖ := hq.rate hz
    have hd : Ev (0 ≤ dist q 1 ∧ 0 ≤ dist q (C.seat p l t) ∧
        dist q 1 ≤ dist q (C.seat p l t) + dist (C.seat p l t) 1) :=
      .of_forall ⟨dist_nonneg, dist_nonneg, dist_triangle ..⟩
    ugrow [e, hd, h.steps t l q, (h.seat hl ht).north_pole h.toStudio,
      h.high.width h.scale, pitch_scale]
  have hz' : Ev (‖z‖ ≤ 25/64) := hz.norm
  have e₁ : AllJetAt faint (C.R * C.steps p t l q)
      (fun y => C.width p • y - z) x :=
    affine (by ugrow [h.steps t l q, h.high.width h.scale, pitch_scale]) (by ugrow [hb])
  have e₂ : AllJetAt faint (1 * (C.R * C.steps p t l q))
      (fun y => C.chart.sp.cot (C.width p • y) - C.arm) x := by
    refine AllJetAt.comp_sub (g := fun _ => z) e₁ (h.zoom hx)
      (.const (by ugrow [hz'])) (fun u hu => SPatch.jet_cot _ _ ?_)
    filter_upwards [hx, hz', hu] with _ hx hz' hu
    simpa using (convex_closedBall 0 (25/64)).segment_subset
      (by simpa using hx.trans (by norm_num : (1:ℝ)/4 ≤ 25/64)) (by simpa using hz') hu
  have e₃ : AllJetAt faint (p * C.R * C.steps p t l q)
      (fun y => C.chart.sp.cot (C.width p • y) *ᵥ ((C.rake p).mom t l - C.ref p l) +
        (C.chart.sp.cot (C.width p • y) - C.arm) *ᵥ C.ref p l) x := by
    ajprice [h.zoom_cot hx, h.bend ht l, e₂, h.ref l, h.steps t l q]
  simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, sub_add_sub_cancel] at e₃
  exact (e₃.const_smul (show C.width p ≲[faint] C.width p from .rfl)).mono
    (by ugrow [h.high.width h.scale])

variable [BaseAPI]

/-- Jet iteration after demodulation. Keep arbitrary spatial decay,
since each use of the recursion can spend a moment on detuning. -/
theorem hum_jet (hl : Ev (l ∈ C.players p)) (ht : During C t)
    (hx : Ev (‖C.width p • x‖ ≤ 1/4)) (a : Hy WaveIx) (k : ℕ) :
    let s : Hy SPatch := C.chart.sp
    let w : Hy ℝ := C.width p
    let step : Hy ℝ := C.steps p t l (C.pt .space (w • x))
    let g : Hy (List (Fin 3) → V 3 → ℂ) :=
      fun m y => hum (C.rake p) w t l s (C.tone p l) a m (w • y)
    ∀ (m : List (Fin 3)) (n : ℕ),
      JetAt faint k ((w ^ 2)⁻¹ / step ^ n) (g m) x := by
  intro s w step g
  have val (m) (n : ℕ) : ‖g m x‖ ≲[faint] (w ^ 2)⁻¹ / step ^ n := by
    have e : Ev (‖g m x‖ ≤ ‖touch (C.rake p) w t l m (C.pt .space (w • x))‖) :=
      .of_forall (by
        intro
        dsimp only [g, hum]
        rw [norm_mul, norm_cis, one_mul]
        exact norm_le_pi_norm _ _)
    ugrow [e, h.touch_cost ht l m (C.pt .space (w • x)) n]
  have cd (m) (k : ℕ) : Ev (ContDiff ℝ k (g m)) :=
    h.tight.mono fun hh =>
      (hum_cd hh w t l m s _ a k).comp (by fun_prop : ContDiff ℝ k (fun x : V 3 => w • x))
  induction k with
  | zero =>
    intro m n
    apply JetAt.of_order_zero _ (val m n)
    simpa only [Nat.cast_zero] using (cd m 0).mono fun hh => hh.contDiffAt (x := x)
  | succ k ih =>
    intro m n
    apply jet_pd (cd _ _) (val m n)
    intro j
    suffices JetAt faint k ((w ^ 2)⁻¹ / step ^ n)
        (fun y => (C.width p •
            (C.chart.sp.cot (C.width p • y) *ᵥ (C.rake p).mom t l - C.tone p l)) j •
            (Complex.I * g m y) +
          ∑ i, C.chart.sp.cot (C.width p • y) j i • g (i :: m) y) x from
      this.congr (h.tight.mono fun hh => Eventually.of_forall (hum_pd hh w t l m s _ a j))
    apply JetAt.add
    · have e : Ev (1 ≤ step) := (h.steps t l (C.pt .space (w • x))).mono fun hz => hz.1
      have jd := (h.detune hl ht hx k).apply j
      have ji : JetAt faint k 1 (fun _ => Complex.I) x := .const (by ugrow [])
      exact (jd.smul (ji.mul (ih m (n + 1)) (.const _)) (.const _)).mono
        (by simp only [pow_succ]; ugrow [e])
    · apply JetAt.sum
      intro i _
      ajprice [h.zoom_cot hx, ih (i :: m) n]

end Flute

/-! ## Spatial Fourier localization -/

namespace Cell
variable [RakePt]

/-- Demodulated masked packet in the scaled variable. -/
def notelet (C : Cell) (p t : ℝ) (l : C.PlayerId p) (a : WaveIx) (y : V 3) : ℂ :=
  mask (hum (C.rake p) (C.width p) t l C.chart.sp (C.tone p l) a []) (C.width p • y)

/-- The spatial page pullback of a packet. -/
def pagelet (C : Cell) (p t : ℝ) (l : C.PlayerId p) : V 3 → WaveVal :=
  pagePull C .space (stoFn (C.fing p t l))

section
omit [Request] [Design] [Scene] [RakeData] [Stage]
variable [LocalGeoAPI] (C : Cell) (p t : ℝ) (l : C.PlayerId p) (a : WaveIx)

theorem notelet_supp (hw : 0 < C.width p) :
    tsupport (C.notelet p t l a) ⊆ Metric.closedBall 0 (C.width p)⁻¹ := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  have h : ‖C.width p • y‖ < 1/4 := (mask_ne hy).1
  rw [norm_smul, Real.norm_of_nonneg hw.le] at h
  rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hw]
  linarith only [h]

variable [BaseAPI]

theorem notelet_ft (hh : (C.rake p).Tight p) (hw : 0 < C.width p) (k : Λ 3) :
    ft (C.notelet p t l a) (C.width p • (freq k - C.tone p l)) =
      (C.width p ^ 3)⁻¹ • listenCf (C.pagelet p t l) k a := by
  let f := fun x => touch (C.rake p) (C.width p) t l [] (C.chart.sp.pt x) a
  have cf : Continuous (mask f) :=
    contDiff_meshCap.continuous.smul (touch_component hh _ _ _ _ _ _ 0).continuous
  have sf : HasCompactSupport (mask f) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V 3) (1/4))
    exact fun x hx => Metric.mem_closedBall.mpr
      ((dist_zero_right _).trans_le (mask_ne hx).1.le)
  have e : (fun x => C.pagelet p t l x a) = periodSum (mask f) := by
    funext x
    rw [mask_period]
    unfold f
    rw [touch_nil]
    rfl
  have ef (x) :
      mask (hum (C.rake p) (C.width p) t l C.chart.sp (C.tone p l) a []) x =
        cis (-C.tone p l ⬝ᵥ x) • mask f x :=
    smul_comm (meshCap x) (cis (-C.tone p l ⬝ᵥ x)) (f x)
  rw [listenCf, e, analyze_periodSum (cf.integrable_of_hasCompactSupport sf)]
  unfold notelet
  rw [ft_comp_smul _ hw, Fintype.card_fin, inv_smul_smul₀ hw.ne',
    funext ef, ft_cis_smul, sub_neg_eq_add, sub_add_cancel]

omit [LocalGeoAPI] in
theorem pagelet_off (hh : (C.rake p).Tight p) (ha : a ≠ l.2) (k : Λ 3) :
    listenCf (C.pagelet p t l) k a = 0 := by
  have hz (j) : C.fing p t l (j, a) = 0 := by
    change ((C.rake p).matrix t)†.get (j, a) l = 0
    have e : ((C.rake p).matrix t).get l (j, a) = 0 :=
      not_ne_iff.mp (fun hn => ha ((C.rake p).readFiber_same hn).symm)
    rw [MatOp.dag_get, e, map_zero]
  have e : (fun x => C.pagelet p t l x a) = 0 := by
    have hf : FinSupp (C.fing p t l) := finger_fin hh t l
    have ho (q) : stoFn (C.fing p t l) q a = 0 := by
      rw [← (hasSum_stoFn_apply (hf.fits _) q a).tsum_eq]
      simp only [hz, mul_zero, tsum_zero]
    funext x
    change meshCap (intoCube x) • stoFn (C.fing p t l) _ a = 0
    rw [ho, smul_zero]
  rw [listenCf, e, map_zero]; rfl

end
end Cell

namespace Flute
variable [LocalGeoAPI] [BaseAPI]
variable (h : Flute C p) {l : Handle C p}
include h

theorem notelet_jet (hl : Ev (l ∈ C.players p)) (ht : During C t)
    (a : Hy WaveIx) (k : ℕ) (x : Hy (V 3)) :
    JetAt faint k (C.width p ^ 2)⁻¹ (C.notelet p t l a) x := by
  by_cases hx : Ev (‖C.width p • x‖ ≤ 1/4)
  · have hu := h.hum_jet hl ht hx a k [] 0
    have hz := ((h.zoom hx) k).comp_left ((bump_meshCap faint).jet _ k) (.const _)
    simpa only [one_mul, pow_zero, div_one] using! hz.smul hu (.const _)
  · apply JetAt.zero.congr ((ev_not.mpr hx).mono ?_)
    intro _ v
    have e : ContinuousAt (fun y => ‖C.width p • y‖) x := by fun_prop
    filter_upwards [e.eventually (lt_mem_nhds (lt_of_not_ge v))] with y hy
    exact not_ne_iff.mp (fun h => (mask_ne h).1.not_ge (le_of_lt hy))

theorem pagelet_gap (hl : Ev (l ∈ C.players p)) (ht : During C t)
    {a : Hy WaveIx} {k : Hy (Λ 3)}
    (hn : ¬ ‖listenCf (C.pagelet p t l) k a‖ ≺[coarse] 1) :
    C.width p * ‖freq k - C.tone p l‖ ≲[faint] 1 := by
  let ξ : Hy (V 3) := C.width p • (freq k - C.tone p l)
  by_contra hg
  apply hn
  apply power_decay (A := brk ξ) (B := (C.width p ^ 2)⁻¹)
  · have hb : Ev (‖C.width p • (freq k - C.tone p l)‖ ≤ brk ξ) :=
      .of_forall (norm_le_brk _)
    vgrow [hb, hg]
  · ugrow [h.high.width h.scale]
  · intro n
    have hr := decay_ft (f := C.notelet p t l a) (x := 0) (r := (C.width p)⁻¹)
      (by ugrow [h.width_pos])
      (h.width_pos.mono (fun hw => C.notelet_supp p t l a hw))
      (h.notelet_jet hl ht a n) ξ
    have eq : Ev (ft (C.notelet p t l a) ξ =
        (C.width p ^ 3)⁻¹ • listenCf (C.pagelet p t l) k a) := by
      filter_upwards [h.tight, h.width_pos] with _ hh hw
      exact C.notelet_ft p t l a hh hw k
    have hb : Ev (0 < brk ξ ^ n) := .of_forall (pow_pos (brk_pos _) _)
    vgrow [hr, eq, hb, h.width_pos]

theorem pagelet_velocity (hl : Ev (l ∈ C.players p)) (ht : During C t)
    {a : Hy WaveIx} {k : Hy (Λ 3)}
    (hn : ¬ ‖listenCf (C.pagelet p t l) k a‖ ≺[coarse] 1) :
    Ev (dist (velocity a.1 (freq k)) (C.tag p l).v ≤ pitch) := by
  have e : Ev (a = l.2) := by
    have hne : Ev (0 < ‖listenCf (C.pagelet p t l) k a‖) := by ugrow [hn]
    filter_upwards [h.tight, hne] with _ hh hne
    exact not_ne_iff.mp (fun ha => norm_pos_iff.mp hne (C.pagelet_off _ _ _ _ hh ha _))
  have z : Ev (rad (C.tone p l) * ‖(C.tag p l).v - velocity a.1 (freq k)‖ ≤
      rad (freq k - C.tone p l)) := by
    filter_upwards [e] with _ he
    apply (mul_le_mul_of_nonneg_left (norm_le_rad _) (rad_nonneg _)).trans
    rw [he, ← neg_sub (C.tone p l), rad_neg]
    exact velocity_sub_le l.2.1 (C.tone p l) _
  have hz : Ev (0 ≤ rad (C.tone p l)) := .of_forall (rad_nonneg _)
  simp_rw [dist_comm (velocity _ _), dist_eq_norm]
  ugrow [h.pagelet_gap hl ht hn, z, hz, rad_rate (freq k - C.tone p l), rad_rate (C.tone p l),
    h.tone l, h.high.width h.scale, pitch_scale]

omit [BaseAPI] in
theorem pagelet_audible (hl : Ev (l ∈ C.players p)) (ht : During C t)
    (hs : Ev (|C.beat t| ≤ 0.00008))
    {Y : Hy (V 4)} (he : Ev (intoCube Y 0 = C.tick t)) :
    Audible (Follows (C.tag p l) (C.offset Y)) (C.pagelet p t l (space Y)) := by
  let q : Hy S3 := C.pt .space (intoCube (space Y))
  have hp : ‖C.pagelet p t l (space Y)‖ ≲ ‖stoFn (C.fing p t l) q‖ :=
    pagePull_point C .space (stoFn (C.fing p t l)) (space Y)
  constructor
  · have hf := h.fing_cost ht l q 0
    simp only [pow_zero, div_one] at hf
    ugrow [hf, hp, h.high.width h.scale, faint_coarse]
  · contrapose!
    intro hn
    have hd := h.fing_loc (l := l) (q := q) ht (by ugrow [hn, hp])
    have hz : Here .space C ⊤ q :=
      (h.seat hl ht).shift h.toArena (by
        change dist q (C.seat p l t) ≺ C.R
        ugrow [hd, pitch_scale])
    apply h.follows hl ht hs (Match.of_pt hz ?_) he (by simpa only [dist_comm] using hd)
    have hne : Ev (0 < ‖C.pagelet p t l (space Y)‖) := by ugrow [hn]
    filter_upwards [hne] with _ hne
    unfold Cell.pagelet pagePull at hne
    exact (mask_ne (norm_pos_iff.mp hne)).1.le.trans (by norm_num)

end Flute

/-! ## Solo clips -/

/-- Single-label movie. Each slice comes from synthesis
on that label with an at-most-polynomial amplitude (or is silent). -/
structure SoloMovie (C : Hy Cell) (p : Hy ℝ) (l : Handle C p) (f : Hy Frames) : Prop where
  relevant : Ev (l ∈ C.players p)
  field : Ev (Movie C f)
  slice (t : Hy ℝ) : Ev (f t = 0) ∨
    (During C t ∧ Ev (|C.beat t| ≤ 0.00008) ∧
      ∃ c : Hy ℂ, (‖c‖ ≲[coarse] 1) ∧ Ev (f t = c • C.pagelet p t l))

namespace SoloMovie
variable [LocalGeoAPI] {l : Handle C p} {f : Hy Frames}
  (hf : SoloMovie C p l f) (h : Flute C p)
include hf h

theorem audible (Y : Hy (V 4)) :
    Audible (Follows (C.tag p l) (C.offset Y)) (capture C f Y) := by
  let t : Hy ℝ := C.stamp (intoCube Y 0)
  change Audible _ (f t (space Y))
  rcases hf.slice t with hz | ⟨ht, hs, c, hc, he⟩
  · exact Audible.zero.congr (hz.mono fun e => congrFun e _)
  · have ho : Ev (intoCube Y 0 = C.tick t) := .of_forall (C.tick_stamp _).symm
    exact ((h.pagelet_audible hf.relevant ht hs ho).scale hc).congr
      (he.mono fun e => congrFun e _)

theorem located : Located C p (C.tag p l) (spool C p f) where
  sound := Motion.sound l
  witness := by
    refine ⟨asWave (capture C f), hf.field.mono ?_, fun Y => (hf.audible h Y).smaller ?_⟩
    · exact fun hh => ⟨asWave_per hh.capture_per, (asWave_cont hh.capture_cont).measurable, rfl⟩
    · have e : Ev (‖asWave (capture C f) Y‖ ≤ ‖capture C f Y‖) :=
        .of_forall (asWave_norm _ _)
      ugrow [e]

variable [BaseAPI]

theorem vel_slice (t : Hy ℝ) {k : Hy (Λ 3)} {a : Hy WaveIx}
    (hn : ¬ ‖listenCf (f t) k a‖ ≺[coarse] 1) :
    Ev (dist (velocity a.1 (freq k)) (C.tag p l).v ≤ pitch) := by
  rcases hf.slice t with hz | ⟨ht, _, c, hc, he⟩
  · have e : Ev (listenCf (f t) k a = 0) := by
      filter_upwards [hz] with _ hh
      rw [hh, (listenCf_lin k).map_zero]; rfl
    exact (hn (by vgrow [e])).elim
  · have e : Ev (listenCf (f t) k a = c • listenCf (C.pagelet p t l) k a) := by
      filter_upwards [he] with _ hh
      rw [hh, (listenCf_lin k).map_smul]; rfl
    exact h.pagelet_velocity hf.relevant ht (by vgrow [hn, e, hc])

theorem velocity_cap : VelocityCap p (spool C p f) (C.tag p l).v := by
  intro n hn hne
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  have ha : Ev (∃ a : WaveIx, n.2 = .inl a ∧ s = a.1) := by
    filter_upwards [hs] with _ hs
    generalize n.2 = u at hs ⊢
    cases u with
    | inl a => exact ⟨a, rfl, (Option.some.inj hs).symm⟩
    | inr _ => cases hs
  obtain ⟨a, ha⟩ := ev_exists.mp ha
  have e : Ev (∃ t, ‖spool C p f n‖ ≤ ‖listenCf (f t) (space n.1) a‖) := by
    filter_upwards [ha, hn, hf.field] with _ ha hn hh
    have eq : (n.1, Sum.inl a) = n := by rw [← ha.1]
    have hq := spool_note (C := C) (f := f) (show (n.1, Sum.inl a) ∈ notes p by rwa [eq])
    rw [eq] at hq
    rw [hq]
    exact (hh.component a).sample n.1
  obtain ⟨t, ht⟩ := ev_exists.mp e
  have v := hf.vel_slice h t (a := a) (k := space n.1) (by ugrow [ht, hne])
  filter_upwards [v, ha] with _ v ha
  rw [ha.2]
  exact v

end SoloMovie

theorem Flute.handles [LocalGeoAPI] [BaseAPI] [RakePositive]
    {u : CellReel C p} (h : Flute C p)
    (hs : ∀ {l : Handle C p} {a : Thread (C.rake p)},
      Solo C p l a → SoloMovie C p l (u a)) :
    Handles C p u (C.tag p) where
  toCodes := h.codes
  localize ha := (hs ha).located h
  velocity ha := (hs ha).velocity_cap h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

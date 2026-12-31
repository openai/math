module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Normal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam.Scroll

/-!
# Vertex gauge and sheet tests

We gauge the disk into polar normal coordinates at **all** marked
vertices. Then we give the teleology of a second gauge choice (actual
construction later). We test the ray sheets using a conormal defect or
"tone"; we prove that, once we have gauged for sufficiently good silence
of these sheets, we can get exact sheets by perturbing the metric. This
last step is the projection (`Patch`); we have to arrange it even outside
the time range where we care about vacuum near-solutions.

See ADS Y setup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Auction

open _root_.Set _root_.Filter _root_.Matrix Ultra DiskChart
open scoped Real Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Yard (flip polar)

abbrev PD := polarToDisk

/-! ## Transport in polar coordinates -/

section

variable {x : V 4}

lemma flip_0 (x : V 4) : flip x 0 = x 0 := tx_zero ..
lemma flip_sp (x : V 4) : sp (flip x) = -sp x := sp_tx ..
lemma flip_add (x y : V 4) : flip (x + y) = flip x + flip y := by
  simpa only [← flip_mulVec] using mulVec_add (-eta 4) x y

lemma flip_sub (x y : V 4) : flip (x - y) = flip x - flip y := by
  simpa only [← flip_mulVec] using mulVec_sub (-eta 4) x y

lemma flip_smul (t : ℝ) (x : V 4) : flip (t • x) = t • flip x := by
  simp only [← flip_mulVec, mulVec_smul]

lemma flip_tick (j : ℤ) : flip (tick j) = tick j := by simp [Yard.flip,tick]

lemma disk_tick (j : ℤ) (x : V 4) : PD (tick j + x) = tick j + PD x := by
  rw [polarToDisk_formula, polarToDisk_formula, time_row, sp_row, tick, ← tx_add, zero_add]

lemma disk_flip (x : V 4) : PD (flip x) = flip (PD x) := by
  rw [polarToDisk_formula, polarToDisk_formula, flip_0, flip_sp, rad_neg,
    smul_neg, Yard.flip, tx_zero, sp_tx]

lemma disk_tick_mem (j : ℤ) (x : V 4) : tick j + x ∈ PD.source ↔ x ∈ PD.source := by
  rw [mem_polarToDisk, mem_polarToDisk, sp_row]

lemma disk_flip_mem (x : V 4) : flip x ∈ PD.source ↔ x ∈ PD.source := by
  rw [mem_polarToDisk, mem_polarToDisk, flip_sp, rad_neg]

lemma pdmem (x : V 4) : PD.symm x ∈ PD.source := PD.map_target (mem_polarToDisk_target x)

lemma pdr (x : V 4) : PD (PD.symm x) = x := PD.right_inv (mem_polarToDisk_target x)

lemma disk_tick_symm (j : ℤ) (x : V 4) :
    PD.symm (tick j + x) = tick j + PD.symm x := by
  apply PD.injOn (pdmem _) ((disk_tick_mem ..).mpr (pdmem x))
  rw [pdr, disk_tick, pdr]

lemma disk_flip_symm (x : V 4) : PD.symm (flip x) = flip (PD.symm x) := by
  apply PD.injOn (pdmem _) ((disk_flip_mem ..).mpr (pdmem x))
  rw [pdr, disk_flip, pdr]

lemma pdiff (hx : x ∈ PD.source) : DifferentiableAt ℝ PD x :=
  (contDiffAt_polarToDisk (k := 1) hx).differentiableAt one_ne_zero

lemma pdiff_symm (x : V 4) : DifferentiableAt ℝ PD.symm x :=
  (contDiff_polarToDisk_symm (k := 1)).differentiable one_ne_zero _

lemma polar_eq (g : Rep) (x : V 4) :
    polar g x = pull (g (PD x)) (jacmat PD x) := rfl

lemma polar_bg (hx : x ∈ PD.source) :
    polar bg x = Canvas.emptyMetric x := pullback_polarToDisk hx

lemma jac_eq {f g : V 4 → V 4} (e : f =ᶠ[𝓝 x] g) : jacmat f x = jacmat g x := by
  unfold jacmat pd; rw [e.fderiv_eq]

lemma pull_tick {f : V 4 → V 4} (j : ℤ) (e : ∀ x, f (tick j + x) = tick j + f x)
    (g : Rep) :
    row (Coord.pullback f g) j = Coord.pullback f (row g j) := by
  funext x
  have he : jacmat f (tick j + x) = jacmat f x := by
    rw [← jac_lane]
    exact jac_eq (.of_forall fun y => by rw [lane,e,add_sub_cancel_left])
  unfold row Coord.pullback
  rw [e, he]

lemma polar_row (g : Rep) (j : ℤ) :
    row (polar g) j = polar (row g j) := pull_tick j (disk_tick j) g

def p_parity (g : Rep) : Prop :=
  ∀ x ∈ PD.source, pull (g (flip x)) (-eta 4) = g x

lemma Parity.polar {g : Rep} (h : Parity g) : p_parity (Yard.polar g) :=
  fun x hx => pull_flip disk_flip (pdiff hx) (pdiff ((disk_flip_mem x).mpr hx)) (h _)

lemma polar_parity {g : Rep} (h : p_parity g) (j : ℤ) : p_parity (row g j) := by
  intro x hx
  have e : flip (tick j + x) = tick j + flip x := by rw [flip_add,flip_tick]
  rw [row, ← e]
  exact h _ ((disk_tick_mem ..).mpr hx)

end

section

variable [Request] [Design] [Scene] [Sparse]

lemma Says.back {p : V 4} {φ : V 4 → V 4} {g : Hy Rep} {g₀ : Rep}
    (hs : Says (φ p) g₀ (row g))
    (hc : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ φ x)
    (he : ∀ j x, φ (tick j + x) = tick j + φ x) :
    Says p (Coord.pullback φ g₀) (row (Coord.pullback φ g)) := by
  refine ((hs.comp (.fixed hc)).pull (Says.fixed hc).jac).as ?_
  exact fun _ _ _ => .of_forall (by intro; rw [pull_tick _ (he _)]; rfl)

lemma Calm.polar_read {g : Hy Rep} (h : Calm g) {p : V 4} (hp : p ∈ PD.source) :
    Says p Canvas.emptyMetric (row (polar g)) :=
  ((h.read _).back ((PD.open_source.eventually_mem hp).mono
    (fun _ => contDiffAt_polarToDisk)) disk_tick).change
      ((PD.open_source.eventually_mem hp).mono (fun _ hx => (polar_bg hx).symm))

end

/-! ## Centering -/

open Align.Map

def width (p : V 4) := rad (sp p)
def co : V 4 → ℝ := fun p => p 0

lemma co_cd : ContDiff ℝ ∞ co := contDiff_apply ..

lemma width_cont : Continuous width :=
  continuous_rad.comp (contDiff_sp (m := ∞)).continuous

lemma width_flip (p : V 4) : width (flip p) = width p := by
  rw [width,flip_sp,rad_neg]; rfl

lemma width_off (p : V 4) (j : ℤ) : width (p - tick j) = width p := by
  rw [width,sp_sub,tick_sp,sub_zero]; rfl

lemma box_compact (R : ℝ) : IsCompact (box R) := by
  refine (isCompact_closedBall 0 R).of_isClosed_subset
    ((isClosed_le width_cont continuous_const).inter
      (isClosed_le co_cd.continuous.abs continuous_const)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp x, norm_tx]
  exact max_le hx.2 ((norm_le_rad _).trans hx.1)

lemma box_source {p : V 4} (hp : p ∈ box 1) : p ∈ PD.source :=
  mem_polarToDisk.mpr (hp.1.trans_lt (lt_trans (by norm_num) Real.pi_gt_three))

lemma box_near {p : V 4} {r R : ℝ} (h : r < R) (hp : p ∈ box r) : box R ∈ 𝓝 p :=
  inter_mem (width_cont.continuousAt.eventually (ge_mem_nhds (hp.1.trans_lt h)))
    (co_cd.continuous.abs.continuousAt.eventually (ge_mem_nhds (hp.2.trans_lt h)))

def center (g : Rep) (j : ℤ) : V 4 → V 4 := normal (row (polar g) j)

def bump (p : V 4) : ℝ := hood (width p)

lemma bump_cd : ContDiff ℝ ∞ bump := by
  have hf := contDiff_sp (n := 3) (m := ∞)
  unfold bump hood width
  simp only [rad_sq]
  exact (shutter_CD ..).comp (hf.dotProduct hf)

def slot (g : Rep) (j : ℤ) (p : V 4) : V 4 :=
  bump p • (PD (center g j p) - PD p)

def scatter (g : Rep) (p : V 4) : V 4 :=
  schedule (p 0) (fun j => slot g j (p - tick j))

/-- Center at each mark, in polar coordinates, with cutoffs. -/
def dial (g : Rep) (x : V 4) : V 4 :=
  x + scatter g (PD.symm x)

structure Centered (g : Rep) : Prop where
  spec (j : ℤ) : NormalSpec 1 0.8 (row (polar g) j)
  parity : Parity g

section

variable {g : Rep} {p : V 4}

lemma slot_off (g : Rep) (j : ℤ) (hp : 0.7 ≤ width p) : slot g j p = 0 := by
  rw [slot,bump,hood_zero (hp.trans (le_abs_self _)),zero_smul]

lemma scatter_off (g : Rep) (hp : 0.7 ≤ width p) : scatter g p = 0 := by
  unfold scatter schedule
  dsimp only
  rw [slot_off g _ (by rwa [width_off]),smul_zero]

lemma dial_off (g : Rep) {x : V 4} (hx : defZ x < 0.5) : dial g x = x := by
  rw [dial, scatter_off, add_zero]
  rw [width,rad_polarToDisk_symm]
  have h := Real.arccos_le_arccos hx.le
  rw [show (0.5:ℝ)=Real.cos (π/3) by rw [Real.cos_pi_div_three]; norm_num,
    Real.arccos_cos (by positivity) (by rarith [Real.pi_pos])] at h
  norm_num
  rarith [Real.pi_gt_three, h]

namespace Centered

variable (h : Centered g)
include h

lemma center_flip (j : ℤ) (hp : p ∈ box 0.8) : center g j (flip p) = flip (center g j p) := by
  rw [← flip_mulVec, ← flip_mulVec]
  exact (h.spec j).parity (fun x hx => by
    rw [flip_mulVec]
    exact polar_parity h.parity.polar j x (box_source hx)) p hp

lemma scatter_flip (p : V 4) : scatter g (flip p) = flip (scatter g p) := by
  by_cases hp : 0.7 ≤ width p
  · rw [scatter_off _ hp, scatter_off _ (by rwa [width_flip]), ← flip_mulVec, mulVec_zero]
  rw [scatter, flip_0, schedule, scatter, schedule, flip_smul]
  generalize key (p 0) = j
  by_cases ht : 0.7 ≤ |p 0 - Yard.time j|
  · rw [hood_zero ht,zero_smul,zero_smul]
  have hb : p - tick j ∈ box 0.8 := by
    constructor
    · change width _ ≤ _
      rw [width_off]
      exact (not_le.mp hp).le.trans (by norm_num)
    · rw [Pi.sub_apply,tick_time]
      exact (not_le.mp ht).le.trans (by norm_num)
  have e : flip p - tick j = flip (p - tick j) := by rw [flip_sub,flip_tick]
  simp only [slot, e, h.center_flip j hb, disk_flip, flip_smul, bump, width_flip]
  rw [flip_sub]

lemma dial_flip (x : V 4) : dial g (flip x) = flip (dial g x) := by
  rw [dial, disk_flip_symm, h.scatter_flip, dial, flip_add]

end Centered

lemma core (g : Rep) (j : ℤ) (hp : p ∈ box 0.5) :
    dial g (PD (tick j + p)) = PD (tick j + center g j p) := by
  have hm : p ∈ PD.source := mem_polarToDisk.mpr
    (hp.1.trans_lt (lt_trans (by norm_num) Real.pi_gt_three))
  rw [dial, PD.left_inv ((disk_tick_mem ..).mpr hm), scatter, time_row,
    schedule_inner (j := j) (by rw [add_sub_cancel_left]; exact hp.2)]
  have hw : |width p| ≤ 0.5 := by
    rw [width,abs_of_nonneg (rad_nonneg _)]; exact hp.1
  rw [add_sub_cancel_left,slot,bump,hood_one hw,one_smul,disk_tick,disk_tick]
  abel

lemma Centered.axis (h : Centered g) (j : ℤ) : dial g (tick j) = tick j := by
  have hz := core g j (p := 0) (by simp [box]; norm_num)
  rwa [center,(h.spec j).center,add_zero,polarToDisk_center (tick_sp j)] at hz

end

section

variable [Request] [Design] [Scene] [Sparse]
variable {g : Hy Rep} (h : Calm g)
include h

namespace Calm
open Ultra.Extensions

lemma input (j : Hy ℤ) : NormalInput 1 coin √M (row (polar g) j) := by
  refine ⟨zero_lt_one,le_rfl,?_,spray_small,?_⟩
  · refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨x,hx,hn⟩ := (box_compact 1).exists_near hp
    filter_upwards [(h.polar_read (box_source hx)).cd j hn,h.modes] with i hc hm
    exact ⟨hc, DiskChart.pull_symm _ _ (hm.symm _)⟩
  · intro p hp
    obtain ⟨x,hx,hn⟩ := (box_compact 1).exists_near hp
    exact (h.polar_read (box_source hx)).jet j hn

variable [NormalAPI]

lemma centered : Ev (Centered g) := by
  have he : Ev (∀ j, NormalSpec 1 0.8 (row (polar g) j)) :=
    ev_forall.mpr fun j => NormalAPI.exact_spec (h.input j) (by norm_num)
  filter_upwards [he,h.modes] with i he hm
  exact ⟨he,hm.parity⟩

lemma center_read {p : V 4} (hp : p ∈ box 0.7) : Says p id (center g) := by
  refine Says.of_jet contDiffAt_id fun j x hx => ?_
  have hb := hx.mem (box_near (by norm_num : (0.7:ℝ) < 0.8) hp)
  have hl : (0.8:ℝ) < 1 := by norm_num
  refine ⟨(h.centered.and hb).mono (fun u => (u.1.spec j).smooth x u.2),
    NormalAPI.small (h.input j) hl hb, fun _ hr =>
    NormalAPI.diff (h.input _) (h.input _) hl ?_ hb⟩
  intro x hx
  obtain ⟨y,hy,hn⟩ := (box_compact 1).exists_near hx
  exact fun _ => ((h.polar_read (box_source hy)).echo j hn hr _).sub_jet

lemma slot_read {p : V 4} (ht : |p 0| ≤ 0.7) :
    Says p (fun _ => 0) (slot g) := by
  rcases le_or_gt (width p) 0.7 with hp|hp
  · have hm := mem_polarToDisk.mpr
      (hp.trans_lt (lt_trans (by norm_num) Real.pi_gt_three))
    have hd : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ PD x :=
      (PD.open_source.eventually_mem hm).mono fun _ hx => contDiffAt_polarToDisk hx
    have hu := ((h.center_read ⟨hp,ht⟩).post PD hd).sub (.fixed hd)
    exact ((Says.standard bump_cd).smul hu).change (by simp)
  · refine (Says.const _).as fun _ _ hx => ?_
    filter_upwards [hx.mem (width_cont.continuousAt.eventually (le_mem_nhds hp))]
      with i hx using slot_off _ _ hx

lemma scatter_read (p : V 4) :
    Says p (fun _ => 0) (row (scatter g)) := by
  unfold row scatter
  refine scheduled (t₀ := co) ?_ ?_
  · exact (Says.standard co_cd).as fun _ _ _ =>
      .of_forall (by intro; rw [time_row, add_sub_cancel_left]; rfl)
  · intro l hl
    have hs := h.slot_read (p := p - tick l) (by rwa [Pi.sub_apply,tick_time])
    refine ((hs.offset l).comp (f₀ := fun x => x - tick l)
      (.standard (contDiff_id.sub contDiff_const))).as ?_
    exact fun _ _ _ => .of_forall (by intro; rw [tick_add]; congr 1; abel)

lemma dial_change : Change (dial g) (Function.invFun (dial g)) := by
  have hc : Gentle (dial g) (Function.invFun (dial g)) := by
    refine Gentle.intro (v := 0) ?_ ?_ (h.centered.mono fun h => h.dial_flip) ?_ ?_
    · simp only [norm_zero]
      exact .zero
    · exact .of_forall (by
        intro; refine ⟨rfl,fun _ hx => ?_⟩
        rw [zero_add,dial_off _ (hx.trans (by norm_num))])
    · exact .of_forall fun x hx => by rw [dial_off _ (by rw [hx]; norm_num)]; exact hx
    · intro p
      have hs := (h.scatter_read (PD.symm p)).comp (.standard contDiff_polarToDisk_symm)
      refine (Says.id.add hs).via (.of_forall fun _ => (add_zero _).symm) ?_
      exact fun _ _ _ => .of_forall (by
        intro
        rw [lane,dial,disk_tick_symm,add_assoc,add_sub_cancel_left]
        rfl)
  refine ⟨hc,hc.dressed.1.mono fun hd => hd.side.even_of_collar fun x hx => ?_⟩
  exact (z_CD.continuous.continuousAt.eventually (gt_mem_nhds
    (show defZ x < 0.5 by rw [hx]; norm_num))).mono fun _ => dial_off _

end Calm
end

/-- Gauss identity on a vertex box. -/
def RadialAt (g : Rep) (a : V 4 → ℝ) (r : ℝ) (j : ℤ) : Prop :=
  ∀ p ∈ box r, polar g (tick j + p) *ᵥ p =
    a (PD (tick j + p)) ^ 2 • ((eta 4) *ᵥ p)

/-- Gauss identity around every mark. -/
def Radial (g : Rep) (a : V 4 → ℝ) (r : ℝ) : Prop :=
  ∀ j, RadialAt g a r j

section

variable {g : Rep} {p : V 4} (h : Centered g)

/-- Dialing the polar chart amounts to the framed normal map in each row. -/
lemma dial_germ (g : Rep) (j : ℤ) (hp : p ∈ box 0.4) :
    lane (dial g) j ∘ PD =ᶠ[𝓝 p] PD ∘ center g j := by
  filter_upwards [box_near (by norm_num : (0.4:ℝ)<0.5) hp] with x hx
  rw [Function.comp_apply, lane, ← disk_tick, core _ _ hx, disk_tick, add_sub_cancel_left,
    Function.comp_apply]

include h

lemma Centered.jac (hc : ContDiff ℝ ∞ (dial g)) (j : ℤ) (hp : p ∈ box 0.4) :
    jacmat (dial g) (tick j + PD p) * jacmat PD p =
    jacmat PD (center g j p) * jacmat (center g j) p := by
  have hp' : p ∈ box 0.8 := ⟨hp.1.trans (by norm_num),hp.2.trans (by norm_num)⟩
  have dl : ContDiff ℝ ∞ (lane (dial g) j) :=
    (hc.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have dp := pdiff (box_source (p := p) ⟨hp.1.trans (by norm_num),hp.2.trans (by norm_num)⟩)
  have dq := pdiff (x := center g j p) (box_source (interior_subset ((h.spec j).maps hp')))
  have dc : DifferentiableAt ℝ (center g j) p :=
    ((h.spec j).smooth _ hp').differentiableAt (by decide)
  rw [← jac_lane, ← jacmat_comp (dl.differentiable (by decide) _) dp,
    jac_eq (dial_germ g j hp), jacmat_comp dq dc]

lemma Centered.radial (hc : ContDiff ℝ ∞ (dial g)) :
    Radial (get (dial g) g) (tint (dial g)) 0.4 := by
  intro j p hp
  have hh : Coord.pullback (center g j) (polar (row g j)) p *ᵥ p = eta 4 *ᵥ p := by
    rw [← polar_row]
    exact (h.spec j).gauss p ⟨hp.1.trans (by norm_num),hp.2.trans (by norm_num)⟩
  change row (polar (get (dial g) g)) j p *ᵥ p = _
  rw [polar_row, polar_eq, row, get, diskPull, pull_scale, DiskChart.pull_pull,
    h.jac hc j hp, ← disk_tick, core g j ⟨hp.1.trans (by norm_num),hp.2.trans (by norm_num)⟩,
    disk_tick j (center g j p), ← hh, ← DiskChart.pull_pull, smul_mulVec]
  rfl

end

/-! ## Radial tests in the canonical frame -/

section

open Ray

def test (n : V 3) : V 4 := tx (-1) n

def echo (A : Mat 4 4) (n : V 3) : ℝ :=
  bil A⁻¹ (test n) (test n)

lemma polar_frame (g : Rep) {p : V 4} (hp : p ∈ PD.source) :
    polar g p = pull (framed g (ESU.exp p)) (ESU.expJac p) := by
  have hs : ESU.exp p ∈ ESU.stereo.source := hp.2
  have he := jac_comp p (ESU.isChart_stereo.cdAt hs) (ESU.cd_exp _)
  rw [ESU.jac_exp, ← Matrix.mul_assoc] at he
  rw [framed_eq hs, diskFrame, ESU.stereo.left_inv hs, DiskChart.pull_pull,
    ← he, polar_eq, ← jac_flat4]
  rfl

lemma exp_det {p : V 4} (hp : p ∈ PD.source) : (ESU.expJac p).det ≠ 0 := by
  rw [ESU.expJac_det]
  exact pow_ne_zero _ (sinc_pos (rad_nonneg _) (mem_polarToDisk.mp hp)).ne'

lemma exp_fix (p : V 4) (t a : ℝ) :
    let v := tx t (a • dir (sp p))
    ESU.expJac p *ᵥ v = v ∧ (ESU.expJac p)ᵀ *ᵥ v = v := by
  have e : tx t (a • dir (sp p)) = vecT t 0 + a • vecT 0 (dir (space p)) := by
    rw [vecT_eq_tx,vecT_eq_tx, ← tx_smul, ← tx_add, mul_zero, add_zero, zero_add]
    rfl
  simp only [e, mulVec_add, mulVec_smul, ESU.expJac_time, ESU.expJac_dir,
    ESU.expJac_transpose_time, ESU.expJac_transpose_dir, and_self]

lemma echo_frame (g : Rep) {p : V 4} (hp : p ∈ PD.source) (a : ℝ) :
    let n := a • dir (sp p)
    echo (polar g p) n = echo (framed g (ESU.exp p)) n := by
  have h := ip_pull (framed g (ESU.exp p)) (exp_det hp) (tx (-1) (a • dir (sp p)))
    (tx (-1) (a • dir (sp p)))
  rw [(exp_fix ..).2, ← polar_frame _ hp] at h
  exact h

lemma eta_tx (t : ℝ) (v : V 3) : eta 4 *ᵥ tx t v = tx (-t) v := by
  simp only [← vecT_eq_tx, time_eta, eta_vecT]

lemma Gauss_frame (g : Rep) (j : ℤ) (b : ℝ) {p : V 4} (hp : p ∈ PD.source)
    (h : polar g (tick j + p) *ᵥ p = b • (eta 4 *ᵥ p)) :
    framed g (ESU.exp (tick j + p)) *ᵥ p = b • (eta 4 *ᵥ p) := by
  have hq := (disk_tick_mem j _).mpr hp
  have h₁ := (exp_fix (tick j + p) (p 0) (rad (sp p))).1
  have h₂ := (exp_fix (tick j + p) (-(p 0)) (rad (sp p))).2
  rw [sp_row,rad_smul_dir,tx_sp] at h₁
  rw [sp_row,rad_smul_dir, ← eta_tx, tx_sp] at h₂
  rw [polar_frame _ hq,pull, ← mulVec_mulVec,h₁, ← mulVec_mulVec] at h
  have hu : IsUnit (ESU.expJac (tick j + p))ᵀ := by
    rw [isUnit_iff_isUnit_det,det_transpose]
    exact isUnit_iff_ne_zero.mpr (exp_det hq)
  apply mulVec_injective_of_isUnit hu
  rw [h,mulVec_smul,h₂]

def pulseDir (s : Sense) (v : V 3) := s.val • dir v

def ray (s : Sense) (v : V 3) := tx (s.val * rad v) v

variable {v : V 3} {b : ℝ} {A : Mat 4 4}

lemma pulseDir_rad (hv : v ≠ 0) (s : Sense) : rad (pulseDir s v) = 1 := by
  rw [pulseDir,rad_smul,Sense.abs_val,rad_dir hv,one_mul]

lemma ray_mul (s : Sense) (v : V 3) :
    ray s v = (s.val * rad v) • tx 1 (pulseDir s v) := by
  rw [pulseDir, ← tx_smul,mul_one,smul_smul,mul_right_comm s.val,
    ← sq, val_sq,one_mul,rad_smul_dir]; rfl

lemma radial_echo (s : Sense) (hv : v ≠ 0) (hb : b ≠ 0) (hd : A.det ≠ 0)
    (h : A *ᵥ ray s v = b • (eta 4 *ᵥ ray s v)) :
    echo A (pulseDir s v) = 0 := by
  have h0 : s.val * rad v ≠ 0 :=
    mul_ne_zero (abs_pos.mp (by rw [Sense.abs_val]; exact zero_lt_one))
      (rad_pos_iff.mpr hv).ne'
  let n := pulseDir s v
  rw [ray_mul,mulVec_smul,mulVec_smul,eta_tx,smul_comm b] at h
  have e : b • test n = A *ᵥ tx 1 n := (smul_right_injective _ h0 h).symm
  apply (mul_eq_zero.mp _).resolve_left hb
  change b • ((test n) ⬝ᵥ A⁻¹ *ᵥ test n) = 0
  rw [← dotProduct_smul, ← mulVec_smul,e,mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec,
    test, ← vecT_eq_tx, ← vecT_eq_tx, dot_vecT, vecT_zero, space_vecT, mul_one]
  rw [rad_eq_one.mp (pulseDir_rad hv s),neg_add_cancel]

end

/-! ## Silence on the sheets -/

open Ray

def chime (j : ℤ) (s : Sense) (y : S3) : ℝ :=
  Yard.time j + s.val * S3.chi y

def pitch (s : Sense) (y : S3) : V 3 := pulseDir s (S3.log y)

def tone (f : Ray.Metric) (j : ℤ) (s : Sense) (y : S3) : ℝ :=
  echo (f (chime j s y, y)) (pitch s y)

variable {g : Rep} {f : Ray.Metric} {y : S3} {s : Sense} {j : ℤ}

def Silent (f : Ray.Metric) (r : ℝ := π) : Prop :=
  ∀ j s y, S3.chi y ∈ Ioo 0 π → S3.chi y ≤ r → tone f j s y = 0

def hit (j : ℤ) (s : Sense) (v : V 3) := tick j + ray s v

lemma sp_hit (j : ℤ) (s : Sense) (v : V 3) : sp (hit j s v) = v := by
  rw [hit,sp_row,ray,sp_tx]

lemma exp_hit (j : ℤ) (s : Sense) {v : V 3} (hv : rad v < π) :
    ESU.exp (hit j s v) = (chime j s (S3.exp v), S3.exp v) := by
  change ((hit j s v) 0, S3.exp (sp (hit j s v))) = _
  rw [sp_hit,hit,time_row,ray,tx_zero,chime,S3.chi_exp hv.le]

lemma hit_mem (j : ℤ) (s : Sense) {v : V 3} (hv : rad v < π) : hit j s v ∈ PD.source := by
  rwa [mem_polarToDisk,sp_hit]

lemma tone_polar (g : Rep) (j : ℤ) (s : Sense) {v : V 3} (hv : rad v < π) :
    tone (framed g) j s (S3.exp v) = echo (polar g (hit j s v)) (pulseDir s v) := by
  have h := echo_frame g (hit_mem j s hv) s.val
  rw [sp_hit,exp_hit j s hv] at h
  rw [tone,pitch,S3.log_exp hv]
  exact h.symm

lemma silent_polar {r : ℝ}
    (h : ∀ j s (v : V 3), v ≠ 0 → rad v < π → rad v ≤ r →
      echo (polar g (hit j s v)) (pulseDir s v) = 0) :
    Silent (framed g) r := by
  intro j s y hy hr
  have hl := S3.rad_log hy.2
  have hm := hl.trans_lt hy.2
  rw [← S3.exp_log hy.2, tone_polar _ _ _ hm]
  exact h j s _ (S3.log_ne_zero hy) hm (hl.trans_le hr)

lemma polar_det (h : Yard.Nice g) {x : V 4} (hx : x ∈ PD.source) :
    (polar g x).det ≠ 0 := by
  rw [polar_eq,pull,det_mul,det_mul,det_transpose]
  exact mul_ne_zero (mul_ne_zero (det_polarToDisk_ne hx) (det_sliced (h.sliced _)))
    (det_polarToDisk_ne hx)

lemma ray_box {s : Sense} {v : V 3} {r : ℝ} (h : rad v ≤ r) : ray s v ∈ box r := by
  simpa only [ray,box,mem_ofPred_eq,sp_tx,tx_zero,abs_mul,Sense.abs_val,one_mul,
    abs_of_nonneg (rad_nonneg v),and_self]

lemma Radial.silent {r : ℝ} {a : V 4 → ℝ} (h : Radial g a r) (hn : Yard.Nice g)
    (hp : ∀ x, 0 < a x) : Silent (framed g) r :=
  silent_polar fun j s _ hv hl hr =>
    radial_echo s hv (pow_ne_zero _ (hp _).ne') (polar_det hn (hit_mem j s hl))
      (h j _ (ray_box hr))

lemma tone_north (g : Rep) (j : ℤ) (s : Sense) (hy : 0 ≤ S3.z y) :
    tone (doubled g) j s y = tone (framed g) j s y := by
  rw [tone,doubled_pos (p := (chime j s y,y)) hy]; rfl

lemma chi_north : S3.chi y ≤ π/2 ↔ 0 ≤ S3.z y := Real.arccos_le_pi_div_two

lemma Silent.north {r : ℝ} (h : Silent (framed g) r) (hr : r ≤ π/2) :
    Silent (doubled g) r := by
  intro j s y hy hr'
  rw [tone_north _ _ _ (chi_north.mp (hr'.trans hr))]
  exact h _ _ _ hy hr'

lemma chi_minus (y : S3) : S3.chi (-y) = π - S3.chi y := Real.arccos_neg _

lemma pitch_minus (s : Sense) (hy : S3.chi y ∈ Ioo 0 π) :
    pitch (-s) (-y) = pitch s y := by
  have hm : S3.chi (-y) < π := by rw [chi_minus]; exact sub_lt_self _ hy.1
  unfold pitch pulseDir
  rw [S3.dir_log hm,S3.dir_log hy.2,show S3.xyz (-y) = - S3.xyz y from rfl,
    Sense.val_neg, dir_neg, neg_smul,smul_neg,neg_neg]

def stride (s : Sense) : ℤ := match s with
  | .pos => 1
  | .neg => -1

lemma time_stride (s : Sense) : Yard.time (stride s) = s.val * π := by
  cases s <;> simp [Yard.time,stride,Sense.val]

lemma chime_minus (j : ℤ) (s : Sense) (y : S3) :
    chime (j+stride s) (-s) (-y) = chime j s y := by
  rw [chime,chi_minus,time_add,time_stride,Sense.val_neg,chime]; ring

lemma tone_minus (h : ∀ p, f (ESU.opposite p) = f p) (hy : S3.chi y ∈ Ioo 0 π) :
    tone f j s y = tone f (j + stride s) (-s) (-y) := by
  unfold tone
  rw [chime_minus,pitch_minus _ hy,← h (chime j s y,y)]; rfl

lemma Silent.doubled_full (hs : Silent (framed g))
    (h : ∀ p, doubled g (ESU.opposite p) = doubled g p) : Silent (doubled g) := by
  intro j s y hy _
  rcases le_total 0 (S3.z y) with hp|hp
  · rw [tone_north _ _ _ hp]
    exact hs _ _ _ hy hy.2.le
  · have hy' : S3.chi (-y) ∈ Ioo 0 π := by
      rw [chi_minus]; exact ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩
    rw [tone_minus h hy, tone_north _ _ _ (show 0 ≤ S3.z (-y) from neg_nonneg.mpr hp)]
    exact hs _ _ _ hy' hy'.2.le

lemma pitch_unit (s : Sense) (hy : S3.chi y ∈ Ioo 0 π) : rad (pitch s y) = 1 :=
  pulseDir_rad (S3.log_ne_zero hy) s

lemma pitch_heading (s : Sense) (y : S3) : pitch s y = s.val • heading 1 y := by
  simp [pitch,pulseDir,heading]

lemma Silent.arrive [FlowTheory] {r ρ C : ℝ} (hs : Silent f r)
    (h : CutRadius ρ C) (hg : Mild f ρ)
    (j : ℤ) (s : Sense) (hy : S3.chi y ≤ r) (hy' : S3.chi y ≤ 2.3) :
    arrival f s (Yard.time j) 1 y = chime j s y := by
  rw [chime,← arc_one]
  refine h.aligned hg hy' ?_ (arc_one y).le
  intro z hz ha
  rw [arc_one] at ha
  have hm := hs j s z ⟨by rw [← arc_one]; exact arc_pos hz,
    lt_of_le_of_lt (ha.trans hy') (lt_trans (by norm_num) Real.pi_gt_three)⟩ (ha.trans hy)
  rw [tone,chime,pitch_heading] at hm
  simp only [arc_one,vecT_eq_tx]
  exact hm

lemma Silent.orbit (hs : Silent f) (j : ℤ) (s : Sense) (n : S2)
    {r : ℝ} (hr : r ∈ Ioo 0 π) :
    echo (f (Yard.time j + s.val*r, S3.polar (s.val*r) n)) n.val = 0 := by
  have h : rad ((s.val*r) • n.val) = r := by
    rw [rad_smul,rad_eq_one.mpr n.2,abs_mul,Sense.abs_val,one_mul,mul_one,abs_of_pos hr.1]
  have hl := h.trans_lt hr.2
  rw [S3.polar_exp]
  have he := (S3.chi_exp hl.le).trans h
  have hz := hs j s _ (he.symm ▸ hr) (he.trans_lt hr.2).le
  rwa [tone,chime,he,pitch,pulseDir,S3.log_exp hl,dir,h,
    smul_comm s.val,smul_smul s.val, ← mul_assoc, ← sq, val_sq, one_mul,
    inv_smul_smul₀ hr.1.ne'] at hz

lemma orbit_cont (hc : Continuous f) (hd : ∀ p, (f p).det ≠ 0) (j : ℤ) (s : Sense) (n : S2) :
    Continuous (fun r => echo (f (Yard.time j + s.val*r, S3.polar (s.val*r) n)) n.val) := by
  simp only [S3.polar_exp]
  have hr : Continuous (fun r : ℝ => s.val * r) := continuous_const.mul continuous_id
  have ha : Continuous (fun r : ℝ =>
      ((Yard.time j + s.val*r, S3.exp ((s.val*r) • n.val)) : ESU)) :=
    (continuous_const.add hr).prodMk
      ((S3.cd_exp (k := 1)).continuous.comp (hr.smul continuous_const))
  have hi : Continuous (fun p => (f p)⁻¹) := by
    rw [continuous_iff_continuousAt]
    exact fun p => (contDiffAt_matrix_inv (k := 1) (hd p)).continuousAt.comp hc.continuousAt
  exact continuous_const.dotProduct ((hi.comp ha).matrix_mulVec continuous_const)

lemma Silent.orbit_le (hs : Silent f) (hc : Continuous f) (hd : ∀ p, (f p).det ≠ 0)
    (j : ℤ) (n : S2) {r : ℝ} (hr : |r| ≤ π) :
    echo (f (Yard.time j + r, S3.polar r n)) n.val = 0 := by
  obtain ⟨s,he⟩ : ∃ s : Sense, s.val * |r| = r := by
    rcases le_total 0 r with h|h
    · exact ⟨.pos,by rw [Sense.val,one_mul,abs_of_nonneg h]⟩
    · exact ⟨.neg,by rw [Sense.val,neg_one_mul,abs_of_nonpos h,neg_neg]⟩
  rw [← he]
  have hm : |r| ∈ closure (Ioo 0 π) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact ⟨abs_nonneg _,hr⟩
  exact (isClosed_eq (orbit_cont hc hd j s n) (continuous_const (y := 0))).closure_subset
    (closure_mono (fun _ => hs.orbit j s n) hm)

lemma Silent.orbit_any (hs : Silent f) (hc : Continuous f) (hd : ∀ p, (f p).det ≠ 0)
    (j : ℤ) (n : S2) (t : ℝ) :
    echo (f (Yard.time j + t, S3.polar t n)) n.val = 0 := by
  obtain ⟨k,h,-⟩ := existsUnique_sub_zsmul_mem_Ioc
    (show 0 < 2 * π by positivity) t (-π)
  rw [zsmul_eq_mul] at h
  let r := t - k * (2*π)
  have hr : |r| ≤ π := abs_le.mpr ⟨h.1.le,h.2.trans (by rarith)⟩
  have he : Yard.time j + t = Yard.time (j + 2*k) + r := by
    unfold Yard.time r
    push_cast; ring
  have hp : S3.polar t n = S3.polar r n := by
    rw [show t = r + k * (2*π) from (sub_add_cancel ..).symm]
    exact S3.ext_xyz_z (by simp [S3.xyz_polar]) (by simp [S3.z_polar])
  rw [he,hp]
  exact hs.orbit_le hc hd _ n hr

lemma Silent.sheets (hs : Silent f) (hc : Continuous f) (hd : ∀ p, (f p).det ≠ 0) :
    Yard.Sheets f := by
  intro t n q hq
  change echo (f (t,q)) n.val = 0
  rcases hq with rfl|rfl
  · simpa [Yard.time] using hs.orbit_any hc hd 0 n t
  · have hp : S3.polar (t+π) n = -S3.polar t n := by
      apply S3.ext_xyz_z
      · change _ = -S3.xyz _
        simp [S3.xyz_polar]
      · change _ = -S3.z _
        simp [S3.z_polar]
    have h := hs.orbit_any hc hd (-1) n (t+π)
    rwa [hp,show Yard.time (-1)+(t+π)=t by simp [Yard.time]] at h

section

variable [Request] [Design] [Scene]

/-- The null sheets have been aligned. -/
structure Settled (g : Hy Rep) : Prop extends Ready g where
  silent : Ev (Silent (framed g))

namespace Settled

variable {g : Hy Rep} [DoubleTheory] (h : Settled g)
include h

lemma silent_double : Ev (Silent (doubled g)) :=
  (h.silent.and h.opposite).mono fun h => h.1.doubled_full h.2

lemma aligned [Sparse] : Ev (Yard.Aligned g) := by
  filter_upwards [h.silent,h.silent_double,h.nice,h.normal,h.even,h.opposite]
    with i hs hd hn hw he ho
  exact ⟨hn, hw, he.mirror, ho, he.cm,
    hs.sheets hn.smooth_frame.continuous (fun p => det_sliced (hn.sliced_frame p)),
    hd.sheets he.cm.continuous (fun _ => doubled_det_ne (det_sliced (hn.sliced _)))⟩

end Settled

end

/-! ## Projection on the exact sheets

Set the radial conormal defect to zero by rank-one corrections to
the inverse metric in polar coordinates. Correct at each sheet and
extend with the standard row cutoff in *label*. This can be done
simultaneously, even where the sheets meet, since the two tests are
orthogonal in ordinary coordinates here. -/

def label (s : Sense) (p : V 4) := co p - s.val * width p

lemma label_flip (s : Sense) (p : V 4) : label s (flip p) = label s p := by
  simp only [label,co,flip_0,width_flip]

lemma label_row (j : ℤ) (s : Sense) (p : V 4) :
    label s (tick j + p) - Yard.time j = label s p := by
  simp only [label,co,width,sp_row,time_row]
  ring

lemma label_hit (j : ℤ) (s : Sense) (v : V 3) :
    label s (hit j s v) = Yard.time j := by
  rw [label,co,width,sp_hit,hit,time_row,ray,tx_zero,add_sub_cancel_right]

namespace Patch

def issue (g : Rep) (s : Sense) (j : ℤ) (v : V 3) :=
  echo (polar g (hit j s v)) (pulseDir s v)

open Classical in
def amp (g : Rep) (s : Sense) (p : V 4) : ℝ :=
  if sp p = 0 then 0 else schedule (label s p) (fun j => issue g s j (sp p))

def rank (n : V 3) : Mat 4 4 :=
  vecMulVec (test n) (test n)

def touch (g : Rep) (s : Sense) (p : V 4) : Mat 4 4 :=
  (amp g s p / 4) • rank (pulseDir s (sp p))

def fix (g : Rep) (p : V 4) : Mat 4 4 :=
  ((polar g p)⁻¹ - (touch g .pos p + touch g .neg p))⁻¹

def project (g : Rep) : Rep :=
  Coord.pullback PD.symm (fix g)

section

variable {v : V 3} {p : V 4}

lemma rank_test (a : ℝ) (n n' : V 3) :
    bil (a • rank n) (test n') (test n') = a * (1 + n ⬝ᵥ n') ^ 2 := by
  rw [bil,smul_mulVec,rank,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_comm (test n'),test,test,← vecT_eq_tx, ← vecT_eq_tx,dot_vecT,space_vecT,vecT_zero]
  simp [sq]

lemma rank_self (a : ℝ) (n : V 3) (hn : rad n = 1) :
    bil ((a / 4) • rank n) (test n) (test n) = a := by
  rw [rank_test,rad_eq_one.mp hn]
  ring

lemma rank_opposite (a : ℝ) (n : V 3) (hn : rad n = 1) :
    bil (a • rank (-n)) (test n) (test n) = 0 := by
  rw [rank_test,neg_dotProduct,rad_eq_one.mp hn]
  ring

lemma amp_hit (g : Rep) (s : Sense) (j : ℤ) (hv : v ≠ 0) :
    amp g s (hit j s v) = issue g s j v := by
  rw [amp,sp_hit,ite_eq_right hv,label_hit,schedule_inner (j := j) (by norm_num)]

lemma fix_inv (hd : (fix g p).det ≠ 0) :
    (fix g p)⁻¹ = (polar g p)⁻¹ - (touch g .pos p + touch g .neg p) := by
  rw [fix,det_nonsing_inv] at hd
  exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa using hd))

lemma bil_sub (A B : Mat 4 4) (x y : V 4) :
    bil (A-B) x y = bil A x y - bil B x y := by rw [bil,sub_mulVec,dotProduct_sub]; rfl

lemma fix_hit (hv : v ≠ 0) (hd : (fix g (hit j s v)).det ≠ 0) :
    echo (fix g (hit j s v)) (pulseDir s v) = 0 := by
  have e (x : V 4) :
      touch g .pos x + touch g .neg x = touch g s x + touch g (-s) x := by
    cases s
    · rfl
    · exact add_comm _ _
  have he : pulseDir (-s) v = -pulseDir s v := by rw [pulseDir,Sense.val_neg,neg_smul]; rfl
  have hn := pulseDir_rad hv s
  rw [echo,fix_inv hd,e,← sub_sub,bil_sub,bil_sub,touch,touch,amp_hit _ _ _ hv,sp_hit,he,
    rank_opposite _ _ hn,rank_self _ _ hn,sub_zero,issue,echo,sub_self]

lemma chart_cancel (hp : p ∈ PD.source) :
    jacmat PD.symm (PD p) * jacmat PD p = 1 := by
  rw [← jacmat_comp (pdiff_symm _) (pdiff hp), jac_eq (g := id), jacmat_id]
  exact (PD.open_source.eventually_mem hp).mono fun x => PD.left_inv

lemma polar_project (g : Rep) (hp : p ∈ PD.source) : polar (project g) p = fix g p := by
  rw [polar_eq,project,Coord.pullback,DiskChart.pull_pull,chart_cancel hp,
    DiskChart.pull_one,PD.left_inv hp]

lemma silent (hn : Yard.Nice (project g)) : Silent (framed (project g)) := by
  refine silent_polar fun j s v hv hm _ => ?_
  have hp := hit_mem j s hm
  have hd := polar_det hn hp
  rw [polar_project _ hp] at hd ⊢
  exact fix_hit hv hd

lemma undo (g : Rep) (x : V 4) :
    pull (polar g (PD.symm x)) (jacmat PD.symm x) = g x := by
  have d := mul_eq_one_comm.mp (chart_cancel (pdmem x))
  rw [pdr] at d
  rw [polar_eq,pdr,DiskChart.pull_pull,d,DiskChart.pull_one]

/-! ### Modes -/

lemma flip_symm : (-eta 4)ᵀ = -eta 4 := by simp [eta]

lemma flip_flip : (-eta 4) * (-eta 4) = 1 := by
  have h := mul_nonsing_inv ESU.eta (by rw [eta_det]; simp)
  rw [eta_inv] at h
  rwa [neg_mul_neg,time_eta]

lemma pull_flip_inv (A : Mat 4 4) :
    pull A⁻¹ (-eta 4) = (pull A (-eta 4))⁻¹ := by
  simp only [pull,flip_symm,Matrix.mul_inv_rev,inv_eq_left_inv flip_flip,Matrix.mul_assoc]

lemma pull_add (A B F : Mat 4 4) :
    pull (A + B) F = pull A F + pull B F := by simp [pull, mul_add,add_mul]

lemma pull_sub (A B F : Mat 4 4) :
    pull (A - B) F = pull A F - pull B F := by simp [pull, mul_sub,sub_mul]

lemma dirFlip (s : Sense) (v : V 3) :
    (-eta 4) *ᵥ test (pulseDir s v) = test (pulseDir s (-v)) := by
  simp only [flip_mulVec,test,pulseDir,Yard.flip,tx_zero,sp_tx,dir_neg,smul_neg]

lemma issue_flip (h : Parity g) (s : Sense) (j : ℤ) (hv : rad v < π) :
    issue g s j (-v) = issue g s j v := by
  have e : hit j s (-v) = flip (hit j s v) := by
    rw [hit,ray,rad_neg,hit,flip_add,flip_tick,ray,Yard.flip,tx_zero,sp_tx]
  have d : (-eta 4).det ≠ 0 := det_ne_zero_of_left_inverse flip_flip
  rw [issue,e,issue,echo,echo, ← ip_pull _ d, flip_symm,dirFlip,neg_neg,h.polar _ (hit_mem j s hv)]

lemma touch_flip (h : Parity g) (s : Sense) (hp : p ∈ PD.source) :
    pull (touch g s (flip p)) (-eta 4) = touch g s p := by
  have e : amp g s (flip p) = amp g s p := by
    simp only [amp,label_flip,flip_sp,neg_eq_zero,
      issue_flip h s _ (mem_polarToDisk.mp hp)]
  simp only [touch,e,flip_sp]
  rw [pull_scale,rank,pull,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,
    flip_symm,dirFlip,neg_neg]
  rfl

lemma parity (h : Parity g) : Parity (project g) := by
  intro x
  have hp := pdmem x
  refine pull_flip disk_flip_symm (pdiff_symm x) (pdiff_symm _) ?_
  simp only [fix,pull_flip_inv,pull_sub,pull_add,touch_flip h _ hp,h.polar _ hp]

lemma symm (h : ∀ x, (g x).IsSymm) (x : V 4) : (project g x).IsSymm := by
  have ht (s : Sense) (p : V 4) : (touch g s p).IsSymm :=
    IsSymm.smul ((transpose_vecMulVec _ _) : (rank _).IsSymm) _
  exact DiskChart.pull_symm _ _
    (((DiskChart.pull_symm _ _ (h _)).inv.sub ((ht _ _).add (ht _ _))).inv)

/-! ### Local silence

Where the metric is already silent the projection is exact. -/

lemma touch_eq (hi : sp p ≠ 0 → ∀ j, issue g s j (sp p) = 0) :
    touch g s p = 0 := by
  have h : amp g s p = 0 := by
    rw [amp]; split
    · rfl
    · next hp => simp [schedule,hi hp]
  simp [touch,h]

lemma unchanged (hn : Yard.Nice g) (x : V 4)
    (hi : ∀ s, sp (PD.symm x) ≠ 0 → ∀ j, issue g s j (sp (PD.symm x)) = 0) :
    project g x = g x := by
  have d := polar_det hn (pdmem x)
  rw [project,Coord.pullback,fix,touch_eq (hi _),touch_eq (hi _),
    add_zero,sub_zero,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr d),undo]

lemma silent_bg [DoubleTheory] : Silent (framed bg) := by
  rw [framed_bg]
  intro j s y hy _
  rw [tone,empty,echo,bil,test,eta_inv,← time_eta,eta_tx,← vecT_eq_tx,← vecT_eq_tx,
    dot_vecT,vecT_zero,space_vecT,rad_eq_one.mp (pitch_unit s hy)]
  ring

lemma sil_issue {r : ℝ} (hs : Silent (framed g) r)
    (s : Sense) (j : ℤ) (hv : v ≠ 0) (hm : rad v < π) (hr : rad v ≤ r) :
    issue g s j v = 0 := by
  rw [issue,← tone_polar g _ _ hm]
  refine hs _ _ _ ?_ ?_
  · rw [S3.chi_exp hm.le]; exact ⟨rad_pos_iff.mpr hv,hm⟩
  · rwa [S3.chi_exp hm.le]

lemma modes [DoubleTheory] (hn : Yard.Nice g) (h : Modes g) :
    Modes (project g) := by
  refine ⟨symm h.symm, parity h.parity, fun x hx => (unchanged hn x ?_).trans (h.south x hx)⟩
  intro s hv j
  have hm := mem_polarToDisk.mp (pdmem x)
  have hb := sil_issue silent_bg s j hv hm hm.le
  rw [issue,polar_eq,h.south]
  · exact hb
  · rwa [defZ_polarToDisk (hit_mem j s hm),sp_hit,← defZ_polarToDisk (pdmem x),pdr]

lemma radial {a : V 4 → ℝ} {r : ℝ} (hr : r < π)
    (hn : Yard.Nice g) (hs : Silent (framed g) r) (h : Radial g a r) :
    Radial (project g) a r := by
  intro j p hp
  rw [polar_eq,unchanged hn]
  · exact h j p hp
  · rw [PD.left_inv ((disk_tick_mem j _).mpr (mem_polarToDisk.mpr (hp.1.trans_lt hr))),sp_row]
    exact fun s hv i => sil_issue hs s i hv (hp.1.trans_lt hr) hp.1

def CollarOK (g : Rep) : Prop :=
  ∀ j s y, S3.chi y ∈ Icc 1.4 (π/2) → tone (framed g) j s y = 0

lemma high {t : ℝ} (ht : t ≤ 0.12) : 1.4 ≤ Real.arccos t := by
  have hs : 0.12 ≤ Real.sin 0.15 := by
    have h := (abs_le.mp (Real.sin_bound (x := 0.15) (by norm_num))).1
    norm_num at h ⊢
    linarith only [h]
  rw [← Real.cos_pi_div_two_sub] at hs
  have h := Real.arccos_le_arccos (ht.trans hs)
  rw [Real.arccos_cos (by linarith only [Real.pi_gt_three]) (by linarith only [Real.pi_gt_three])] at h
  linarith only [Real.pi_gt_d2, h]

lemma collar (hn : Yard.Nice g) (hs : CollarOK g)
    (x : V 4) (hx : defZ x ∈ Icc 0 0.12) :
    project g x = g x := by
  refine unchanged hn x fun s _ j => ?_
  have hm := mem_polarToDisk.mp (pdmem x)
  rw [issue,← tone_polar g _ _ hm]
  apply hs
  rw [S3.chi_exp hm.le,rad_polarToDisk_symm]
  exact ⟨high hx.2, Real.arccos_le_pi_div_two.mpr hx.1⟩

end

end Patch

lemma tube_jet {g g' : Rep} {x : V 4} (hx : 0 ≤ defZ x)
    (h : ContDiffAt ℝ ∞ g x) (h' : ContDiffAt ℝ ∞ g' x)
    (e : g =ᶠ[𝓝[tube] x] g') (k : ℕ) :
    jnorm k g x = jnorm k g' x := by
  have hx' := tube_iff.mpr hx
  have hk : (k:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [← jnormWithin_eq_jnorm uniqueDiff_tube hx' (h.of_le hk),
    ← jnormWithin_eq_jnorm uniqueDiff_tube hx' (h'.of_le hk)]
  exact jnormWithin_congr e hx'

def Hem (g g' : Rep) : Prop :=
  ∀ x, defZ x ∈ Icc 0 0.12 → g x = g' x

lemma Hem.jet {g' : Rep} (he : Hem g g') (hn : Yard.Nice g) (hn' : Yard.Nice g')
    {x : V 4} (hx : defZ x ∈ Ico 0 0.12) (k : ℕ) :
    jnorm k (g - g') x = 0 := by
  have e : g - g' =ᶠ[𝓝[tube] x] (0 : Rep) := by
    filter_upwards [self_mem_nhdsWithin,
      (z_CD.continuous.continuousWithinAt.eventually (ge_mem_nhds hx.2))] with y hy hy'
    exact sub_eq_zero.mpr (he y ⟨tube_iff.mp hy,hy'⟩)
  exact (tube_jet hx.1 (hn.smooth.sub hn'.smooth).contDiffAt
    contDiffAt_const e k).trans jnorm_zero_fun

lemma Hem.even [DoubleTheory] {g' : Rep} (he : Hem g g')
    (hn : Yard.Nice g) (hn' : Yard.Nice g')
    (h : EvenDisk g') : EvenDisk g := by
  have ho := DoubleTheory.of_flat (hn.halfDisk.sub h.toHalfDisk)
    (fun _ hx => he.jet hn hn' (by rw [hx]; norm_num) 2)
  simpa only [sub_add_cancel] using ho.add h

lemma det_polar_bg [DoubleTheory] {p : V 4} (hp : p ∈ PD.source) : (polar bg p).det ≠ 0 := by
  rw [polar_frame _ hp,framed_bg,pull,det_mul,det_mul,det_transpose,empty,eta_det]
  exact mul_ne_zero (mul_ne_zero (exp_det hp) (by simp)) (exp_det hp)

lemma det_bg [DoubleTheory] (x : V 4) : (bg x).det ≠ 0 := by
  have h := det_polar_bg (pdmem x)
  rw [polar_eq,pull,det_mul,det_mul,pdr] at h
  intro hd
  simp [hd] at h

/-! ### Reading the projection -/

lemma label_cd {p : V 4} (hp : sp p ≠ 0) (s : Sense) :
    ContDiffAt ℝ ∞ (label s) p :=
  co_cd.contDiffAt.sub (contDiffAt_const.mul ((contDiffAt_rad hp).comp p contDiff_sp.contDiffAt))

lemma test_cd : ContDiff ℝ ∞ test := contDiff_const.tx contDiff_id

lemma pulse_cd {v : V 3} (hv : v ≠ 0) (s : Sense) :
    ContDiffAt ℝ ∞ (pulseDir s) v :=
  (contDiffAt_const (c := s.val)).smul (contDiffAt_dir hv)

lemma ray_cd {v : V 3} (hv : v ≠ 0) (s : Sense) :
    ContDiffAt ℝ ∞ (ray s) v :=
  (contDiffAt_const.mul (contDiffAt_rad hv)).tx contDiffAt_id

lemma rank_cd : ContDiff ℝ ∞ Patch.rank :=
  contDiff_matrix.mpr fun i j =>
    ((contDiff_apply ℝ ℝ i).comp test_cd).mul ((contDiff_apply ℝ ℝ j).comp test_cd)

lemma echo_cdh {A : Mat 4 4} {n : V 3} (h : A.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => echo u.1 u.2) (A,n) := by
  have ht : ContDiff ℝ ∞ (fun p : Mat 4 4 × V 3 => test p.2) := test_cd.comp contDiff_snd
  exact ht.contDiffAt.dotProduct
    ((contDiffAt_fst.matrix_inv h).matrix_mulVec ht.contDiffAt)

lemma det_inv {A : Mat 4 4} (h : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  simpa [det_nonsing_inv]

lemma det_event {A : Mat 4 4} (h : A.det ≠ 0) : ∀ᶠ B in 𝓝 A, B.det ≠ 0 :=
  continuous_id.matrix_det.continuousAt.eventually_ne h

variable [Request] [Design] [Scene]

section

variable [Sparse]

lemma Says.matInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {f₀ : E → Mat 4 4} {f : Hy (ℤ → E → Mat 4 4)}
    (h : Says x₀ f₀ f) (hd : (f₀ x₀).det ≠ 0) :
    Says x₀ (fun p => (f₀ p)⁻¹) (fun j p => (f j p)⁻¹) :=
  h.post (·⁻¹) ((det_event hd).mono fun _ => contDiffAt_matrix_inv)

lemma Calm.read_polar {g : Hy Rep} (h : Calm g) {p : V 4} (hp : p ∈ PD.source) :
    Says p (polar bg) (row (polar g)) :=
  (h.polar_read hp).change ((PD.open_source.eventually_mem hp).mono fun _ => polar_bg)

namespace Patch

variable [DoubleTheory] {g : Hy Rep} (h : Calm g)
include h

omit [Request] [Design] [Scene] [Sparse] [DoubleTheory] h in
lemma echo_event {A : Mat 4 4} {n : V 3} (hd : A.det ≠ 0) :
    ∀ᶠ y in 𝓝 (A,n), ContDiffAt ℝ ∞ (fun u => echo u.1 u.2) y :=
  ((continuous_fst.continuousAt (x := (A,n))).eventually (det_event hd)).mono fun _ => echo_cdh

lemma issue_read {v : V 3} (hv : v ≠ 0) (hm : rad v < π) (s : Sense) :
    Says v (fun _ => 0) (issue g s) := by
  have hp := mem_polarToDisk.mpr (show rad (sp (ray s v)) < π by rwa [ray,sp_tx])
  have he := eventually_ne_nhds hv
  have h₁ := (h.read_polar hp).comp (.fixed (he.mono fun _ h => ray_cd h s))
  have h₂ := (h₁.prodMk (.fixed (he.mono fun _ h => pulse_cd h s)))
  refine (h₂.post (fun u => echo u.1 u.2) ?_).change ?_
  · exact echo_event (det_polar_bg hp)
  · have hz : tick 0 = 0 := by simp [tick,Yard.time]
    filter_upwards [he,continuous_rad.continuousAt.eventually (gt_mem_nhds hm)] with w hw hr
    simpa only [issue,hit,hz,zero_add] using (sil_issue silent_bg s 0 hw hr hr.le).symm

lemma amp_read {p : V 4} (hp : p ∈ PD.source) (hv : sp p ≠ 0) (s : Sense) :
    Says p (fun _ => 0) (row (amp g s)) := by
  have he := (contDiff_sp (m := ∞)).continuous.continuousAt.eventually_ne hv
  refine (scheduled (a := fun _ x j => issue g s j (sp x))
    (t := row (label s)) (t₀ := label s) ?_ ?_).as ?_
  · exact (Says.fixed (he.mono fun _ h => label_cd h s)).as
      fun _ _ _ => .of_forall (label_row ..)
  · exact fun l _ => ((issue_read h hv (mem_polarToDisk.mp hp) s).offset l).comp
      (.standard contDiff_sp)
  · intro j x hx
    filter_upwards [hx.tendsto.eventually he] with i hi
    simp only [row,amp,sp_row,ite_eq_right hi]

variable (hs : Ev (Silent (framed g) 0.24))
include hs

lemma touch_read {p : V 4} (hp : p ∈ PD.source) (s : Sense) :
    Says p (fun _ => 0) (row (touch g s)) := by
  by_cases hv : sp p = 0
  · refine (Says.const _).as fun _ _ hx => ?_
    have hw : width p < 0.24 := by rw [width,hv]; norm_num
    filter_upwards [hs,hx.mem (width_cont.continuousAt.eventually (ge_mem_nhds hw))] with i hs hr
    apply touch_eq
    rw [sp_row]
    exact fun hv _ => sil_issue hs _ _ hv
      (hr.trans_lt (lt_trans (by norm_num) Real.pi_gt_three)) hr
  · have ha := (amp_read h hp hv s).map (· / 4) (contDiff_id.div_const _)
    refine (ha.smul ((Says.fixed ((eventually_ne_nhds hv).mono fun _ h => pulse_cd h s)).map
      rank rank_cd |>.comp (.standard contDiff_sp))).via (by simp) ?_
    exact fun _ _ _ => .of_forall (by intro; simp only [row,touch,sp_row])

lemma before_read {p : V 4} (hp : p ∈ PD.source) :
    Says p (fun x => (polar bg x)⁻¹)
      (row (fun x => (polar g x)⁻¹ - (touch g .pos x + touch g .neg x))) :=
  (((h.read_polar hp).matInv (det_polar_bg hp)).sub
    ((touch_read h hs hp .pos).add (touch_read h hs hp .neg))).change (by simp)

lemma fix_read {p : V 4} (hp : p ∈ PD.source) :
    Says p (polar bg) (row (fix g)) :=
  ((before_read h hs hp).matInv (det_inv (det_polar_bg hp))).change
    ((PD.open_source.eventually_mem hp).mono fun _ h =>
      (nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_polar_bg h))).symm)

lemma calm : Calm (project g) := by
  refine Calm.make ((h.nice.and h.modes).mono fun h => modes h.1 h.2) fun p =>
    ((fix_read h hs (pdmem p)).back (.of_forall fun _ =>
      contDiff_polarToDisk_symm.contDiffAt) disk_tick_symm).change
        (.of_forall fun _ => (undo ..).symm)

end Patch
end

/-! ### Negligible errors -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Dust (x : Hy E) : Prop := ∀ k : ℕ, ‖x‖ ≲[coin] m ^ k

lemma tinyBound {x : Hy ℝ} {k : ℕ} [Sparse] (h : x ≲[coin] m ^ (k+1)) :
    Ev (x ≤ m ^ k) := by price [h]

lemma near_bound {x : Hy E} {x₀ : E} (hx : Near (𝓝 x₀) x) : ‖x‖ ≲[coin] 1 := by
  obtain ⟨_, -, hb⟩ := hx.bounded
  aprice [hb]

namespace Dust

variable {x y : Hy E}

lemma congr (hx : Dust x) (e : Ev (y = x)) : Dust y :=
  fun k => .trans (.of_ev_eq (e.mono fun e => congrArg _ e)) (hx k)

lemma eq (e : Ev (x = 0)) : Dust x :=
  congr (fun _ => by simp only [norm_zero]; exact .zero) e

lemma add (hx : Dust x) (hy : Dust y) : Dust (x+y) :=
  fun k => (hx k).norm_add (hy k)

lemma sub (hx : Dust x) (hy : Dust y) : Dust (x-y) :=
  fun k => (hx k).norm_sub (hy k)

lemma smul [NormedSpace ℝ E] {a : Hy ℝ} (hx : Dust x) (ha : a ≲[coin] 1) :
    Dust (a • x) := by
  intro k
  simp only [norm_smul,Real.norm_eq_abs]
  aprice [ha,hx k]

lemma mulSpace [NormedSpace ℝ E] {a : Hy ℝ} (ha : Dust a) (hx : ‖x‖ ≲[coin] 1) :
    Dust (a • x) := by
  intro k
  simp only [norm_smul]
  aprice [hx,ha k]

lemma prodMk {x' y' : Hy F} (hx : Dust (x-y)) (hy : Dust (x'-y')) :
    Dust ((x,x') - (y,y')) := by
  intro k
  change max ‖x-y‖ ‖x'-y'‖ ≲[coin] m ^ k
  aprice [hx k,hy k]

variable [Sparse]

lemma ev (hx : Dust x) (k : ℕ) : Ev (‖x‖ ≤ m ^ k) :=
  tinyBound (hx _)

lemma map [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : Dust (x-y)) {p : E} (hy : Near (𝓝 p) y)
    (f : E → F) (hf : ContDiffAt ℝ 1 f p) : Dust (f x - f y) := by
  have hx : Near (𝓝 p) x := CutProof.near_of_tiny (b := coin) hy (by price [h 1])
  exact fun k => (PairAt.of_near (k := 0) (by simpa using hf) hx hy (h k)).val

end Dust
end

/-- Interior times, with several choices of margin. -/
def Room (r : ℝ) (t : Hy ℝ) : Prop :=
  Ev (|t| ≤ r / m)

lemma Room.more {r R : ℝ} {s t : Hy ℝ} (hs : Room r s) (hr : r < R)
    (h : t - s ≲[coin] 1) [Sparse] : Room R t := by
  have hb : Ev (|t-s| ≤ (R-r) / m) := by price [h,hr]
  filter_upwards [hs,hb] with i hs hb
  rw [sub_div,le_sub_iff_add_le] at hb
  calc
    |t| = |(t-s)+s| := by rw [sub_add_cancel]
    _ ≤ |t-s| + |s| := abs_add_le ..
    _ ≤ _ := (by gcongr : |t-s| + |s| ≤ |t-s| + r / m).trans hb

open Patch

structure Tender (g : Hy Rep) (a : Hy (V 4 → ℝ)) : Prop extends Ready g where
  pos : Ev (∀ x, 0 < a x)
  radial : Ev (Radial g a 0.24)
  collar : Ev (CollarOK g)
  pitch (j : Hy ℤ) (s : Sense) (y : Hy S3) (ht : Room 5.4 (Yard.time j))
    (hy : Ev (S3.chi y ∈ Ioc 0 (π/2))) :
    Dust (tone (framed g) j s y)

variable [Sparse] [DoubleTheory]

namespace Tender

variable {g : Hy Rep} {a : Hy (V 4 → ℝ)} (h : Tender g a)
include h

lemma silent : Ev (Silent (framed g) 0.24) := by
  filter_upwards [h.pos,h.radial,h.nice] with i hp hr hn using hr.silent hn hp

lemma hem : Ev (Hem (project g) g) :=
  (h.nice.and h.collar).mono fun h => Patch.collar h.1 h.2

lemma radial_project : Ev (Radial (project g) a 0.24) := by
  filter_upwards [h.nice,h.silent,h.radial] with i hn hs hr
  exact Patch.radial (lt_trans (by norm_num) Real.pi_gt_three) hn hs hr

lemma settle : Settled (project g) := by
  have hc := Patch.calm h.toCalm h.silent
  refine ⟨⟨hc,?_,?_⟩,hc.nice.mono fun hn => Patch.silent hn⟩
  · filter_upwards [h.hem,h.normal] with i he hn x hx
    rw [he x (by rw [hx]; norm_num)]
    exact hn x hx
  · filter_upwards [h.hem,hc.nice,h.nice,h.even] with i he hn hn' using he.even hn hn'

omit [DoubleTheory] in
lemma touch_dust (p : Hy (V 4)) (ht : Room 5.3 (co p))
    (hw : Ev (width p ≤ π/2)) (s : Sense) : Dust (touch g s p) := by
  by_cases hz : Ev (sp p = 0)
  · exact .eq (hz.mono fun e => touch_eq fun h => (h e).elim)
  have hv := ev_not.mpr hz
  let j : Hy ℤ := key (label s p)
  have hk : Ev (|label s p - Yard.time j| < 2) := .of_forall (key_lt _)
  have hj : Room 5.4 (Yard.time j) := by
    have hn : Ev (0 ≤ width p) := .of_forall (rad_nonneg _)
    refine ht.more (by norm_num) ?_
    unfold label at hk
    aprice [hk,hw,hn]
  have hm : Ev (rad (sp p) < π) := hw.mono fun hr => hr.trans_lt (half_lt_self Real.pi_pos)
  have hy : Ev (S3.chi (S3.exp (sp p)) ∈ Ioc 0 (π/2)) := by
    filter_upwards [hv,hw,hm] with i hv hw hm
    rw [S3.chi_exp hm.le]
    exact ⟨rad_pos_iff.mpr hv,hw⟩
  have hd : Dust (issue g s j (sp p)) :=
    (h.pitch j s _ hj hy).congr (hm.mono fun hm => (tone_polar g j s hm).symm)
  obtain ⟨_,hk'⟩ := exists_near_of_norm_le (show Ev (‖label s p - Yard.time j‖ ≤ 2) from
    hk.mono fun h => h.le)
  have hb := near_bound (hk'.map_nhds hood_CD.continuous.continuousAt)
  have hd' : Dust (amp g s p / 4) := by
    refine (hd.smul (a := hood (label s p - Yard.time j) / 4) (by aprice [hb])).congr ?_
    filter_upwards [hv] with i hv
    rw [amp,ite_eq_right hv,schedule,smul_eq_mul,smul_eq_mul]
    unfold j; ring
  have hn : Ev (‖pulseDir s (sp p)‖ ≤ 1) :=
    hv.mono fun hv => (norm_le_rad _).trans_eq (pulseDir_rad hv s)
  obtain ⟨_,hn'⟩ := exists_near_of_norm_le hn
  exact hd'.mulSpace (near_bound (hn'.map_nhds rank_cd.continuous.continuousAt))

lemma dust (x : Hy (V 4)) (ht : Room 5.3 (co x)) (hz : Ev (0 ≤ defZ x)) :
    Dust (project g x - g x) := by
  rcases rows @x with hx|⟨j,q,y,hy,e⟩
  · obtain ⟨i,hi,hj⟩ := (hx.and hz).exists
    exact False.elim ((hj.trans_lt hi).not_ge (by norm_num))
  let p : Hy (V 4) := PD.symm x
  have ht' : Room 5.3 (co p) := by
    have hc (z : V 4) : co (PD.symm z) = co z := by
      calc
        _ = co (PD (PD.symm z)) := by rw [polarToDisk_formula,co,co,tx_zero]
        _ = _ := by rw [pdr]
    simpa only [p,hc] using ht
  have hw : Ev (width p ≤ π/2) := by
    simp only [width,p,rad_polarToDisk_symm,Real.arccos_le_pi_div_two]
    exact hz
  let A : Hy (Mat 4 4) := (polar g p)⁻¹
  let T : Hy (Mat 4 4) := touch g .pos p + touch g .neg p
  have hd : Dust ((A - T) - A) :=
    ((Dust.eq (x := 0) (.of_forall rfl)).sub
      ((h.touch_dust p ht' hw .pos).add (h.touch_dust p ht' hw .neg))).congr
        (.of_forall (by intro; rw [sub_right_comm,sub_self]))
  have dq := det_polar_bg (pdmem q)
  have ha : Near (𝓝 (polar bg (PD.symm q))⁻¹) A := by
    simp only [A,p,e,disk_tick_symm]
    exact (((h.read_polar (pdmem q)).matInv dq).comp
      (.standard contDiff_polarToDisk_symm)).near j hy
  let J : Hy (Mat 4 4) := jacmat PD.symm x
  have hj : Near (𝓝 (jacmat PD.symm q)) J := by
    have hs : Says q PD.symm (lane PD.symm) :=
      (Says.standard contDiff_polarToDisk_symm).as fun _ _ _ => .of_forall (by
        intro; rw [lane,disk_tick_symm,add_sub_cancel_left])
    simpa only [J,e,jac_lane] using hs.jac.near j hy
  refine ((hd.prodMk (show Dust (J-J) from .eq (.of_forall (sub_self _)))).map (ha.prodMk hj)
    (fun u => pull u.1⁻¹ u.2) ?_).congr ?_
  · exact (contDiffAt_snd.matrix_transpose.matrix_mul
      (contDiffAt_fst.matrix_inv (det_inv dq))).matrix_mul contDiffAt_snd
  · filter_upwards [h.nice] with i hn
    have dp := polar_det hn (pdmem x)
    change _ = project g x - pull (polar g (PD.symm x))⁻¹⁻¹ (jacmat PD.symm x)
    rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr dp),undo]

end Tender

/-- Settle a metric with only negligible changes in the active north,
and no changes in the wall collar. -/
structure Link (g g' : Hy Rep) : Prop extends Settled g where
  other : Ready g'
  hem : Ev (Hem g g')
  dust (x : Hy (V 4)) (ht : Room 5.3 (co x)) (hz : Ev (0 ≤ defZ x)) :
    Dust (g x - g' x)

lemma Tender.link {g : Hy Rep} {a : Hy (V 4 → ℝ)} (h : Tender g a) :
    Link (project g) g :=
  ⟨h.settle,h.toReady,h.hem,h.dust⟩

omit [Request] [Design] [Scene] [Sparse] [DoubleTheory] in
lemma north_row {x : Hy (V 4)} (hz : Ev (0 ≤ defZ x)) :
    ∃ (j : Hy ℤ) (p : V 4) (y : Hy (V 4)), 0 ≤ defZ p ∧
      Near (𝓝 p) y ∧ @x = fun [UIdx] => tick j + y := by
  rcases rows @x with hx|⟨j,p,y,hy,e⟩
  · obtain ⟨i,hi,hj⟩ := (hx.and hz).exists
    exact False.elim ((hj.trans_lt hi).not_ge (by norm_num))
  · refine ⟨j,p,y,?_,hy,e⟩
    simp only [e,z_row] at hz
    exact ge_of_tendsto (hy.map_nhds z_CD.continuous.continuousAt).tendsto hz

omit [DoubleTheory] in
lemma Room.read {r R : ℝ} (hr : r < R) {p : V 4} {x y : Hy (V 4)} {j : Hy ℤ}
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) (ht : Room r (co (tick j + x))) :
    Room R (co (tick j + y)) := by
  refine ht.more hr ?_
  have hb := near_bound ((hy.map_nhds co_cd.continuous.continuousAt).sub
    (hx.map_nhds co_cd.continuous.continuousAt))
  simp only [co,time_row,add_sub_add_left_eq_sub]
  unfold co at hb
  simp only [Real.norm_eq_abs] at hb
  aprice [hb]

lemma Link.jet {g g' : Hy Rep} (h : Link g g') (k : ℕ) (x : Hy (V 4))
    (ht : Room 5.2 (co x)) (hz : Ev (0 ≤ defZ x)) :
    AllJetAt coin (m ^ k) (g - g') x := by
  obtain ⟨j,p,y,hp,hy,e⟩ := north_row hz
  subst x
  rcases hp.eq_or_lt with hp|hp
  · intro n
    have hw := hy.mem (z_CD.continuous.continuousAt.eventually
      (gt_mem_nhds (show defZ p < 0.12 by rw [← hp]; norm_num)))
    refine ⟨(h.nice.and h.other.nice).mono (fun t =>
      (t.1.smooth.sub t.2.smooth).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      .trans (.of_ev_eq ?_) .zero⟩
    filter_upwards [h.hem,h.nice,h.other.nice,hz,hw] with i he hn hn' hz hw
    exact he.jet hn hn' ⟨hz, by rwa [z_row]⟩ n
  · refine jet_row.mp ?_
    refine (AllJetAt.interp (θ := 1/2) (A := m ^ (2*k)) (B := 1)
      ?_ ?_ (by norm_num) (by norm_num)).mono ?_
    · intro z hz'
      have hn := CutProof.near_of_tiny hy hz'
      refine h.dust _ (Room.read (by norm_num : (5.2:ℝ)<5.3) hy hn ht) ?_ _
      simp only [z_row]
      exact hn.mem (z_CD.continuous.continuousAt.eventually (le_mem_nhds hp))
    · intro z hz' n
      have hn := CutProof.near_of_tiny hy hz'
      exact (((h.read p).sub (h.other.read p)).pair j hn n).left
    · price []

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam

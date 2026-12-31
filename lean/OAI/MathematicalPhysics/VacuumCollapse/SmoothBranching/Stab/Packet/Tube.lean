module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.GeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI

/-!
# A model position flow near the horizon

Use the radius gap multiplied by the radial conormal component as
the transverse coordinate. The model flow on this radial bundle
is linear in the fibers, with multiplier the inverse frequency gain.
This ensures agreement of Hamiltonians through first order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Geometry Micro Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Postcomposition of smooth germs (point given by inner function). -/
lemma thenCd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x} {k} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g (f x)) : ContDiffAt ℝ k (fun x => g (f x)) x :=
  hg.comp _ hf

namespace Collar
open SmoothBranching.Extensions

private lemma unit {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

abbrev W : ℕ∞ω := 120000

variable {a : Axis}

lemma gap (a : Axis) (t y) :
    a.gap t y = a.h.facing t (angle y) * (rad y - a.h.r t (angle y)) := by
  simp only [Axis.gap, Sheet.gap, RadGraph.gap, RadGraph.base, tx_zero, sp_tx]
  rfl

lemma loc0 (a : Axis) (t x) : a.loc t x 0 = (a.h.phase t x).1 := by
  rw [Axis.loc, zero_div, add_zero]
  rfl

section
variable (ha : a.Good)
include ha

lemma face (t) {x} (hx : rad x = 1) :
    ContDiffAt ℝ W (uncurry a.h.facing) (t,x) :=
  (ha.reg t hx).snd.dotProduct (thenCd contDiffAt_snd (contDiffAt_angle (unit hx)))

lemma cd_gap (t) {x} (hx : x ≠ 0) :
    ContDiffAt ℝ W (uncurry a.gap) (t,x) := by
  have θ := contDiffAt_fst.prodMk
    (thenCd (k := W) (x := (t,x)) contDiffAt_snd (contDiffAt_angle hx))
  change ContDiffAt ℝ _ (fun z : ℝ × V 3 => a.gap z.1 z.2) _
  simp only [gap]
  exact (thenCd θ (face ha t (rad_angle x))).mul
    ((thenCd contDiffAt_snd (contDiffAt_rad hx)).sub
      (thenCd θ (ha.reg t (rad_angle x))).fst)

lemma cd_loc (t) {x} (hx : rad x = 1) (b) :
    ContDiffAt ℝ W (fun z : (ℝ × V 3) × ℝ => a.loc z.1.1 z.1.2 z.2) ((t,x),b) := by
  have hp : ContDiffAt ℝ W Prod.fst ((t,x),b) := contDiffAt_fst
  exact ((thenCd hp (ha.reg t hx)).fst.add
    (contDiffAt_snd.div (thenCd hp (face ha t hx)) (ha.facing t x hx).ne')).smul
    (thenCd hp.snd (contDiffAt_angle (unit hx)))

lemma dgap (t) {x} (hx : rad x = 1) (v) :
    fderiv ℝ (a.gap t) (a.h.phase t x).1 v = a.h.p t x ⬝ᵥ v := by
  have hv := ha.pole.valid
  let y := (a.h.phase t x).1
  have hn : y ≠ 0 := hv.phase_ne t x
  have hx' : angle y = x := (hv.angle_phase ..).trans (angle_eq hx)
  let f z := a.h.facing t (angle z)
  have cf : ContDiffAt ℝ W f y := thenCd (g := uncurry a.h.facing)
    (f := fun x => (t,angle x))
    (contDiffAt_const.prodMk (contDiffAt_angle hn)) (face ha t (rad_angle y))
  have cg : ContDiffAt ℝ W (a.gap t) y :=
    thenCd (g := uncurry a.gap) (contDiffAt_const.prodMk contDiffAt_id) (cd_gap ha t hn)
  have h : ContDiffAt ℝ 2 a.h.gap (a.h.pt t x) := hv.radGraph_reg.cd_gap (mem_univ _) (by rw [Sheet.sp_pt]; exact hn)
    (p := a.h.pt t x)
  let l (s : ℝ) := y + s • v
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have hd := (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _
    ((hasDerivAt_const _ t).tx hl) (by simp [l]; rfl)
  have hd₂ := ((cf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    _ hl (by simp [l])).mul hd
  simp only [comp_apply] at hd₂
  rw [show l 0 = y by simp [l], show tx t y = a.h.pt t x from rfl,
    hv.gap_pt, mul_zero, zero_add, show f y = a.h.facing t x by simp [f,hx'],
    ← hv.conormal, Bichar.dot_tx_zero] at hd₂
  exact ((cg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    _ hl (by simp [l])).unique hd₂

lemma loc_gap (t x) : a.loc t (angle x) (a.gap t x) = x := by
  rw [gap, Axis.loc, mul_div_cancel_left₀ _ (ha.facing t _ (rad_angle x)).ne',
    add_sub_cancel, angle_eq (rad_angle x), rad_smul_angle]

lemma state (t x) :
    a.h.r (t+a.P) x = a.h.r t x ∧ a.h.p (t+a.P) x = a.h.p t x ∧
      a.h.facing (t+a.P) x = a.h.facing t x := by
  unfold Sheet.r Sheet.facing Sheet.p
  rw [ha.pole.periodic.state_period]
  exact ⟨rfl,rfl,rfl⟩

lemma gap_period : Periodic a.gap a.P := fun t => funext fun x => by
  rw [gap, gap, (state ha _ _).2.2, (state ha _ _).1]

lemma loc_period : Periodic a.loc a.P := fun t => funext fun x => funext fun r => by
  rw [Axis.loc, Axis.loc, (state ha _ _).2.2, (state ha _ _).1]

end

/-- Minorant and collateral geometry. -/
structure Width (a : Axis) (d : ℝ) extends Axis.Good a where
  pos : 0 < d
  small_d : d ≤ 1 / 100
  lower (t) {x} : rad x = 1 → d ≤ a.h.facing t x ∧ 2*d ≤ a.h.r t x

lemma width (ha : a.Good) : ∃ d, Width a d := by
  let f (z : ℝ × V 3) := min (1 / 100) (min (a.h.facing z.1 z.2) (a.h.r z.1 z.2 / 2))
  have hp (x) : Periodic (fun t => f (t,x)) a.P := by
    intro t; unfold f; simp only [(state ha t x).2.2, (state ha t x).1]
  let K := Icc 0 (0+a.P) ×ˢ {x : V 3 | rad x = 1}
  have hP := ha.pole.periodic.pos
  have hc : ContinuousOn f K := fun ⟨t,x⟩ hz =>
    ContinuousAt.continuousWithinAt (continuousAt_const.min ((face ha t hz.2).continuousAt.min
      ((ha.reg t hz.2).fst.continuousAt.div_const 2)))
  obtain ⟨⟨s,y⟩,hy,hm⟩ := (isCompact_Icc.prod (isCompact_rad_eq _)).exists_isMinOn
    ⟨(0, angle 0), left_mem_Icc.mpr (by linarith), rad_angle _⟩ hc
  refine ⟨f (s,y), ha, lt_min (by norm_num) (lt_min (ha.facing s y hy.2)
    (half_pos (ha.pole.valid.pos ..))), min_le_left .., ?_⟩
  intro t x hx
  have hh := (hp x).image_Icc hP 0
  obtain ⟨u,hu,he⟩ := hh.ge (show f (t,x) ∈ range _ from ⟨t,rfl⟩)
  have h := (hm (show (u,x) ∈ K from ⟨hu,hx⟩)).trans he.le
  obtain ⟨_,h₁,h₂⟩ := (le_min_iff.trans (and_congr_right' le_min_iff)).mp h
  exact ⟨h₁, by linarith only [h₂]⟩

def cut (d b : ℝ) := Real.smoothTransition ((b-d)/d)

def cap (d b : ℝ) := b + cut d b * (2*d-b) - cut d (-b) * (2*d+b)
def band (d b : ℝ) := (1-cut d b)*(1-cut d (-b))

section
variable {d : ℝ} {k : ℕ∞}

lemma cd_cut : ContDiff ℝ k (cut d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma cd_cap : ContDiff ℝ k (cap d) :=
  ((contDiff_id.add (cd_cut.mul (contDiff_const.sub contDiff_id))).sub
    ((cd_cut.comp contDiff_id.neg).mul (contDiff_const.add contDiff_id)))

lemma cd_band : ContDiff ℝ k (band d) :=
  (contDiff_const.sub cd_cut).mul (contDiff_const.sub (cd_cut.comp contDiff_id.neg))

variable (hd : 0 < d) {b : ℝ}
include hd

lemma cut_lo (hb : b ≤ d) : cut d b = 0 :=
  Real.smoothTransition.zero_iff_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hd.le)

lemma cut_hi (hb : 2*d ≤ b) : cut d b = 1 :=
  Real.smoothTransition.eq_one_iff_one_le.mpr ((le_div_iff₀ hd).mpr (by linarith))

lemma band_on (hb : |b| ≤ d) : band d b = 1 := by
  rw [band, cut_lo hd (le_of_abs_le hb), cut_lo hd ((neg_le_abs _).trans hb)]
  ring

lemma band_off (hb : 2*d ≤ |b|) : band d b = 0 := by
  rw [band]
  rcases le_max_iff.mp hb with h | h <;> rw [cut_hi hd h] <;> simp

lemma cap_on (hb : |b| ≤ d) : cap d b = b := by
  rw [cap, cut_lo hd (le_of_abs_le hb), cut_lo hd ((neg_le_abs _).trans hb)]
  ring

lemma cap_hi (hb : 2*d ≤ b) : cap d b = 2*d := by
  rw [cap, cut_hi hd hb, cut_lo hd (by linarith)]
  ring

omit hd in
lemma cap_neg (b : ℝ) : cap d (-b) = -cap d b := by
  rw [cap, cap, neg_neg]; ring

lemma of_cap (hb : |cap d b| ≤ d) : |b| ≤ d := by
  have h (b) (he : d < b) : d < cap d b := by
    rcases le_total (2*d) b with h | h
    · rw [cap_hi hd h]; linarith
    rw [cap, cut_lo hd (show -b ≤ d by linarith), zero_mul, sub_zero]
    exact he.trans_le (le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.mpr h)))
  exact max_le (le_of_not_gt (fun he => (h b he).not_ge (le_of_abs_le hb)))
    (le_of_not_gt (fun he => (h (-b) he).not_ge (by rw [cap_neg]; exact (neg_le_abs _).trans hb)))

end

def mid (d : ℝ) := d^2 / 2

def b (a : Axis) (d t : ℝ) (x : V 3) := cap (mid d) (a.gap t (PDE.reduce x))

def θ (x : V 3) := angle (PDE.reduce x)
lemma unitθ (x) : rad (θ x) = 1 := rad_angle _

lemma perθ : TPer θ :=
  fun x k => congrArg angle (PDE.reduce_add_latt x k)
lemma per_b (a : Axis) (d t) : TPer (b a d t) :=
  fun x k => congrArg (cap (mid d) ∘ a.gap t) (PDE.reduce_add_latt x k)

namespace Width
variable {d : ℝ} (h : Width a d)
open PDE (reduce)
include h

lemma mp : 0 < mid d := half_pos (pow_pos h.pos _)

lemma low {x} (hx : rad (reduce x) ≤ d) (t) : b a d t x = -(2*mid d) := by
  rw [b, ← neg_eq_iff_eq_neg, ← cap_neg]
  apply cap_hi h.mp
  obtain ⟨h₁,h₂⟩ := h.lower t (rad_angle (reduce x))
  rw [gap, ← mul_neg, mid, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sq]
  exact mul_le_mul h₁ (by linarith) h.pos.le (h.pos.le.trans h₁)

lemma hi {x} (hx : 1/4 ≤ ‖reduce x‖) (t) : b a d t x = 2*mid d := by
  apply cap_hi h.mp
  have hr := hx.trans (norm_le_rad _)
  have hl := h.inside t _ (rad_angle (reduce x))
  have h₁ := (h.lower t (rad_angle (reduce x))).1
  rw [gap, mid, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sq]
  exact mul_le_mul h₁ (by linarith [h.small_d]) h.pos.le (h.pos.le.trans h₁)

omit h in
private lemma cd_reduce {x} (hx : ‖reduce x‖ < 1/2) : ContDiffAt ℝ W reduce x := by
  obtain ⟨n,e⟩ := PDE.exists_reduce x
  rw [e] at hx
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (PDE.reduce_eventuallyEq hx)

lemma smooth : ContDiff ℝ W (uncurry (b a d)) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  rintro ⟨t,x⟩
  by_cases hx : ‖reduce x‖ < 1/2
  · have cr := (cd_reduce hx).comp (t,x) contDiffAt_snd
    by_cases hz : reduce x = 0
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((((continuous_rad.continuousAt).tendsto.comp cr.continuousAt.tendsto).eventually
          (ge_mem_nhds (show rad (reduce x) < d by simpa [hz] using h.pos))).mono
          (fun y hy => h.low hy _))
    · have cg := (cd_gap h.toGood t hz).comp (t,x) (contDiffAt_fst.prodMk cr)
      exact (cd_cap (d := mid d) (k := 120000)).comp_contDiffAt _ cg
  · have hx' : 1/4 < ‖reduce x‖ := by linarith
    exact contDiffAt_const.congr_of_eventuallyEq
      ((((PDE.continuous_norm_reduce.comp continuous_snd).tendsto (t,x)).eventually
        (le_mem_nhds hx')).mono (fun y hy => h.hi hy _))

lemma taper {t x} (hb : |b a d t x| ≤ mid d) :
    reduce x ≠ 0 ∧ ‖reduce x‖ < 1/4 ∧ b a d t x = a.gap t (reduce x) := by
  have he := abs_le.mp hb
  refine ⟨fun e => ?_, lt_of_not_ge fun e => ?_, cap_on h.mp (of_cap h.mp hb)⟩
  · rw [h.low (by simpa [e] using h.pos.le)] at he
    linarith [h.mp]
  · rw [h.hi e] at he
    linarith [h.mp]

lemma center {t x} (hx : ‖x‖ ≤ 1/2) (hb : |b a d t x| ≤ mid d) :
    b a d t x = a.gap t x := by
  have e : EqOn (fun y => ‖reduce y‖) (fun y => ‖y‖)
      (Metric.ball 0 (1/2)) := fun y hy =>
    congrArg _ (PDE.reduce_eq (by simpa using hy))
  have he : ‖reduce x‖ = ‖x‖ :=
    e.closure PDE.continuous_norm_reduce continuous_norm
      (by rw [closure_ball _ (by norm_num)]; simpa using hx)
  obtain ⟨_,hi,hh⟩ := h.taper hb
  rw [hh,PDE.reduce_eq (by linarith)]

lemma nearCd {t x} (hb : |b a d t x| ≤ mid d) :
    ContDiffAt ℝ W reduce x ∧ ContDiffAt ℝ W θ x := by
  obtain ⟨hne,hi,_⟩ := h.taper hb
  have cr := cd_reduce (lt_trans hi (by norm_num))
  exact ⟨cr, (contDiffAt_angle hne).comp x cr⟩

lemma near_loc (t) {x r} (hx : rad x = 1) (hr : |r| ≤ mid d) :
    ‖a.loc t x r‖ < 1/2 ∧ angle (a.loc t x r) = x ∧
    a.gap t (a.loc t x r) = r := by
  obtain ⟨h₁,h₂⟩ := h.lower t hx
  have hp := h.facing t x hx
  have e : |r / a.h.facing t x| ≤ d := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    apply hr.trans
    exact (by simp [mid,sq]; nlinarith : _ ≤ d*d).trans
      (mul_le_mul_of_nonneg_left h₁ h.pos.le)
  rw [abs_le] at e
  have hs : 0 < a.h.r t x + r / a.h.facing t x := by linarith [h.pos]
  rw [gap,Axis.loc,angle_eq hx,angle_smul hs,angle_eq hx]
  refine ⟨(norm_le_rad _).trans_lt ?_, rfl, ?_⟩
  · rw [rad_smul,abs_of_pos hs,hx,mul_one]; linarith [h.small_d, h.inside t x hx]
  · rw [rad_smul,abs_of_pos hs,hx,mul_one,add_sub_cancel_left,mul_div_cancel₀ _ hp.ne']

lemma loc (t) {x r} (hx : rad x = 1) (hr : |r| ≤ mid d) :
    θ (a.loc t x r) = x ∧ b a d t (a.loc t x r) = r := by
  obtain ⟨h₁,h₂,h₃⟩ := h.near_loc t hx hr
  rw [θ,b,PDE.reduce_eq h₁,h₃]
  exact ⟨h₂, cap_on h.mp hr⟩

lemma germ (t) {x} (hx : rad x = 1) :
    b a d t =ᶠ[𝓝 (a.h.phase t x).1] a.gap t := by
  have hr : |(0:ℝ)| ≤ mid d := by simpa using h.mp.le
  rw [← loc0]
  have h₁ := (h.near_loc t hx hr).1
  have h₂ := (h.loc t hx hr).2
  have hc : Continuous (b a d t) :=
    h.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds h₁),
    hc.abs.continuousAt.eventually (ge_mem_nhds (show |b a d t (a.loc t x 0)| < mid d by
      simpa [h₂] using h.mp))] with y hy hz
  exact h.center hy hz

end Width

def coat (a : Axis) (d : ℝ) (f : (ℝ × V 3) × ℝ → E) (t : ℝ) (x : V 3) :=
  band (mid d/2) (b a d t x) • f ((t,θ x), b a d t x)

namespace Width
variable {d : ℝ} (h : Width a d)
include h

lemma coat_smooth {k : ℕ} (hk : k ≤ 120000) {f : (ℝ × V 3) × ℝ → E}
    (hf : ∀ t x r, rad x = 1 → ContDiffAt ℝ k f ((t,x),r)) :
    Smooth k (coat a d f) := by
  have le : (k : ℕ∞ω) ≤ W := by unfold W; exact_mod_cast hk
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, fun t x n => by rw [coat, coat, perθ, per_b]⟩
  rintro ⟨t,x⟩
  by_cases hb : |b a d t x| ≤ mid d
  · have ca := ((h.nearCd hb).2.of_le le).comp (t,x) contDiffAt_snd
    have cb := (h.smooth.of_le le).contDiffAt (x := (t,x))
    exact ((cd_band (k := k) (d := mid d/2)).comp_contDiffAt _ cb).smul
      ((hf t (θ x) _ (unitθ x)).comp (t,x) ((contDiffAt_fst.prodMk ca).prodMk cb))
  · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    have hi : 2*(mid d/2) < |uncurry (b a d) (t,x)| := by
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact not_le.mp hb
    filter_upwards [h.smooth.continuous.abs.continuousAt.eventually (le_mem_nhds hi)] with z hz
    change _ ≤ |b a d _ _| at hz
    change coat _ _ _ _ _ = 0
    rw [coat,band_off (half_pos h.mp) hz,zero_smul]

lemma coat_loc (f : (ℝ × V 3) × ℝ → E) (t) {x r}
    (hx : rad x = 1) (hr : |r| ≤ mid d/2) :
    coat a d f t (a.loc t x r) = f ((t,x),r) := by
  obtain ⟨h₁,h₂⟩ := h.loc t hx (hr.trans (half_le_self h.mp.le))
  rw [coat,h₁,h₂,band_on (half_pos h.mp) hr,one_smul]

end Width

/-! ## The flow and velocity field -/

namespace Flow

section
variable (ha : a.Good)
include ha

lemma freq (s x) : (a.h.phase s x).2 ≠ 0 :=
  ha.pole.valid.p_ne s x

lemma ray_eq (s x t) :
    ray a.p s (a.h.phase s x) t = Bichar.ray a.g s (a.h.phase s x) t := by
  rw [← ha.pole.valid.canonical.phase s x]
  exact (ha.agree s (angle x) t (rad_angle x)).self_of_nhds

lemma m (s x t) :
    a.h.m a.g s x t = (rad (ray a.p s (a.h.phase s x) t).2)⁻¹ := by
  rw [Sheet.m, Bichar.mult, ray_eq ha, Sheet.phase_snd, ha.pole.valid.unit, one_div]

lemma lift (s x t) :
    a.h.phase t (a.h.step a.g s x t) =
      dilPhase (a.h.m a.g s x t) (ray a.p s (a.h.phase s x) t) := by
  rw [← ha.pole.valid.invariant, m ha, ray_eq ha]
  rfl

lemma cd_ray (s) {x} (hx : rad x = 1) (t) :
    ContDiffAt ℝ W (fun z : (ℝ × V 3) × ℝ =>
      ray a.p z.1.1 (a.h.phase z.1.1 z.1.2) z.2) ((s,x),t) :=
  (by
    have hin := (ha.reg.phase s hx).comp ((s,x),t) contDiffAt_fst
    exact thenCd (contDiffAt_fst.fst.prodMk (hin.prodMk contDiffAt_snd))
      (ha.ham.cd_ray trivial (freq ha s x) trivial))

lemma cd_m (s) {x} (hx : rad x = 1) (t) :
    ContDiffAt ℝ W (fun z : (ℝ × V 3) × ℝ => a.h.m a.g z.1.1 z.1.2 z.2) ((s,x),t) := by
  simp only [m ha]
  have hn := ha.ham.ray_ne (mem_univ s) (freq ha s x) (mem_univ t)
  exact (thenCd (cd_ray ha s hx t).snd (contDiffAt_rad hn)).inv
    (rad_pos_iff.mpr hn).ne'

lemma cd_step (s) {x} (hx : rad x = 1) (t) :
    ContDiffAt ℝ W (fun z : (ℝ × V 3) × ℝ => a.h.step a.g z.1.1 z.1.2 z.2) ((s,x),t) := by
  have hn := ha.pole.valid.phase_ne t (a.h.step a.g s x t)
  rw [lift ha] at hn
  simp only [Sheet.step,Bichar.pRay,← ray_eq ha]
  exact thenCd (cd_ray ha s hx t).fst (contDiffAt_angle hn)

lemma cd_path (s) {x} (hx : rad x = 1) (b t) :
    ContDiffAt ℝ W (fun z : ((ℝ × V 3) × ℝ) × ℝ =>
      a.path z.1.1.1 z.1.1.2 z.1.2 z.2) (((s,x),b),t) := by
  have hp : ContDiffAt ℝ W (fun z => (z.1.1,z.2))
      ((((s,x),b),t) : ((ℝ × V 3) × ℝ) × ℝ) := contDiffAt_fst.fst.prodMk contDiffAt_snd
  exact thenCd ((contDiffAt_snd.prodMk (thenCd hp (cd_step ha s hx t))).prodMk
    ((thenCd hp (cd_m ha s hx t)).mul contDiffAt_fst.snd)) (cd_loc ha _ (a.h.rad_step ..) _)

end

def speed (a : Axis) (z : (ℝ × V 3) × ℝ) :=
  deriv (a.path z.1.1 z.1.2 z.2) z.1.1

def v (a : Axis) (d : ℝ) :=
  coat a d (speed a)

def ε (d : ℝ) := mid d / 2

def tube (a : Axis) (d : ℝ) : Tube where
  ε := ε d
  b := b a d
  v := v a d

/-- Model flow on positions. -/
def flow (a : Axis) (s t : ℝ) (y : V 3) :=
  a.path s (angle y) (a.gap s y) t

lemma smooth_v {d} (h : Width a d) : Smooth 110000 (v a d) := by
  apply h.coat_smooth (by decide)
  intro t x r hx
  have hf := cd_path h.toGood t hx r t
  let f (z : (ℝ × V 3) × ℝ) := a.path z.1.1 z.1.2 z.2
  exact (hf.fderiv (f := f) (g := fun z => z.1.1) contDiffAt_fst.fst
    (m := 110000) (by decide)).clm_apply (contDiffAt_const (c := (1:ℝ)))

lemma cd_flow (ha : a.Good) (s t) {y} (hy : y ≠ 0) :
    ContDiffAt ℝ W (uncurry (flow a s)) (t,y) := by
  have h₁ := (contDiffAt_angle (k := W) hy).comp (t,y) contDiffAt_snd
  have h₂ := (cd_gap ha s hy).comp (t,y)
    ((contDiffAt_const (c := s)).prodMk contDiffAt_snd)
  have hh := thenCd ((((contDiffAt_const (c := s)).prodMk h₁).prodMk h₂).prodMk contDiffAt_fst)
    (cd_path ha s (rad_angle _) _ _)
  exact hh

lemma gap0 (ha : a.Good) (s x) :
    a.gap s (a.h.phase s x).1 = 0 := by
  have hz := ha.pole.valid.gap_pt s x
  rw [Axis.gap]
  change _ * a.h.gap (a.h.pt s x) = 0
  rw [hz,mul_zero]

lemma phase (ha : a.Good) (s) {x} (hx : rad x = 1) (t) :
    flow a s t (a.h.phase s x).1 = (a.h.phase t (a.h.step a.g s x t)).1 := by
  rw [flow, gap0 ha, ha.pole.valid.angle_phase,angle_eq hx, Axis.path, mul_zero, loc0]

variable {d : ℝ} (h : Width a d)
include h

/-- The vector-field ODE holds near each point of a lifted generator. -/
lemma near (s) {x} (_hx : rad x = 1) (t) :
    ∀ᶠ z in 𝓝 (t,(a.h.phase s x).1),
      |a.h.m a.g s (angle z.2) z.1 * a.gap s z.2| ≤ ε d := by
  have hn := h.pole.valid.phase_ne s x
  have cg := (cd_gap h.toGood s hn).comp (t,(a.h.phase s x).1)
    ((contDiffAt_const (c := s)).prodMk contDiffAt_snd)
  have ca := (contDiffAt_angle (k := W) hn).comp (t,(a.h.phase s x).1) contDiffAt_snd
  have cm := thenCd (((contDiffAt_const (c := s)).prodMk ca).prodMk contDiffAt_fst)
    (cd_m h.toGood s (rad_angle _) t)
  exact ((cm.mul cg).continuousAt.abs.eventually (ge_mem_nhds
    (show |a.h.m a.g s (angle (a.h.phase s x).1) t * a.gap s (a.h.phase s x).1| < ε d from
      by rw [gap0 h.toGood, mul_zero, abs_zero]; exact half_pos h.mp)))

lemma coord (s t) {x} (hx : rad x = 1) :
    ∀ᶠ y in 𝓝 (a.h.phase s x).1,
      angle (flow a s t y) = a.h.step a.g s (angle y) t ∧
      a.gap t (flow a s t y) = a.h.m a.g s (angle y) t * a.gap s y := by
  filter_upwards [((continuous_const (y := t)).prodMk continuous_id).continuousAt.eventually
    (near h s hx t)] with y hy
  exact (h.near_loc _ (a.h.rad_step ..) (hy.trans (half_le_self h.mp.le))).2

variable [Sheet.RayAPI]

lemma path (s x r t) (hr : |a.h.m a.g s x t * r| ≤ ε d) :
    HasDerivAt (a.path s x r) (v a d t (a.path s x r t)) t := by
  let z := a.h.step a.g s x t
  have hh := h.pole.valid.raw
  have he : a.path s x r = a.path t z (a.h.m a.g s x t * r) := by
    funext u
    rw [Axis.path,Axis.path,hh.step_comp s x t u, hh.m_comp s x t u, mul_comm _ (a.h.m a.g t z u),
      mul_assoc]
  rw [v, Axis.path, h.coat_loc _ t (a.h.rad_step ..) hr, he]
  have hf := (cd_path h.toGood t (a.h.rad_step a.g s x t) (a.h.m a.g s x t * r) t).comp
    t ((contDiffAt_const (c := ((t,z),a.h.m a.g s x t * r))).prodMk contDiffAt_id)
  exact (hf.differentiableAt (by decide)).hasDerivAt

lemma ode (s) {x} (hx : rad x = 1) (t) :
    ∀ᶠ z in 𝓝 (t,(a.h.phase s x).1), HasDerivAt (fun u => flow a s u z.2)
      (v a d z.1 (flow a s z.1 z.2)) z.1 :=
  (near h s hx t).mono fun _ hz => path h s _ _ _ hz

omit h in
lemma same (ha : a.Good) (s) : flow a s s = id := by
  ext y : 1; rw [flow, Axis.path, ha.pole.valid.raw.m_self, ha.pole.valid.raw.step_self]
  simp [loc_gap ha]

end Flow

/-- Exchange time and parameter under C² regularity. -/
lemma variation {f : ℝ → E → F} {t y}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t,y)) {g : E → F}
    (hg : ∀ᶠ x in 𝓝 y, HasDerivAt (fun s => f s x) (g x) t) (v) :
    HasDerivAt (fun s => fderiv ℝ (f s) y v) (fderiv ℝ g y v) t := by
  let d := fderiv ℝ (uncurry f)
  have hfreq := hf.eventually (by decide)
  have hd := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have hdr (w) : HasFDerivAt (fun z => d z w) ((fderiv ℝ d (t,y)).flip w) (t,y) := by
    simpa using hd.clm_apply (hasFDerivAt_const w (t,y))
  have he : g =ᶠ[𝓝 y] (fun z => d z (1,0)) ∘ Prod.mk t := by
    filter_upwards [hg, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hfreq] with x hx hx'
    have hd' := (hx'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl
    exact hx.unique hd'
  rw [he.fderiv_eq, ((hdr (1,0)).comp y
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv]
  change HasDerivAt _ (fderiv ℝ d (t,y) (0,v) (1,0)) t
  rw [(hf.isSymmSndFDerivAt (by simp)).eq]
  have hz := (hdr (0,v)).comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)) rfl
  refine hz.congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hfreq] with s hs
  have hs' := ((hs.differentiableAt (by decide)).hasFDerivAt.comp y
    ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
  exact congrArg (· v) hs'

namespace Flow

def D (a : Axis) (s : ℝ) (x : V 3) (t : ℝ) :=
  fderiv ℝ (flow a s t) (a.h.phase s x).1

lemma diff (ha : a.Good) (s x t) :
    DifferentiableAt ℝ (flow a s t) (a.h.phase s x).1 :=
  ((cd_flow ha s t (ha.pole.valid.phase_ne s x)).comp (a.h.phase s x).1
    ((contDiffAt_const (c := t)).prodMk contDiffAt_id)).differentiableAt (by decide)

lemma diff_gap (ha : a.Good) (s x) :
    DifferentiableAt ℝ (a.gap s) (a.h.phase s x).1 :=
  ((cd_gap ha s (ha.pole.valid.phase_ne s x)).comp (a.h.phase s x).1
    ((contDiffAt_const (c := s)).prodMk contDiffAt_id)).differentiableAt (by decide)

variable {d : ℝ} (h : Width a d)
include h

lemma cov (s) {x} (hx : rad x = 1) (t w) :
    a.h.p t (a.h.step a.g s x t) ⬝ᵥ D a s x t w =
      a.h.m a.g s x t * (a.h.p s x ⬝ᵥ w) := by
  let m' (y : V 3) := a.h.m a.g s (angle y) t
  have e : a.gap t ∘ flow a s t =ᶠ[𝓝 (a.h.phase s x).1] m' * a.gap s :=
    (coord h s t hx).mono fun _ hy => hy.2
  have he : angle (a.h.phase s x).1 = x :=
    (h.pole.valid.angle_phase ..).trans (angle_eq hx)
  have dm : DifferentiableAt ℝ m' (a.h.phase s x).1 := by
    have cd := thenCd (((contDiffAt_const (c := s)).prodMk
      (contDiffAt_angle (k := W) (h.pole.valid.phase_ne s x))).prodMk
      (contDiffAt_const (c := t))) (cd_m h.toGood s (rad_angle _) t)
    exact cd.differentiableAt (by decide)
  have e' := congrArg (· w) (e.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp _ (by rw [phase h.toGood s hx t]; exact diff_gap h.toGood _ _)
    (diff h.toGood s x t), phase h.toGood s hx t, fderiv_mul dm (diff_gap h.toGood s x),
    gap0 h.toGood, show m' _ = a.h.m a.g s x t by simp [m', he]] at e'
  simp [dgap h.toGood s hx, dgap h.toGood t (a.h.rad_step a.g s x t)] at e'
  exact e'

variable [Sheet.RayAPI]

omit h in
lemma D_self (ha : a.Good) (s x w) : D a s x s w = w := by
  rw [D,same ha,fderiv_id]; rfl

omit [Sheet.RayAPI] in
lemma dvd (t x) : DifferentiableAt ℝ (v a d t) x :=
  (((smooth_v h).cd.comp
    ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by decide)) x

lemma hdr (s) {x} (hx : rad x = 1) (t w) :
    HasDerivAt (fun t => D a s x t w) (fderiv ℝ (v a d t)
      (a.h.phase t (a.h.step a.g s x t)).1 (D a s x t w)) t := by
  have e := variation ((cd_flow h.toGood s t (h.pole.valid.phase_ne s x)).of_le
    (by decide)) (g := v a d t ∘ flow a s t)
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (ode h s hx t)) w
  rw [fderiv_comp _ (dvd h t _) (diff h.toGood s x t), phase h.toGood s hx t] at e
  exact e

omit h [Sheet.RayAPI] in
lemma halves {f : ℝ → E × F} {v t} (hf : HasDerivAt f v t) :
    HasDerivAt (fun t => (f t).1) v.1 t ∧ HasDerivAt (fun t => (f t).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ hf,
   (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ hf⟩

lemma velocity (s) {x} (hx : rad x = 1) :
    (hamVF (a.p s) (a.h.phase s x)).1 = v a d s (a.h.phase s x).1 := by
  have hf := (ode h s hx s).self_of_nhds
  rw [same h.toGood, id_eq] at hf
  have hr := (halves (h.ham.ray_deriv (mem_univ s) (freq h.toGood s x) (mem_univ s))).1
  have e (t) : flow a s t (a.h.phase s x).1 =
      (ray a.p s (a.h.phase s x) t).1 := by
    rw [phase h.toGood s hx t,lift h.toGood]; rfl
  simp only [ray_self] at hr
  exact (hr.congr_of_eventuallyEq (.of_forall e)).unique hf

lemma spatial (s) {x} (hx : rad x = 1) (w) :
    (hamVF (a.p s) (a.h.phase s x)).2 ⬝ᵥ w =
      - (fderiv ℝ (v a d s) (a.h.phase s x).1 w ⬝ᵥ (a.h.phase s x).2) := by
  have hc (t) : (ray a.p s (a.h.phase s x) t).2 ⬝ᵥ D a s x t w =
      a.h.p s x ⬝ᵥ w := by
    apply mul_left_cancel₀ (h.pole.valid.raw.m_pos s x t).ne'
    rw [← cov h s hx t w, ← Sheet.phase_snd, lift h.toGood]
    exact (smul_dotProduct (a.h.m a.g s x t) _ _).symm
  have hf := h.ham.ray_deriv (mem_univ s) (freq h.toGood s x) (mem_univ s)
  have hdr' := (halves hf).2.dotProduct (hdr h s hx s w)
  simp only [hc, ray_self, D_self h.toGood, h.pole.valid.raw.step_self, angle_eq hx] at hdr'
  rw [eq_neg_iff_add_eq_zero, dotProduct_comm _ (a.h.phase s x).2]
  exact hdr'.unique (hasDerivAt_const _ _)

omit h [Sheet.RayAPI] in
lemma symplectic (p : Ph → ℝ) (z w) :
    fderiv ℝ p z w = (hamVF p z).1 ⬝ᵥ w.2 - (hamVF p z).2 ⬝ᵥ w.1 := by
  have e : w = ∑ i, (w.2 i • (0, Pi.single i 1) + w.1 i • (Pi.single i 1,0) : Ph) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp only [hamVF, dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add, map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

omit [Sheet.RayAPI] h in
lemma dp (ha : a.Good) (s x) :
    DifferentiableAt ℝ (a.p s) (a.h.phase s x) :=
  ((ha.ham.path.cd (mem_univ s) (freq ha s x)).comp _
    ((contDiffAt_const (c := s)).prodMk contDiffAt_id)).differentiableAt (by decide)

lemma double : a.Double (fun s z => a.p s z - v a d s z.1 ⬝ᵥ z.2) := by
  constructor
  · intro s x hx
    let z := a.h.phase s x
    have hp : HasDerivAt (fun r => a.p s (dilPhase r z)) (a.p s z) 1 := by
      have hm := (hasDerivAt_id' (1:ℝ)).smul_const (a.p s z)
      rw [one_smul] at hm
      refine hm.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds zero_lt_one] with r hr
      simpa [z] using h.ham.path.dil (mem_univ s) (freq h.toGood s x) hr
    have hd : HasDerivAt (fun r => dilPhase r z) (0,z.2) 1 := by
      simpa only [one_smul] using!
        ((hasDerivAt_const (1:ℝ) z.1).prodMk ((hasDerivAt_id' _).smul_const z.2))
    have e := hp.unique ((dp h.toGood s x).hasFDerivAt.comp_hasDerivAt_of_eq _ hd
      (by simp [dilPhase,z]))
    rw [symplectic, velocity h s hx] at e
    exact sub_eq_zero.mpr (by simpa [z] using e)
  · intro s x hx
    let q (z : Ph) := v a d s z.1 ⬝ᵥ z.2
    have hq : DifferentiableAt ℝ q (a.h.phase s x) :=
      ((dvd h s _).comp _ differentiableAt_fst).dotProduct differentiableAt_snd
    change fderiv ℝ (a.p s - q) _ = _
    rw [fderiv_sub (dp h.toGood s x) hq, sub_eq_zero]
    refine ContinuousLinearMap.ext fun w => ?_
    rw [symplectic, spatial h s hx, velocity h s hx, sub_neg_eq_add, add_comm]
    let l (t : ℝ) := a.h.phase s x + t • w
    have l0 : l 0 = a.h.phase s x := by simp [l]
    have hl : HasDerivAt l w 0 := by
      simpa only [one_smul] using!
        (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (a.h.phase s x))
    have hd := (dvd h s (a.h.phase s x).1).hasFDerivAt.comp_hasDerivAt_of_eq _
      (halves hl).1 (congrArg Prod.fst l0.symm)
    have e := (hd.dotProduct (halves hl).2).unique (hq.hasFDerivAt.comp_hasDerivAt_of_eq _ hl l0.symm)
    simpa only [comp_apply,l0] using e

end Flow

/-! ## Divergence integral -/

def vol (x y z : V 3) : ℝ :=
  x 0 * (y 1*z 2 - y 2*z 1) + x 1 * (y 2*z 0 - y 0*z 2) + x 2 * (y 0*z 1 - y 1*z 0)

lemma vol_scale (x y z : V 3) (a b c : ℝ) :
    vol (a • x) (b • y) (c • z) = a*b*c*vol x y z := by
  simp only [vol,Pi.smul_apply,smul_eq_mul]; ring

lemma vol_scale₂ (x y z : V 3) (b c : ℝ) :
    vol x (b • y) (c • z) = b*c*vol x y z := by
  simpa using vol_scale x y z 1 b c

lemma vol_edit (x y z : V 3) (b c : ℝ) :
    vol x (y + b • x) (z + c • x) = vol x y z := by
  simp only [vol,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

lemma vol_angle {x : V 3} (hx : rad x = 1) (y z) :
    vol x (fderiv ℝ angle x y) (fderiv ℝ angle x z) = vol x y z := by
  rw [fderiv_angle (unit hx), fderiv_angle (unit hx), angle_eq hx,hx,
    inv_one,one_smul,one_smul,sub_eq_add_neg,sub_eq_add_neg,
    ← neg_smul,← neg_smul,vol_edit]

lemma vol_hdr (A : V 3 →L[ℝ] V 3)
    {x y z : ℝ → V 3} {t}
    (hx : HasDerivAt x (A (x t)) t) (hy : HasDerivAt y (A (y t)) t)
    (hz : HasDerivAt z (A (z t)) t) :
    HasDerivAt (fun t => vol (x t) (y t) (z t))
      ((∑ i, A (Pi.single i 1) i)*vol (x t) (y t) (z t)) t := by
  have e (u : V 3) : A u = ∑ i, u i • A (Pi.single i 1) := by
    simp_rw [← map_smul, ← map_sum]
    congr
    ext j; simp [Pi.single_apply]
  rw [hasDerivAt_pi] at hx hy hz
  have h i j k := (hx i).mul (((hy j).mul (hz k)).sub ((hy k).mul (hz j)))
  have hd := ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)
  refine hd.congr_deriv ?_
  rw [e (x t),e (y t),e (z t)]
  simp only [vol,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    Pi.sub_apply]
  ring

lemma scalar_law {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ t, HasDerivAt f (g t * f t) t) (t) :
    f t = Real.exp (∫ s in (0:ℝ)..t, g s) * f 0 := by
  have hz (u) : HasDerivAt (fun t => f t * Real.exp (-(∫ s in (0:ℝ)..t, g s))) 0 u :=
    ((hf u).mul ((hg.integral_hasStrictDerivAt 0 u).hasDerivAt.neg.exp)).congr_deriv
      (by ring)
  have hm := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt)
    (fun u => (hz u).deriv) t 0
  simp [Real.exp_neg, ← div_eq_mul_inv] at hm
  rw [mul_comm]
  exact (div_eq_iff (Real.exp_pos _).ne').mp hm

namespace Flow

def posn (a : Axis) (t : ℝ) (x : V 3) := (a.h.phase t x).1
def push (a : Axis) (x) := fderiv ℝ (posn a 0) x

lemma vol_push (ha : a.Good) {x} (hx : rad x = 1) (y z) :
    vol x (push a x y) (push a x z) = a.h.r 0 x * a.h.r 0 x * vol x y z := by
  have hp : DifferentiableAt ℝ (a.h.r 0) x :=
    ((ha.reg 0 hx).fst.comp x ((contDiffAt_const (c := (0:ℝ))).prodMk
      contDiffAt_id)).differentiableAt (by decide)
  have h (w) : push a x w =
      a.h.r 0 x • (fderiv ℝ angle x w) + (fderiv ℝ (a.h.r 0) x w) • x := by
    have hn := (contDiffAt_angle (k := 1) (unit hx)).differentiableAt (by decide)
    change fderiv ℝ (a.h.r 0 • angle) x w = _
    rw [fderiv_smul hp hn,angle_eq hx]
    rfl
  rw [h,h,vol_edit,vol_scale₂,vol_angle hx]

lemma posn_flow (ha : a.Good) (s t x) :
    flow a s t (posn a s x) = posn a t (a.h.step a.g s x t) := by
  rw [posn,flow,gap0 ha,ha.pole.valid.angle_phase,Axis.path,mul_zero,loc0,
    ha.pole.valid.canonical.step]
  rfl

lemma D_push (ha : a.Good) {x} (hx : rad x = 1)
    (hx' : a.h.step a.g 0 x a.P = x) (w) :
    D a 0 x a.P (push a x w) = push a x (a.h.jac a.g 0 x a.P w) := by
  let f (y) := a.h.step a.g 0 y a.P
  have p : posn a a.P = posn a 0 := funext fun y => by
    simpa [posn] using congrArg Prod.fst (ha.pole.periodic.phase_period 0 y)
  have hp : DifferentiableAt ℝ (posn a 0) x :=
    ((ha.reg.phase 0 hx).fst.comp x ((contDiffAt_const (c := (0:ℝ))).prodMk
      contDiffAt_id)).differentiableAt (by decide)
  have hf : DifferentiableAt ℝ f x :=
    ((cd_step ha 0 hx a.P).comp x
      (((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id).prodMk
        (contDiffAt_const (c := a.P)))).differentiableAt (by decide)
  have e : flow a 0 a.P ∘ posn a 0 = posn a 0 ∘ f :=
    funext fun y => by simp [posn_flow ha,p,f]
  change f x = x at hx'
  have e' := congrArg (fun q => fderiv ℝ q x w) e
  rw [fderiv_comp x (show DifferentiableAt ℝ _ (posn a 0 x) from diff ha 0 x a.P) hp,
    fderiv_comp x (by rwa [hx']) hf,hx'] at e'
  exact e'

variable {d : ℝ} (h : Width a d)
include h

lemma D_rad {x} (hx : rad x = 1) (hx' : a.h.step a.g 0 x a.P = x) :
    D a 0 x a.P x = (a.h.m a.g 0 x a.P) • x := by
  let f r := a.loc 0 x (a.h.facing 0 x*r)
  have hd : HasDerivAt f x 0 := by
    have e r : f r = (a.h.r 0 x + r) • x := by
      unfold f
      rw [Axis.loc, angle_eq hx,
        mul_div_cancel_left₀ _ (h.facing 0 x hx).ne']
    rw [funext e]
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0:ℝ)).const_add (a.h.r 0 x)).smul_const x)
  have h0 : (a.h.phase 0 x).1 = f 0 := by simp [f,loc0]
  have hu := (diff h.toGood 0 x a.P).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0
  apply hu.unique
  let m := a.h.m a.g 0 x a.P
  have hf0 : HasDerivAt (fun r => m*r) m 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul m
  have hd' : HasDerivAt f x (m*0) := by simpa using hd
  refine (hd'.scomp _ hf0).congr_of_eventuallyEq ?_
  have hp : a.loc a.P = a.loc 0 := by simpa using loc_period h.toGood 0
  have hc : Continuous (fun r => |a.h.facing 0 x * r|) :=
    (continuous_const.mul continuous_id).abs
  filter_upwards [(hc.tendsto 0).eventually (ge_mem_nhds
    (show |a.h.facing 0 x * 0| < mid d by simpa using h.mp))] with r hr
  obtain ⟨_,h₁,h₂⟩ := h.near_loc 0 hx hr
  simp only [comp_apply,f]
  rw [flow,h₁,h₂,Axis.path,hx',hp,mul_left_comm]

lemma cont_div : Continuous (fun z : ℝ × V 3 => divergence (v a d z.1) z.2) := by
  have hd : Continuous (fun z : ℝ × V 3 => fderiv ℝ (v a d z.1) z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hi : ContDiffAt ℝ 2 (uncurry (fun z : ℝ × V 3 => v a d z.1)) (z,z.2) :=
      (by
        have cd : ContDiff ℝ 2 (uncurry (v a d)) := (smooth_v h).cd.of_le (by decide)
        have e := cd.comp_contDiffAt (z,z.2)
          (f := fun p => (p.1.1,p.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
        exact e)
    exact (hi.fderiv (m := 1) contDiffAt_snd (by decide)).continuousAt
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp (hd.clm_apply continuous_const)

variable [Sheet.RayAPI]

section
variable {q} (hq : a.h.Orbit a.g q)
include hq

lemma det (x y z) :
    vol (D a 0 (q 0) a.P x) (D a 0 (q 0) a.P y) (D a 0 (q 0) a.P z) =
      Real.exp ((tube a d).logJac a q) * vol x y z := by
  let f t := vol (D a 0 (q 0) t x) (D a 0 (q 0) t y) (D a 0 (q 0) t z)
  let g t := divergence (v a d t) (a.h.phase t (q t)).1
  have cp : Continuous (fun t => (a.h.phase t (q t)).1) :=
    continuous_iff_continuousAt.mpr fun t => by
      have he := thenCd (contDiffAt_id.prodMk ((hq.cd h.pole.valid.raw).contDiffAt
        (x := t))) ((h.reg.phase t (hq.rad t)).of_le (by decide))
      exact he.fst.continuousAt
  have cg := (cont_div h).comp (continuous_id.prodMk cp)
  change Continuous g at cg
  have hf (t) : HasDerivAt f (g t * f t) t := by
    have hde (w) := hdr h 0 (hq.rad 0) t w
    simp only [hq.step] at hde
    have he := vol_hdr _ (hde x) (hde y) (hde z)
    exact he
  have e := scalar_law cg hf a.P
  rw [show f 0 = vol x y z by simp [f,D_self h.toGood]] at e
  exact e

variable (hp : Periodic q a.P) {r} (hr : a.h.m a.g 0 (q 0) a.P = Real.exp r)
include hp hr

lemma vol_step (y z) :
    vol (q 0) (a.h.jac a.g 0 (q 0) a.P y) (a.h.jac a.g 0 (q 0) a.P z) =
      Real.exp ((tube a d).logJac a q - r) * vol (q 0) y z := by
  have hx := hq.rad 0
  have hx' := (hq.step 0 a.P).trans (by simpa using hp 0)
  have e := det h hq (q 0) (push a (q 0) y) (push a (q 0) z)
  have hs (x y z m) : vol (m • x) y z = m * vol x y z := by
    simpa using vol_scale x y z m 1 1
  rw [D_rad h hx hx', D_push h.toGood hx hx', D_push h.toGood hx hx',
    hs, vol_push h.toGood hx, vol_push h.toGood hx, hr] at e
  rw [Real.exp_sub, div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne']
  have hp' := (h.pole.valid.pos 0 (q 0)).ne'
  apply mul_left_cancel₀ (mul_ne_zero hp' hp')
  linear_combination e

lemma vol_run (n : ℕ) (y z) :
    vol (q 0) (a.h.jac a.g 0 (q 0) (n • a.P) y) (a.h.jac a.g 0 (q 0) (n • a.P) z) =
      Real.exp (n * ((tube a d).logJac a q - r)) * vol (q 0) y z := by
  have hv := h.pole.valid.raw
  induction n generalizing y z with
  | zero => simp [hv.jac_self,vol_angle (hq.rad 0)]
  | succ n ih =>
    have e := hv.jac_period h.pole.periodic 0 (q 0) (n • a.P)
    rw [zero_add] at e
    rw [succ_nsmul, hv.jac_comp 0 (hq.rad 0) a.P, hq.step,
      show q a.P = q 0 by simpa using hp 0, e,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ih,
      vol_step h hq hp hr,Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc]

lemma vol_back (n : ℕ) (y z) :
    vol (q 0) (a.h.jac a.g (n • a.P) (q 0) 0 y) (a.h.jac a.g (n • a.P) (q 0) 0 z) =
      Real.exp (-(n * ((tube a d).logJac a q - r))) * vol (q 0) y z := by
  have hv := h.pole.valid.raw
  have eq := hv.jac_comp (n • a.P) (hq.rad (n • a.P)) 0 (n • a.P)
  rw [hq.step,show q (n • a.P) = q 0 by simpa using hp.nsmul n 0,hv.jac_self] at eq
  rw [Real.exp_neg, eq_inv_mul_iff_mul_eq₀ (Real.exp_pos _).ne', ← vol_run h hq hp hr]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← eq,
    vol_angle (hq.rad 0)]

end
end Flow

lemma vol_cone {x y z} (hx : rad x = 1)
    (cy : Sheet.InConeStrict 0 y) (cz : Sheet.InConeStrict 1 z)
    (hy : x ⬝ᵥ y = 0) (hz : x ⬝ᵥ z = 0) :
    vol x y z ≠ 0 := by
  have e : x 0 * vol x y z = y 1 * z 2 - y 2 * z 1 := by
    rw [vol]
    have h := rad_eq_one.mp hx
    simp only [dotProduct,Fin.sum_univ_three] at h hy hz
    linear_combination (y 1 * z 2 - y 2 * z 1) * h +
      (x 2 * z 1 - x 1 * z 2) * hy + (x 1 * y 2 - x 2 * y 1) * hz
  have ha : |y 2| < y 1 := by
    have h : |y 2| < y 1 / 20 := cy 1 (by decide)
    linarith [abs_nonneg (y 2)]
  have hb : |z 1| < z 2 := by
    have h : |z 1| < z 2 / 20 := cz 0 (by decide)
    linarith [abs_nonneg (z 1)]
  have hp : y 2 * z 1 < y 1 * z 2 :=
    (le_abs_self _).trans_lt (by rw [abs_mul]; gcongr)
  intro hz; rw [hz] at e; linarith

lemma vol_limit {x : V 3} (hx : x 0 ≠ 0) {g : ℝ}
    {J : ℕ → V 3 →L[ℝ] V 3} {c : ℝ}
    (he : ∀ n y z, vol x (J n y) (J n z) = Real.exp (n * g) * vol x y z)
    (hd : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-(n * c)) * ‖J n‖ ≤ ε) :
    g < 2*c := by
  let y : V 3 := Pi.single 1 1
  let z : V 3 := Pi.single 2 1
  let K (n : ℕ) := Real.exp (-(n*c)) • J n
  have hk : Tendsto K atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    filter_upwards [hd _ (half_pos hp)] with n hn
    rw [dist_zero_right, show K n = _ • _ from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact hn.trans_lt (half_lt_self hp)
  have hc : Continuous (fun L : V 3 →L[ℝ] V 3 => vol x (L y) (L z)) := by
    unfold vol; fun_prop
  have hx' : vol x y z ≠ 0 := by simpa [vol,y,z] using hx
  obtain ⟨n,hn⟩ := (((hc.tendsto 0).comp hk).abs.eventually
    (gt_mem_nhds (show |vol x ((0 : V 3 →L[ℝ] V 3) y) ((0 : V 3 →L[ℝ] V 3) z)| <
      |vol x y z| by simpa [vol] using abs_pos.mpr hx'))).exists
  change |vol x (Real.exp _ • J n y) (Real.exp _ • J n z)| < |vol x y z| at hn
  rw [vol_scale₂,he,← mul_assoc,← Real.exp_add,← Real.exp_add,abs_mul,
    abs_of_pos (Real.exp_pos _)] at hn
  by_contra! h
  apply hn.not_ge
  apply le_mul_of_one_le_left (abs_nonneg _)
  rw [Real.one_le_exp_iff]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

namespace Flow

variable [Sheet.RayAPI] [Sheet.PoleAPI]
variable {d : ℝ} (h : Width a d)
include h

lemma red : (tube a d).logJac a a.src = (a.κ + a.slow 0 + a.slow 1)*a.P := by
  obtain ⟨e,he⟩ := h.pole.axes
  have ho := h.pole.ns.sourcePole.orbit
  have hv := vol_cone (ho.rad 0) (he.cone 0 _) (he.cone 1 _) (he.tang 0 _) (he.tang 1 _)
  have hr := vol_step h ho h.pole.laws.periodic_src h.pole.m_src (e 0 0) (e 1 0)
  have hp (i) : e i a.P = e i 0 := by simpa using he.period i 0
  rw [he.step,he.step,hp,hp,vol_scale₂,← Real.exp_add] at hr
  have := Real.exp_injective (mul_right_cancel₀ hv hr)
  linarith

lemma blue : |(tube a d).logJac a a.sink - a.k*a.P| ≤ 0.002*a.κ*a.P := by
  have ho := h.pole.ns.sinkPole.orbit
  have hp := h.pole.laws.periodic_sink
  have hx : a.sink 0 0 ≠ 0 := by
    have hl := (norm_le_pi_norm (a.sink 0 + Sheet.N) 0).trans_lt
      ((norm_le_rad _).trans_lt (h.pole.near_sink 0))
    intro he
    norm_num [he, Sheet.N] at hl
  have hP := h.pole.periodic.pos
  have ht : Tendsto (fun n : ℕ => n • a.P) atTop atTop := by
    simp only [nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hP
  let c := 2*Frame.common a.a*a.κ*a.P
  have hc : 2*c ≤ 0.002*a.κ*a.P := by
    calc
      _ = 4*Frame.common a.a*a.κ*a.P := by unfold c; ring
      _ ≤ _ := by
        have hz := h.pole.numbers.valid.κ_pos
        gcongr; linarith [h.common]
  refine (max_lt ?_ ?_).le.trans hc
  · refine vol_limit hx (vol_run h ho hp h.pole.m_sink) ?_
    intro ε hε
    obtain ⟨T,hT⟩ := h.pole.laws.decay_a ε hε
    filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
    have hv := hT (n • a.P) _ 0 (ho.rad (n • a.P))
      (by rw [zero_sub, neg_mul_neg, one_mul]; exact hn)
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Sheet.a,ho.step,
      Sheet.exponential, show _ * (0 - n • a.P) = -(n*c) from exp_eq n] at hv
    exact hv
  · refine vol_limit hx (J := fun n => a.h.jac a.g (n • a.P) (a.sink 0) 0)
      (fun n y z => by rw [mul_neg]; exact vol_back h ho hp h.pole.m_sink n y z) ?_
    intro ε hε
    obtain ⟨T,hT⟩ := h.pole.laws.decay_b ε hε
    filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
    have hv := hT (n • a.P) _ 0 (ho.rad 0)
      (by rw [zero_sub, neg_mul_neg, one_mul]; exact hn)
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Sheet.exponential,
      show _ * (0 - n • a.P) = -(n*c) from exp_eq n] at hv
    exact hv
where
  exp_eq (n : ℕ) : 2*Frame.common a.a*a.κ * (0 - n • a.P) =
      -(n*(2*Frame.common a.a*a.κ*a.P)) := by rw [nsmul_eq_mul]; ring

lemma good : (tube a d).Good a where
  pos := half_pos h.mp
  smooth_b := ⟨h.smooth.of_le (by decide), per_b a d⟩
  smooth_v := smooth_v h
  periodic_b := fun t => funext fun x => by
    change b a d _ _ = b a d _ _
    rw [b,b,gap_period h.toGood t]
  loc_b t x r hx hr := (h.loc t hx (hr.trans (half_le_self h.mp.le))).2
  repr t y hy hb := by
    refine ⟨rad_angle y, ?_⟩
    rw [show (tube a d).b _ _ = _ from h.center hy (hb.trans (half_le_self h.mp.le)),
      loc_gap h.toGood]
  germ t x := h.germ t
  grad t x hx := by
    ext i
    change fderiv ℝ (b a d t) _ _ = _
    rw [(h.germ t hx).fderiv_eq,dgap h.toGood t hx]
    simp
  extend k hk f hf := by
    let g (y : (ℝ × V 3) × ℝ) := uncurry f y.1
    exact ⟨coat a d g,
      h.coat_smooth (hk.trans (by decide)) (fun t x r hx =>
        (hf t x hx).comp (f := Prod.fst) ((t,x),r) contDiffAt_fst),
      fun t x _ hx hr => h.coat_loc g t hx hr⟩
  path s x r t _ := path h s x r t
  match_ham := double h
  log_src := red h
  log_sink := blue h

end Flow

end Collar

theorem tubeAPI [Sheet.RayAPI] [Sheet.PoleAPI] : TubeAPI where
  tube ha := by
    obtain ⟨d,h⟩ := Collar.width ha
    exact ⟨_, Collar.Flow.good h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Packet.tubeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

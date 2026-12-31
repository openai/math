module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc.Spots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flint.ControlThroughFlint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Synthesis of Flint

We reuse the two-spot machine from `Laser.Quart.Spots` for all the duties.
We do a fixed design in an identity frame. Instead of a scalar-bump description
of the profile, here we need the profile in a **varying frame**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flint

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

open _root_.Filter EAlg Ultra _root_.Matrix
open Stab.Port.Control Stab.Laser Stab.Laser.Quart Stab.Laser.Quart.Calc
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Flat seed -/

def flat : Frame := (Reduced.encode (eta 4), 1)

lemma flat_valid : Valid flat where
  good := Reduced.good_encode (sliced_eta 4)
  pull := by rw [flat, Reduced.decode_encode_sliced (sliced_eta 4), pull_one]

lemma flat_body : mat (Reduced.body flat.1) = eta 4 := by
  have h : eta 4 1 1 = 1 := by simp [eta]
  rw [flat, Reduced.body_encode (by rw [h]; exact one_ne_zero), h, inv_one, one_smul,
    mat_ten_of_isSymm (sliced_eta 4).isSymm]

/-- Two spatial vectors, corrected along a null vector. -/
def axes (d : V 3) (i : Fin 2) : V 4 :=
  tx 0 (Pi.single i.castSucc 1) +
    (d i.castSucc / (1 + d 2)) • tx 1 (Pi.single 2 (-1))

lemma axes_screen {d : V 3} (hd : 0 < d 2) :
    IsScreen (Reduced.body flat.1) (Quart.cov flat d) (axes d) where
  trans i := by
    have e (t : ℝ) (x : V 3) : tx 1 (-d) ⬝ᵥ tx t x = 1 * t + (-d) ⬝ᵥ x := by
      rw [dotProduct, Fin.sum_univ_succ, tx_zero, tx_zero]
      simp only [tx_succ, dotProduct]
    rw [Quart.cov, flat, inv_one, transpose_one, one_mulVec, axes, dotProduct_add,
      dotProduct_smul, smul_eq_mul, e, e]
    simp only [dotProduct_single, Pi.neg_apply, one_mul, mul_one, mul_neg, neg_neg, zero_add]
    rw [div_mul_cancel₀ _ (by positivity), neg_add_cancel]
  gram i j := by
    rw [flat_body, ← bil]
    simp only [axes, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, bil_eta_tx,
      dotProduct_single, Pi.single_apply]
    rw [ite_eq_right (show j.castSucc ≠ 2 from j.castSucc_ne_last),
      ite_eq_right (show 2 ≠ i.castSucc from i.castSucc_ne_last.symm)]
    simp [eq_comm (a := j) (b := i)]

lemma axes_cd {d : V 3} (hd : 0 < d 2) :
    ContDiffAt ℝ ∞ axes d := by
  apply contDiffAt_pi.mpr
  intro i
  have e (j : Fin 3) : ContDiffAt ℝ ∞ (fun x => x j) d := contDiffAt_pi.mp contDiffAt_id j
  exact contDiffAt_const.add
    (((e i.castSucc).div (contDiffAt_const.add (e 2)) (show 1 + d 2 ≠ 0 by positivity)).smul
      contDiffAt_const)

def ray (p : Desk) : Ten ℂ := polarSection flat.1 (axes (skyDir p.2))

lemma ray_seed : Seed (fun _ => flat) ray where
  frame := .of_forall fun _ => ⟨contDiffAt_const, flat_valid⟩
  beam := by
    have ev : ∀ᶠ p : Desk in 𝓝 0, rad p.2 < 1 :=
      (continuous_rad.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [ev] with p hp
    have pos := skyDir_pos hp
    exact ⟨polarSection_cd contDiffAt_const
        ((axes_cd pos).comp p ((cd_skyDir hp).comp p contDiffAt_snd)),
      circular_polarSection flat_valid.good (axes_screen pos),
      intensity_polarSection flat_valid.good (axes_screen pos)⟩

/-! ## Frame transfer

We can work in any valid frame: invert the linear map to inner variables.
-/

def relay (f : Frame) (x : Ten ℂ) : Ten ℂ :=
  coeff⁻¹ • cmul (of (push f))⁻¹ x

variable {f : Frame}

lemma push_nonsing (hf : Valid f) : (of (push f)).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  exact Calc.Fiber.push_injective hf

lemma send_back (hf : Valid f) (x : Ten ℂ) :
    send f (cmul (of (push f))⁻¹ x) = x := by
  rw [send, ← cmul_mul, Matrix.mul_nonsing_inv _ (push_nonsing hf).isUnit, cmul_one]

lemma equalize (hf : Valid f) (x : Ten ℂ) :
    coeff • send f (relay f x) = x := by
  rw [relay, map_smul, send_back hf, smul_inv_smul₀]
  unfold coeff
  exact div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

lemma back_circular (hf : Valid f) {p : V 3 → Ten ℂ} (hp : Helical p)
    (d : V 3) (hd : rad d = 1) :
    circular f.1 (Quart.cov f d) (relay f (p d)) := by
  refine circular.smul ⟨?_, ?_⟩ _
  · rw [lor_iff hf, send_back hf]
    exact hp.transverse d hd
  · rw [← send_pair hf, send_back hf]
    exact hp.null d hd

lemma push_omega (hf : Valid f) :
    ContDiffAt ℝ ω (fun F => of (push F)) f := by
  -- As in push_cd, but keeping the top order for smoothness in a neighborhood
  have d : ContDiffAt ℝ ω (fun z : Frame × Ten ℝ => Calc.density z.1 z.2) (f, f.1) :=
    Palatini.hdens_cd ((pullMat_cd contDiffAt_fst.snd).matrix_mulVec
      (Reduced.phys_cd contDiffAt_const contDiffAt_snd)) (metric_det hf)
  refine contDiffAt_matrix.mpr fun s i => ?_
  exact (ContDiffAt.fderiv (f := fun F v => Calc.density F v s)
    (contDiffAt_pi.mp d s) contDiffAt_fst le_top).clm_apply contDiffAt_const

lemma relay_omega (hf : Valid f) (x : Ten ℂ) :
    ContDiffAt ℝ ω (fun p => relay p.1 p.2) (f, x) := by
  unfold relay
  apply ContDiffAt.const_smul
  apply cmul_cd _ contDiffAt_snd
  exact ((push_omega hf).matrix_inv (push_nonsing hf)).fun_comp
    (f := Prod.fst) (f, x) contDiffAt_fst

/-! ## Static beam and variable width modulation -/

open Stab.Laser.Quart.Calc.Window

/-- A beam independent of time. -/
def static (b : V 3 → Ten ℂ) : Beam := fun x => b x.2

def profile (b : V 3 → Ten ℂ) (a : ℝ × V 3 → ℝ)
    (f : Frame) (s : ℝ) (d : V 3) : Ten ℂ :=
  a (s, d) • relay f (b d)

variable {b : V 3 → Ten ℂ} {a : ℝ × V 3 → ℝ} {r : ℝ}

lemma pulse_cd (hb : Spin (static b)) : ContDiff ℝ ∞ b :=
  hb.cd.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

lemma profile_good (hb : Spin (static b)) (ha : Window r a) (hf : Valid f)
    (s : ℝ) : Profile f (profile b a f s) where
  smooth d _ := by
    have hd : ContDiffAt ℝ ∞ (fun x => relay f (b x)) d :=
      ((relay_omega hf (b d)).of_le le_top).comp (g := fun p => relay p.1 p.2)
        (f := fun x => (f, b x)) d (contDiffAt_const.prodMk (pulse_cd hb).contDiffAt)
    exact (ha.cd.contDiffAt.comp d (contDiffAt_const.prodMk contDiffAt_id)).smul hd
  cap d hd hs := by
    have e : a (s, d) = 0 := by
      by_contra ne
      exact hs.not_ge (ha.cap s d hd ne)
    rw [profile, e, zero_smul]
  circ d hd := (back_circular hf (hb.hel 0) d hd).real_smul _

lemma profile_adjust (hf : Valid f) (s : ℝ) (d : V 3) :
    adjust f (profile b a f s) d = carrierAt (static b) a (1 * s, s) d := by
  rw [adjust, profile, ← Complex.coe_smul, map_smul, Complex.coe_smul, smul_comm coeff, equalize hf]
  rfl

/-! ## Variable duty time -/

def rate (δ : ℝ) : ℝ := δ⁻¹ ^ (4⁻¹ : ℝ)

lemma rate_pos {δ : ℝ} (h : 0 < δ) : 0 < rate δ := by unfold rate; positivity

lemma rate_spec {δ : ℝ} (h : 0 < δ) : δ * rate δ ^ 4 = 1 := by
  rw [rate, ← Real.rpow_mul_natCast (by positivity)]
  norm_num [h.ne']

lemma scale_links {D : Device} {s δ : ℝ} {A : V 3 → Ten ℂ}
    (h : Links D 1 s f A) (hp : 0 < δ) : Links D δ s f (rate δ • A) where
  profile := h.profile.smul _
  law c y z L U full hz agree d hd hd' := by
    rw [smul_smul] at full
    have h' := h.law (c * rate δ) y z L U full hz
      (fun d hd ha => agree d hd (smul_ne_zero (rate_pos hp).ne' ha)) d hd hd'
    rw [one_mul] at h'
    rw [Pi.smul_apply, smul_smul, h', mul_pow]
    linear_combination (d 2 * c ^ 4 * D z (s, skyDrop d)) * rate_spec hp

/-- The working profile family induced by one static beam and scalar modulation. -/
def answer (b : V 3 → Ten ℂ) (a : ℝ × V 3 → ℝ)
    (δ : ℝ) (x : Frame × ℝ × V 3) : Ten ℂ :=
  rate δ • profile b a x.1 (x.2.1 / δ) x.2.2

lemma answer_links [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI]
    [Polar.Radiation] (hb : Spin (static b)) (ha : Window r a)
    {δ : ℝ} (hp : 0 < δ) (hf : Valid f) (t : ℝ) :
    Links (machine 1 (static b) a) δ (t / δ) f (fun d => answer b a δ (f, t, d)) :=
  scale_links (A := profile b a f (t / δ)) (machine_links 1 hb ha (t / δ)
    (profile_good hb ha hf _) (fun _ _ => profile_adjust hf _ _)) hp

lemma answer_support (ha : Window r a) {δ : ℝ} (hp : 0 < δ)
    (t : ℝ) (d : V 3) (hd : rad d = 1) (h : answer b a δ (f, t, d) ≠ 0) :
    |t| ≤ δ ∧ ‖skyDrop d‖ ≤ r := by
  have ne : a (t / δ, d) ≠ 0 := by
    intro e
    apply h
    simp only [answer, profile, e, zero_smul, smul_zero]
  obtain ⟨ht, hr⟩ := ha.patch _ d hd ne
  have ht : |t / δ| ≤ 1 := ht
  rw [abs_div, abs_of_pos hp, div_le_one hp] at ht
  exact ⟨ht, hr⟩

lemma answer_jets {β : Budget} (hb : Spin (static b))
    {a' : Hy (ℝ × V 3 → ℝ)} (ha : Tame β a')
    {δ : Hy ℝ} (hp : Ev (0 < δ)) (hc : δ⁻¹ ≲[β] 1)
    (x : Hy (Frame × ℝ × V 3)) (x₀ : Frame × ℝ × V 3)
    (hx : Near (𝓝 x₀) x) (hf : Valid x₀.1) :
    SmoothJetAt β 1 (answer b a' δ) x := by
  have j : SmoothJetAt β 1 (fun y => y) x :=
    .of_near (.of_forall fun _ => contDiffAt_id) hx
  have rd : SmoothJetAt β 1 (fun y => relay y.1 (b y.2.2)) x := by
    refine .of_near ?_ hx
    let r (y : Frame × ℝ × V 3) := (y.1, b y.2.2)
    have dr : ContDiff ℝ ∞ r := contDiff_fst.prodMk ((pulse_cd hb).comp contDiff_snd.snd)
    filter_upwards [dr.continuous.continuousAt.eventually
      ((relay_omega hf _).eventually (by simp))] with y h
    exact (h.of_le le_top).comp (f := r) (g := fun p => relay p.1 p.2) y dr.contDiffAt
  have qa : SmoothJetAt β 1 (fun y => a' (y.2.1 / δ, y.2.2)) x := by
    have i : SmoothJetAt β 1 (fun y => (y.2.1 / δ, y.2.2)) x := by
      simp only [div_eq_mul_inv]
      jgrow [j, hc]
    exact i.comp_left ⟨ha.jets _, fun _ => ha.cd.mono fun h => h.contDiffAt⟩
  unfold answer profile
  have rb : rate δ ≲[β] 1 := by unfold rate; ugrow [hc, hp]
  jgrow [qa, rd, rb]

/-! ## Two-spot choice -/

open Stab.Laser.Quart.Calc.Pattern

lemma winter : ∃ b, Spin (static b) ∧ ∃ R : ℝ, 0 < R ∧
    ∀ s, Pattern.Small s → 3 * s < R → Ready (fun _ => flat) ray (static b) 1 s := by
  obtain ⟨b, hb, h⟩ := season ray_seed
  obtain ⟨R, hR, hr⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨beamAt b 0, ⟨hb.cd.comp (contDiff_const.prodMk contDiff_snd), fun _ => hb.hel 0⟩,
    R, hR, fun s hs h0 => ⟨zero_lt_one, le_rfl, hs, fun t d hd _ hm => ?_⟩⟩
  have e : dist ((0 : ℝ), d) (0, pole) < R := by
    rw [dist_pole]
    exact max_lt (by simpa) ((norm_le_rad _).trans_lt (hm.trans_lt h0))
  have hu := hr e hd
  exact ⟨hu.eqn, hu.circ, hu.bright⟩

lemma geometry (K R : ℝ) (hR : 0 < R) : ∃ w : ℝ, 0 < w ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    Pattern.Small (w * r) ∧ 3 * (w * r) < R ∧ 3 * (w * r) ≤ r ∧ K * (w * r) ≤ r := by
  let w := min (min (1 / 100) (R / 4)) (1 / (1 + |K|))
  have hp : 0 < w := by dsimp [w]; positivity
  have ⟨⟨h₁, h₂⟩, h₃⟩ : (w ≤ 1 / 100 ∧ w ≤ R / 4) ∧ w ≤ 1 / (1 + |K|) := by
    rw [← le_min_iff, ← le_min_iff]
  rw [le_div_iff₀ (by positivity), mul_comm] at h₃
  have hK : K ≤ 1 + |K| := by linarith only [le_abs_self K]
  refine ⟨w, hp, fun r hr hr' => ?_⟩
  have h := mul_le_of_le_one_right hp.le hr'
  refine ⟨⟨mul_pos hp hr, h.trans h₁⟩, by linarith only [h₂, h, hR], ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left hr.le (by linarith only [h₁])
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left hr.le
      ((mul_le_mul_of_nonneg_right hK hp.le).trans h₃)

def scalar (w r : ℝ) := flashes (-1) 1 (w * r)

structure Fit (b : V 3 → Ten ℂ) (w : ℝ) : Prop where
  beam : Spin (static b)
  small {r : ℝ} : 0 < r → r ≤ 1 → Pattern.Small (w * r)
  shape {r : ℝ} : 0 < r → r ≤ 1 → Window r (scalar w r)
  effect {r : ℝ} : 0 < r → r ≤ 1 →
    Device.Test (machine 1 (static b) (scalar w r)) (-1) Pattern.duty r

lemma fit : ∃ b w, Fit b w := by
  obtain ⟨b, hb, R, hR, ready⟩ := winter
  obtain ⟨K, hK⟩ := Pattern.effect (fun _ => flat) ray hb (show -1 ≤ (0 : ℝ) by norm_num)
  obtain ⟨w, _, spec⟩ := geometry K R hR
  refine ⟨b, w, hb, fun hr hr' => (spec _ hr hr').1, fun hr hr' => ?_, ?_⟩
  · obtain ⟨hs, -, h, -⟩ := spec _ hr hr'
    exact flashes_window _ _ hs h
  intro r hr hr' s y f cy cf jy jf
  obtain ⟨hs, hm, -, le⟩ := spec r hr hr'
  exact (hK 1 (w * r) (ready _ hs hm) s y f cy
    ⟨cy.comp (contDiff_const.prodMk contDiff_id), jy⟩ ⟨cf, jf⟩).trans le

lemma Fit.tame {w : ℝ} (h : Fit b w) {β : Budget} {r' : Hy ℝ}
    (hr : Ev (0 < r' ∧ r' ≤ 1)) (hc : r'⁻¹ ≲[β] 1) : Tame β (scalar w r') :=
  tame_flashes _ (hr.mono fun p => h.small p.1 p.2) (by ugrow [hc]) (by ugrow [])

variable [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation]

lemma Fit.sound {w : ℝ} (h : Fit b w) :
    Sound (fun r => machine 1 (static b) (scalar w r)) Pattern.duty
      (fun r => answer b (scalar w r)) where
  duty_ok := Pattern.duty_ok
  nice hr hr' := nice_machine 1 h.beam hr (h.shape hr hr')
  test := h.effect
  tame hr hc := tame_machine h.beam .rfl (hr.mono fun p => h.shape p.1 p.2)
    (modest_of_tame (h.tame hr hc))
  links hr hr' hp _ hf := answer_links h.beam (h.shape hr hr') hp hf
  support hr hr' hp _ _ := answer_support (h.shape hr hr') hp
  jets hr hp hc := answer_jets h.beam (h.tame hr hc) hp

public theorem make : API := by
  obtain ⟨_, _, h⟩ := fit
  exact API.mk_of_sound h.sound

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Flint.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flint

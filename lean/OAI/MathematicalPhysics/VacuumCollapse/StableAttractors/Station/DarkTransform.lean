module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelStudio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSystem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Routes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelRelay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.PairDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondAirConn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ramp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test

/-!
# Kernel ray transforms of unstable and adjoint solutions ([V] I1,J3,J6)

Both transforms integrate the metric variation along a null ray. Our
definition advances time with unnormalized momentum in Z, so the
transform has homogeneity one. This makes the transport equation and
the eventual local tests especially simple.

Forward transform: integrate `-varH` over the infinite past on an
inlet direction. Transport from the lobby.

Adjoint transform: integrate `varH` from now to a suitable exit. It's
important to also understand this *across* the aligned horizon. We
push the distributional field through a smooth ramp in time. By
transversality each wavefront direction over the integral interior
has nonzero component along time, thus disappears. Contribution
at initial time is horizontal over Z; at terminal time, none.

This file implements transport, regularity, lobby readings, validity;
the local linearity tests are handled separately in DarkTest.

Inputs: especially the route geometry (Routes) and the kernel
facts about both fields and the B,C-readings (e.g. relay, system, studio).

Outputs: validity for Beat on the two ray patches (ForwardSky and exit).
Validity includes transport and Euler equations and horizontality of
wavefronts. Also formulas for the transforms in the lobby; the backward
reading is `wread` away from gap zero (where we show there are no
wavefronts), and in particular is zero on positive gap.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkTransform

set_option autoImplicit false

open scoped Accelerate FastAdditive

open StableAttractors.Extensions

open Kernel Beat ER Veil Weak _root_.Filter Topology Set MeasureTheory

-- Cache finite dimensionality (many weak calculus instances require it)

public local instance (priority := high) : FDReal Z := inferInstance
local instance (priority := high) : FDReal (Z × ℝ) := inferInstance

variable {c : Source.Config} {s : Station c} {z : Z} {R t : ℝ}

/-! ## Calculus on phase space -/

structure Phase (s : Station c) (z : Z) : Prop where
  clear : z.1 ∈ s.clear
  ne : z.2 ≠ 0

abbrev Can (s : Station c) := Z.can s.glass s.clear

lemma source (h : Can s z t) : Phase s z := ⟨h.start, h.ne⟩

lemma target (h : Can s z t) : Phase s (z.atTime s.glass t) :=
  source h.joins.symm.can

lemma time_reg : CAt ⊤ Z.time z := (Z.reg_in z).fst

namespace Phase

variable (h : Phase s z)
include h

lemma temp : TemporalAt ⊤ s.glass z.1 := clear_temporal h.clear

lemma self : Can s z z.time := Z.self (h.temp.of_le le_top) h.ne h.clear

lemma near : ∀ᶠ y in 𝓝 z, Phase s y :=
  (h.self.near_z open_clear).mono fun _ => source

lemma pos : 0 < Ray.radicand (s.glass z.1) 0 z.2 :=
  (Ray.radicand_zero_pos h.temp.temporal).2 h.ne

lemma l_pos : 0 < z.l s.glass 0 := Ray.vel_pos h.temp.temporal h.pos

lemma l_reg : CAt ⊤ (Z.l s.glass) z := by
  have g : CAt ⊤ (fun z : Z => (s.glass z.1, (0 : ℝ), z.2)) z :=
    (h.temp.smooth.comp z contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact (Ray.vel_reg h.temp.temporal h.pos).comp z g

lemma time_lim : Tendsto (z.atTime s.glass) (𝓝 z.time) (𝓝 z) := by
  simpa only [ContinuousAt, Z.atTime_time] using h.self.cont_t

lemma good : Ray.Good s.glass 0 z.time z.phase := by
  rw [Ray.good_null, Z.event_phase]
  exact ⟨h.self.temporalAt, h.ne⟩

lemma base :
    (z.ray s.glass).1 = (z.l s.glass 0)⁻¹ • z.l s.glass := by
  have e := h.good.base
  rw [h.good.tick_eq, Ray.velocity, Z.event_phase] at e
  exact e

end Phase

/-- `varH`, linear in variation -/
def op (s : Station c) (z : Z) : Ten ℝ →L[ℝ] ℝ :=
  let l := z.l s.glass
  LinearMap.toContinuousLinearMap {
    toFun := fun x => -Mat.bil (unpack x) l l / (2 * l 0)
    map_add' := by
      intro x y
      rw [show unpack (x + y) = unpack x + unpack y from rfl, Mat.add_bil]
      ring
    map_smul' := by
      intro a x
      rw [show unpack (a • x) = a • unpack x from rfl, Mat.smul_bil,
        RingHom.id_apply, smul_eq_mul, smul_eq_mul]
      ring }

lemma Phase.op_reg (h : Phase s z) : CAt ⊤ (op s) z := by
  apply smooth_op
  have l := h.l_reg.comp (z, (0 : Ten ℝ)) contDiffAt_fst
  have p : CAt ⊤ (fun a : Z × Ten ℝ => unpack a.2) (z, 0) := by
    unfold CAt unpack; fun_prop
  have a := Mat.smooth_bil.contDiffAt.comp _ (p.prodMk (l.prodMk l))
  exact a.neg.div (contDiffAt_const.mul (contDiffAt_pi.mp l 0))
    (mul_ne_zero (by norm_num) h.l_pos.ne')

def rateAt (s : Station c) (w : TenF) (z : Z) (t : ℝ) : ℝ :=
  varH s.orbit.pull w (z.atTime s.glass t)

lemma rate_reg {w : TenF} (ht : Can s z t)
    (hw : CAt ⊤ w (z.atTime s.glass t).1) : CAt ⊤ (rateAt s w z) t := by
  have g := (ht.reg clear_reg).comp t
    ((contDiffAt_const (c := z)).prodMk contDiffAt_id)
  exact ((target ht).op_reg.comp t g).clm_apply (hw.comp t g.fst)

lemma l_stretch {r : ℝ} (hr : 0 < r) :
    (z.stretch r).l s.glass = r • z.l s.glass := by
  simpa only [mul_zero] using! Ray.vel_dil (s.glass z.1) 0 hr.le z.2

lemma varH_stretch (w : TenF) {r : ℝ} (hr : 0 < r) :
    varH s.orbit.pull w (z.stretch r) = r * varH s.orbit.pull w z := by
  simp only [varH, Z.fst_stretch, show tensor s.orbit.pull = s.glass from rfl, l_stretch hr,
    Mat.bil_smul_left, Mat.bil_smul_right, Pi.smul_apply, smul_eq_mul]
  field_simp

lemma rate_stretch (w : TenF) (ht : Can s z t) {r : ℝ} (hr : 0 < r) :
    rateAt s w (z.stretch r) t = r * rateAt s w z t := by
  rw [rateAt, ht.time_stretch hr, varH_stretch w hr]; rfl

lemma one_stretch : z.stretch 1 = z := Prod.ext rfl (one_smul ℝ _)

lemma stretch_deriv : HasDerivAt (fun r => z.stretch r) (0, z.2) 1 := by
  simpa only [one_smul] using! (hasDerivAt_const (1 : ℝ) z.1).prodMk
    ((hasDerivAt_id (1 : ℝ)).smul_const z.2)

lemma euler_deriv {y : Z → ℝ} (hy : CAt ⊤ y z) :
    HasDerivAt (fun r => y (z.stretch r)) (Beat.euler y z) 1 := by
  exact (hy.differentiableAt (by simp)).along_path stretch_deriv one_stretch

lemma Phase.D_deriv (h : Phase s z) {y : Z → ℝ} (hy : CAt ⊤ y z) :
    HasDerivAt (fun t => y (z.atTime s.glass t)) (D s.orbit.pull y z) z.time := by
  have e := h.self.hasDerivAt
  rw [Z.atTime_time] at e
  exact (hy.differentiableAt (by simp)).along_path e Z.atTime_time

lemma rate_ray {t' : ℝ} (w : TenF) (ht : Can s z t) (ht' : Can s z t') :
    rateAt s w (z.atTime s.glass t) t' = rateAt s w z t' := by
  have e := (ht.joins.symm.trans ht'.joins).lands
  rw [Z.time_atTime] at e
  rw [rateAt, e]; rfl

lemma rate_linear {E : Type} [AddCommGroup E] [Module ℝ E]
    {w : E → TenF} {D : Set ℝ} (m : MeasurableSet D)
    (lin : ∀ u ∈ D, IsLinearMap ℝ (fun b => w b (z.atTime s.glass u).1))
    (integ : ∀ b, IntegrableOn (rateAt s (w b) z) D) :
    IsLinearMap ℝ (fun b => ∫ t in D, rateAt s (w b) z t) := by
  have L (t) (ht : t ∈ D) : IsLinearMap ℝ (fun b => rateAt s (w b) z t) :=
    ((op s _).toLinearMap.comp (lin t ht).mk').isLinear
  constructor
  · intro a b
    rw [← integral_add (integ a) (integ b)]
    exact setIntegral_congr_fun m (fun t ht => (L t ht).map_add a b)
  · intro r b
    rw [← integral_smul]
    exact setIntegral_congr_fun m (fun t ht => (L t ht).map_smul r b)

/-! ### Matching kernel and phase conventions

At unit momentum in sky coordinates, port `q` is *minus* the future
phase covector, and port `l` is exactly phase raised velocity. -/

lemma Phase.sky_pos (h : Phase s z) : 0 < len (z.sky s.glass).2 :=
  len_pos.mpr (Z.sky_ne h.temp.temporal h.ne)

lemma sky_curve (ht : Can s z t) :
    (Z.ofPort s.glass (z.sky s.glass).unit).atTime s.glass t =
      (z.atTime s.glass t).stretch (len (z.sky s.glass).2)⁻¹ := by
  rw [Z.ofPort_unit_sky (source ht).temp.temporal]
  exact ht.time_stretch (inv_pos.mpr (source ht).sky_pos)

lemma hit_eq (ht : Can s z t) :
    (z.sky s.glass).hit s.glass t = (z.atTime s.glass t).1 :=
  congrArg Prod.fst (sky_curve ht)

lemma l_port (p : Port) :
    p.l s.glass t = ((Z.ofPort s.glass p.unit).atTime s.glass t).l s.glass := by
  rw [Port.l, Port.q, Sky.q, Mat.mv_neg, neg_neg]; rfl

lemma l_eq (ht : Can s z t) :
    (z.sky s.glass).l s.glass t =
      (len (z.sky s.glass).2)⁻¹ • (z.atTime s.glass t).l s.glass := by
  rw [l_port, sky_curve ht, l_stretch (inv_pos.mpr (source ht).sky_pos)]

lemma rate_port (p : Port) (w : TenF) :
    rate s.glass w p t = rateAt s w (Z.ofPort s.glass p.unit) t := by
  rw [rate, l_port]; rfl

lemma rate_eq (w : TenF) (ht : Can s z t) :
    rateAt s w z t = len (z.sky s.glass).2 * rate s.glass w (z.sky s.glass) t := by
  have h := source ht
  rw [rate_port, Z.ofPort_unit_sky h.temp.temporal,
    rate_stretch w ht (inv_pos.mpr h.sky_pos), mul_inv_cancel_left₀ h.sky_pos.ne']

lemma can_of_exit (h : s.Exit (z.sky s.glass) t) : Can s z t := by
  have e : (Z.ofPort s.glass (z.sky s.glass).unit).can s.glass s.clear t := h.2.2.1
  have g : Temporal (s.glass z.1) := e.temporalAt.temporal
  rwa [Z.ofPort_unit_sky g, Z.stretch_can (inv_pos.mpr (len_pos.mpr h.1))] at e

/-! ## Microlocal segment lemma

Given `Segment` near z (in particular, WF of the field transverse
to the rays, absent at the final point), `Segment.regular` produces
weak validity of the `tail` integral, `Segment.front` bounds its WF.

Change variables with a smooth ramp from now to a terminal time
`T` varying smoothly with starting phase z. We pull back along
`visit`, the spacetime event at each point along this ramp. We apply
`lens` there to the field for scalar readings, then push out the ramp
variable. See `survivor` for the key geometric calculation. -/

def tail (s : Station c) (T : Z → ℝ) (w : TenF) (z : Z) : ℝ :=
  ∫ t in Icc z.time (T z), rateAt s w z t

/-- Hypotheses for microlocal pull/push along a segment. -/
structure Segment (s : Station c) (T : Z → ℝ) (w : 𝒲 TenF) (z : Z) : Prop where
  reg : CAt ⊤ T z
  lt : z.time < T z
  endCan : Can s z (T z)
  valid {t : ℝ} : t ∈ Icc z.time (T z) → WAt w (z.atTime s.glass t).1
  transverse {t : ℝ} : t ∈ Icc z.time (T z) →
    ∀ ξ, WF w (z.atTime s.glass t).1 ξ →
      t ≠ T z ∧ ξ ⬝ᵥ (z.atTime s.glass t).l s.glass ≠ 0

namespace Segment
open Beat.Extensions

open Kernel.Ramp

def stop (s : Station c) (T : Z → ℝ) (a : Z × ℝ) :=
  a.1.atTime s.glass (ramp a.1.time (T a.1) a.2)

def visit (s : Station c) (T : Z → ℝ) (a : Z × ℝ) :=
  (stop s T a).1

def lens (s : Station c) (T : Z → ℝ) (a : Z × ℝ) :=
  bump a.2 • (T a.1 - a.1.time) • op s (stop s T a)

def sample (s : Station c) (T : Z → ℝ) (w : TenF) (a : Z × ℝ) :=
  lens s T a (w (visit s T a))

variable {T : Z → ℝ} {u : ℝ}

lemma sweep (w : TenF) (h : z.time < T z) :
    ∫ u, sample s T w (z, u) = tail s T w z :=
  (ramp_subst h (rateAt s w z)).symm

lemma sample_support (w : TenF) (hnz : sample s T w (z, u) ≠ 0) :
    u ∈ Icc (0 : ℝ) 1 := by
  exact bump_test.mem fun e => hnz (by simp [sample, lens, e])

variable {w : 𝒲 TenF} (h : Segment s T w z)
include h

lemma can (ht : t ∈ Icc z.time (T z)) : Can s z t :=
  h.endCan.mono (Icc_subset_uIcc ht)

lemma mem : ramp z.time (T z) u ∈ Icc z.time (T z) := ramp_mem h.lt u

lemma stop_reg : CAt ⊤ (stop s T) (z, u) := by
  have g := ramp_comp (time_reg.comp (z, u) contDiffAt_fst)
    (h.reg.comp (z, u) contDiffAt_fst) contDiffAt_snd
  exact ((h.can h.mem).reg clear_reg).comp (z, u) (contDiffAt_fst.prodMk g)

lemma visit_reg : CAt ⊤ (visit s T) (z, u) :=
  h.stop_reg.fst

lemma lens_reg : CAt ⊤ (lens s T) (z, u) := by
  have b := bump_test.smooth.contDiffAt.comp (z, u) contDiffAt_snd
  have e := (h.reg.comp (z, u) contDiffAt_fst).sub (time_reg.comp (z, u) contDiffAt_fst)
  exact b.smul (e.smul ((target (h.can (h.mem (u := u)))).op_reg.bafter h.stop_reg rfl))

lemma reg_time [Tick] (ht : t ∈ Icc z.time (T z)) : CAt ⊤ (rateAt s w z) t :=
  rate_reg (h.can ht) (h.valid ht).smooth

lemma cont [Tick] : ContinuousOn (rateAt s w z) (Icc z.time (T z)) :=
  fun _ ht => (h.reg_time ht).continuousAt.continuousWithinAt

lemma vertical :
    fderiv ℝ (visit s T) (z, u) (0, 1) =
      (bump u * (T z - z.time)) • ((stop s T (z, u)).ray s.glass).1 := by
  have d := (h.visit_reg (u := u)).differentiableAt (by simp) |>.along_right
  have dt := (h.can (h.mem (u := u))).hasDerivAt.fst_val
  have e := dt.scomp u (rampderiv _ _ _)
  exact d.unique e

omit h in
lemma start (hu : u ≤ 0) : visit s T (z, u) = z.1 := by
  rw [visit, stop, ramp_lo hu, Z.atTime_time]

lemma horizontal (hu : u ≤ 0) (b : Z) :
    fderiv ℝ (visit s T) (z, u) (b, 0) = b.1 := by
  have d := (h.visit_reg.differentiableAt (by simp)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const u z))
  have e0 : (visit s T ∘ (fun z : Z => (id z, u))) = ⇑(ContinuousLinearMap.fst ℝ _ _) :=
    funext fun _ => start hu
  rw [e0] at d
  have e := d.unique (ContinuousLinearMap.hasFDerivAt _)
  exact DFunLike.congr_fun e b

/-- Cotangent directions which can survive the pushforward must
already come from the starting point, horizontally. -/
lemma survivor {ξ : Pt} {η : Z} (hf : WF w (visit s T (z, u)) ξ)
    (eq : (η, 0) = Axes.tr (fderiv ℝ (visit s T) (z, u)) ξ) :
    WF w z.1 ξ ∧ η = (ξ, 0) := by
  obtain ⟨hend, htr⟩ := h.transverse h.mem ξ hf
  have hu : u ≤ 0 := by
    by_contra! hp
    have hu1 : u < 1 := lt_of_not_ge fun he => hend (ramp_hi he)
    have hw := mul_pos (bump_pos ⟨hp, hu1⟩) (sub_pos.mpr h.lt)
    have he : Phase s (stop s T (z, u)) := target (h.can h.mem)
    have d := congrArg (fun x => Axes.dot x (0, 1)) eq
    rw [Axes.dot_prod, Axes.dot_zero, Axes.zero_dot, add_zero,
      Axes.tr_dot, h.vertical, he.base, Axes.dot_smul, Axes.dot_smul, Axes.dot_pi] at d
    exact (mul_ne_zero hw.ne' (mul_ne_zero (inv_ne_zero he.l_pos.ne') htr)) d.symm
  rw [start hu] at hf
  refine ⟨hf, Axes.dot_ext fun b => ?_⟩
  have d := congrArg (fun x => Axes.dot x (b, 0)) eq
  rw [Axes.dot_prod, Axes.zero_dot, add_zero, Axes.tr_dot, h.horizontal hu] at d
  rw [d, Axes.dot_prod, Axes.zero_dot, add_zero]

lemma tr_ne (ξ : Pt) (hf : WF w (visit s T (z, u)) ξ) :
    Axes.tr (fderiv ℝ (visit s T) (z, u)) ξ ≠ 0 := by
  intro eq
  have e := (h.survivor (η := 0) hf eq.symm).2
  exact hf.ne_zero (congrArg Prod.fst e.symm)

omit h
variable (patch : ∀ᶠ y in 𝓝 z, Segment s T w y)
include patch

lemma visit_near : ∀ᶠ a in 𝓝 (z, u), CAt ⊤ (visit s T) a :=
  (continuousAt_fst.eventually patch).mono fun _ ha => ha.visit_reg

lemma lens_near : ∀ᶠ a in 𝓝 (z, u), CAt ⊤ (lens s T) a :=
  (continuousAt_fst.eventually patch).mono fun _ ha => ha.lens_reg

lemma pull_valid : WAt (fun a => w (visit s T a)) (z, u) := by
  have h := patch.self_of_nhds
  exact WAt.pull (h.valid h.mem) (visit_near patch) h.tr_ne

lemma sample_valid : WAt (sample s T w) (z, u) :=
  (pull_valid patch).op (lens_near patch)

lemma sample_front {η : Z} (hf : WF (sample s T w) (z, u) (η, 0)) :
    ∃ ξ, WF w z.1 ξ ∧ η = (ξ, 0) := by
  have g : WF (fun a => w (visit s T a)) (z, u) (η, 0) :=
    Front.of_op (B := fun a => lens s T a.2) hf (pull_valid patch).dummy
      ((continuousAt_snd.eventually (lens_near patch)).mono
        (fun _ hg => hg.comp _ contDiffAt_snd))
  have h := patch.self_of_nhds
  obtain ⟨ξ, b, e⟩ := g.of_pull (h.valid h.mem) (visit_near patch) h.tr_ne
  exact ⟨ξ, h.survivor b e⟩

lemma push_valid : WAt (fun y => ∫ u, sample s T w (y, u)) z :=
  wAt_integral (fun _ _ => sample_valid patch) isCompact_Icc
    (Eventually.of_forall fun _ _ _ => sample_support w)

lemma regular : WAt (tail s T w) z :=
  (push_valid patch).congr (patch.mono fun _ hy _ => sweep _ hy.lt)

lemma front {η : Z} (hf : WF (tail s T w) z η) :
    ∃ ξ, WF w z.1 ξ ∧ η = (ξ, 0) := by
  have g : WF (fun y => ∫ u, sample s T w (y, u)) z η := by
    refine (front_congr (push_valid patch).dummy ?_).mpr hf
    filter_upwards [continuousAt_snd.eventually patch] with a ha
    exact fun _ _ => sweep _ ha.lt
  obtain ⟨u, _, hu⟩ := Front.of_integral (u := dummy (sample s T w)) g
    (fun _ _ => (sample_valid patch).dummy) isCompact_Icc
    (Eventually.of_forall fun _ _ _ _ => sample_support w)
  exact sample_front patch hu

end Segment

/-! ## Transport and Euler identity

Along the ray field or in the radial momentum direction, variation
of endpoint contributes nothing provided the rate is zero there. -/

lemma rate_move {t' : ℝ} (w : TenF) (ht : Can s z t)
    (h : Can s (z.atTime s.glass t) t') :
    rateAt s w (z.atTime s.glass t) t' = rateAt s w z t' := by
  have b := (ht.joins.trans h.joins).can
  rw [Z.time_atTime] at b
  exact rate_ray w ht b

lemma meas_cd {f : ℝ → ℝ} (ht : CAt ⊤ f t) : StronglyMeasurableAtFilter f (𝓝 t) volume := by
  obtain ⟨_, hm, h⟩ := ht.contDiffOn (m := 0) (by simp) (by simp)
  exact (h.continuousOn.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior _
    (mem_interior_iff_mem_nhds.mpr hm)

namespace Segment

variable {T : Z → ℝ} {w : 𝒲 TenF} [Tick]

lemma endpoint (h : Segment s T w z)
    {a b : ℝ → ℝ} {a' b' : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (ea : a t = z.time) (eb : b t = T z) (hz : b' * rateAt s w z (T z) = 0) :
    HasDerivAt (fun u => ∫ r in Icc (a u) (b u), rateAt s w z r)
      (-(a' * varH s.orbit.pull w z)) t := by
  have m := h.lt.le
  have ga := h.reg_time (left_mem_Icc.mpr m)
  have gb := h.reg_time (right_mem_Icc.mpr m)
  have i := intervalIntegral.integral_hasFDerivAt
    (h.cont.intervalIntegrable_of_Icc m) (meas_cd ga) (meas_cd gb)
    ga.continuousAt gb.continuousAt
  rw [show (z.time, T z) = (a t, b t) by rw [ea, eb]] at i
  have d := i.comp_hasDerivAt t (ha.prodMk hb :)
  change HasDerivAt (fun u => ∫ r in a u..b u, rateAt s w z r)
    (b' * rateAt s w z (T z) - a' * rateAt s w z z.time) t at d
  rw [hz, zero_sub, rateAt, Z.atTime_time] at d
  apply d.congr_of_eventuallyEq
  have lt : a t < b t := by rw [ea, eb]; exact h.lt
  filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt lt] with u hu
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu.le]

lemma along_ray (patch : ∀ᶠ y in 𝓝 z, Segment s T w y)
    (hz : D s.orbit.pull T z * rateAt s w z (T z) = 0) :
    HasDerivAt (fun t => tail s T w (z.atTime s.glass t))
      (-varH s.orbit.pull w z) z.time := by
  have h := patch.self_of_nhds
  have p := source h.endCan
  have d := h.endpoint (hasDerivAt_id _) (p.D_deriv h.reg) rfl (by rw [Z.atTime_time]) hz
  rw [one_mul] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [p.time_lim.eventually patch, p.self.near_t open_clear] with t hy ht
  rw [tail, Z.time_atTime]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => rate_move w ht (hy.can ?_)
  rwa [Z.time_atTime]

lemma radial (patch : ∀ᶠ y in 𝓝 z, Segment s T w y)
    (hz : rateAt s w z (T z) = 0) :
    Beat.euler (tail s T w) z = tail s T w z := by
  have h := patch.self_of_nhds
  have d := h.endpoint (hasDerivAt_const _ z.time) (euler_deriv h.reg)
    rfl (by rw [one_stretch]) (by rw [hz, mul_zero])
  rw [zero_mul, neg_zero] at d
  have a := (hasDerivAt_id (1 : ℝ)).mul d
  simp only [one_stretch, one_mul, mul_zero, add_zero] at a
  apply (euler_deriv (regular patch).smooth).unique
  apply a.congr_of_eventuallyEq
  have l : Tendsto (fun r => z.stretch r) (𝓝 1) (𝓝 z) := by
    simpa only [ContinuousAt, one_stretch] using (stretch_deriv (z := z)).continuousAt
  filter_upwards [l.eventually patch, lt_mem_nhds zero_lt_one] with r hy hr
  rw [tail, Z.time_stretch, Pi.mul_apply, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun _ ht =>
    rate_stretch w ((Z.stretch_can hr).mp (hy.can ht)) hr

end Segment

/-! To deduce weak validity of both equations, it suffices here to verify
representative-level equality, near z for all sufficiently late representatives.
This lets us ignore the terminal endpoint contribution (`term`). -/

lemma is_valid {w : 𝒲 TenF} {y : 𝒲 (Z → ℝ)}
    (hz : Phase s z)
    (hw : WAt w z.1)
    (hy : WAt y z)
    (front : ∀ ξ, WF y z ξ → ξ.2 = 0)
    (eqn : ∀ᶠ a in 𝓝 z ×ˢ atTop,
      D s.orbit.pull (Weak.seq y a.2) a.1 = -varH s.orbit.pull (Weak.seq w a.2) a.1 ∧
      Beat.euler (Weak.seq y a.2) a.1 = Weak.seq y a.2 a.1) :
    Dark.Valid ⟨s.orbit.pull, w, y⟩ z where
  temporal := (open_clear.eventually_mem hz.clear).mono fun _ => clear_temporal
  nonzero := hz.ne
  field := hw
  transform := hy
  horizontal := front
  eqn := by
    have r : WAt (varH s.orbit.pull w) z :=
      ((wAt_fst z).mpr hw).op (hz.near.mono fun _ h => h.op_reg)
    refine Weak.wEq_of_late ?_ r.neg (eqn.mono fun _ h => h.1)
    filter_upwards [hz.near, hy.near] with a ha h
    intro i
    exact (h.smooth.fderiv_right (by simp)).clm_apply (Z.reg_ray ha.temp ha.ne)
  homogeneous := by
    refine Weak.wEq_of_late ?_ hy (eqn.mono fun _ h => h.2)
    filter_upwards [hy.near] with a h
    intro i
    exact (h.smooth.fderiv_right (by simp)).clm_apply
      (contDiffAt_const.prodMk contDiffAt_snd)

lemma fixed_front {E ι V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
    [Axes E ι] [Fintype ι] [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
    {f : E → V} {x : E} (h : WAt f x) (ξ) : ¬WF f x ξ := by
  let : Tick := ⟨0⟩
  refine (wf_empty_iff h).mpr
    ⟨{y | WAt f y}, h.near, fun _ _ hy => (show WAt f _ from hy).smooth, ?_⟩ ξ
  intro S hc hm w
  have c : ContinuousOn (pds w f) S := fun _ hy =>
    ((show WAt f _ from hm hy).pds w).smooth.continuousAt.continuousWithinAt
  obtain ⟨C, b⟩ := hc.exists_bound_of_continuousOn c
  exact ⟨C, fun _ => b⟩

variable [c.Ready] (hs : s.Good) (hl : s.Lobby R)

/-! ## Forward transform

For unstable mode b. Smoothness from lobby (target) smoothness by
decomposition into that reading plus a smooth tail integral.
The ray can also be followed back from there to the infinite past,
with integrability used in `decompose`. -/

section Forward

def atLobby (s : Station c) (b : s.U) (z : Z) : ℝ :=
  -(len (z.sky s.glass).2 * s.C (z.sky s.glass) b)

variable (b : s.U)
include hs hl

lemma unstable_valid {x} (hx : x ∈ inside s) :
    WAt (s.unstableField b) x :=
  wAt_fixed <| (hs.airGap_open.eventually_mem hx).mono (hs.studio hl |>.unstable_smooth b)

lemma pass_inside {T} (hp : Pass s R .forward z T) (ht : t ≤ T) :
    (z.atTime s.glass t).1 ∈ inside s := by
  have e := hp.join_before hs hl covers_clear ht
  have f := hp.launch.flying hs hl
  apply (f.lt hs (e.subset clear_tube)).mpr
  refine lt_of_le_of_lt ?_ (f.gt hs)
  rw [Z.time_atTime, Z.time_atTime]
  exact ht

lemma pass_segment {T} (hp : Pass s R .forward z T) :
    Segment s (fun _ => T) (s.unstableField b) z := by
  have valid {t} (ht : t ∈ Icc z.time T) : WAt (s.unstableField b) (z.atTime s.glass t).1 := by
    exact unstable_valid hs hl b (pass_inside hs hl hp ht.2)
  exact ⟨contDiffAt_const, hp.1, hp.can, valid,
    fun ht ξ hf => (fixed_front (valid ht) ξ hf).elim⟩

lemma lobby_reg (hz : Phase s z) (hi : s.Inlet R (z.sky s.glass)) :
    CAt ⊤ (atLobby s b) z := by
  have p := Z.sky_reg hz.temp
  have c := ((hs.system hl).C_smooth hi).comp z p
  exact (((contDiffAt_len hi.ne).comp z p.snd).mul (c.clm_apply contDiffAt_const)).neg

lemma decompose {T} (ht : z.time ≤ T)
    (ha : ∀ u, u ≤ T → Can s z u)
    (hi : s.Inlet R ((z.atTime s.glass T).sky s.glass)) :
    s.incoming (s.unstableField b) z =
      atLobby s b (z.atTime s.glass T) +
      tail s (fun _ => T) (s.unstableField b) z := by
  let p := (z.atTime s.glass T).sky s.glass
  have e : p.time = T := Z.time_atTime (z := z) (G := s.glass)
  let F := rateAt s (s.unstableField b) z
  have eq : EqOn F (fun t => len p.2 * rate s.glass (s.unstableField b) p t) (Iic T) := by
    intro t hm
    have a := ha T le_rfl
    have g := (a.joins.symm.trans (ha t hm).joins).can
    rw [Z.time_atTime] at g
    exact (rate_ray _ a (ha t hm)).symm.trans (rate_eq _ g)
  have hf : IntegrableOn F (Iic T) := by
    have h : IntegrableOn (rate s.glass (s.unstableField b) p) (Iic T) := by
      rw [← e]
      exact (hs.studio hl).integrable b hi
    exact (h.const_mul _).congr ((ae_restrict_mem measurableSet_Iic).mono fun _ hx => eq.symm hx)
  have i := setIntegral_congr_fun measurableSet_Iic eq (μ := volume)
  rw [integral_const_mul] at i
  rw [incoming, integral_neg, atLobby, tail, integral_Icc_eq_integral_Ioc]
  change -(∫ t in Iic z.time, F t) = -(len p.2 * s.C p b) + ∫ t in Ioc z.time T, F t
  have c : s.C p b = ∫ t in Iic p.time, rate s.glass (s.unstableField b) p t :=
    (hs.system hl).C_apply hi b
  rw [c, e, ← i, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_Iic_sub_Iic (hf.mono_set (Iic_subset_Iic.mpr ht)) hf]
  ring

lemma formula {T} (hp : Pass s R .forward z T)
    (hi : s.Inlet R ((z.atTime s.glass T).sky s.glass)) :
    ∀ᶠ y in 𝓝 z, s.incoming (s.unstableField b) y =
      atLobby s b (y.atTime s.glass T) +
      tail s (fun _ => T) (s.unstableField b) y := by
  filter_upwards [hp.near, hp.fair_near hs ((hp.fair_iff hs hl).mpr hi)] with y p f
  exact decompose hs hl b (le_of_lt p.1) (fun _ => p.can_before hs hl covers_clear)
    ((p.fair_iff hs hl).mp f)

public lemma lobby_in (hz : Launch R z) (hi : s.Inlet R (z.sky s.glass)) :
    s.incoming (s.unstableField b) z =
      -(len (z.sky s.glass).2 * s.C (z.sky s.glass) b) := by
  obtain ⟨T, p, _⟩ := (hz.forward_iff hs hl).mpr hi
  have d := decompose hs hl b (z := z) le_rfl
    (fun t ht => p.can_before hs hl covers_clear (ht.trans (le_of_lt p.1)))
    (by rwa [Z.atTime_time])
  rw [Z.atTime_time, tail, integral_Icc_eq_integral_Ioc, Ioc_self,
    setIntegral_empty, add_zero] at d
  exact d

public lemma forward_smooth (hz : ForwardSky s R z) :
    CAt ⊤ (s.incoming (s.unstableField b)) z := by
  let : Tick := ⟨0⟩
  obtain ⟨T, p, hi⟩ := hz
  have reg := Segment.regular (p.near.mono fun _ => pass_segment hs hl b)
  have g := (p.can.reg clear_reg).comp z
    (contDiffAt_id.prodMk (contDiffAt_const (c := T)))
  have r := (lobby_reg hs hl b (target p.can) hi).comp z g
  exact (r.add reg.smooth).congr_of_eventuallyEq (formula hs hl b p hi)

lemma forward_ray (hz : ForwardSky s R z) :
    D s.orbit.pull (s.incoming (s.unstableField b)) z =
      -varH s.orbit.pull (s.unstableField b) z := by
  let : Tick := ⟨0⟩
  have r := forward_smooth hs hl b hz
  obtain ⟨T, p, hi⟩ := hz
  have a := source p.can
  apply (a.D_deriv r).unique
  have d := Segment.along_ray (p.near.mono fun _ => pass_segment hs hl b) (by simp [D])
  apply (d.const_add (atLobby s b (z.atTime s.glass T))).congr_of_eventuallyEq
  filter_upwards [a.time_lim.eventually (formula hs hl b p hi),
    a.self.near_t open_clear] with t e h
  have l := (h.joins.symm.trans p.can.joins).lands
  rw [Z.time_atTime] at l
  rw [e, l]

lemma forward_radial (hz : ForwardSky s R z) :
    Beat.euler (s.incoming (s.unstableField b)) z = s.incoming (s.unstableField b) z := by
  apply (euler_deriv (forward_smooth hs hl b hz)).unique
  have d := (hasDerivAt_id (1 : ℝ)).mul_const (s.incoming (s.unstableField b) z)
  rw [one_mul] at d
  apply d.congr_of_eventuallyEq
  obtain ⟨_, p, _⟩ := hz
  filter_upwards [lt_mem_nhds zero_lt_one] with r hr
  rw [incoming, incoming, Z.time_stretch, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
  rw [mul_neg]
  exact congrArg Neg.neg (rate_stretch _
    (p.can_before hs hl covers_clear ((mem_Iic.mp ht).trans (le_of_lt p.1))) hr)

public lemma forward_valid (hz : ForwardSky s R z) :
    (s.forward b).Valid z := by
  have n := hz.near hs hl
  have r := wAt_fixed (n.mono fun _ => forward_smooth hs hl b)
  refine is_valid (source hz.choose_spec.1.can)
    (unstable_valid hs hl b (hz.inside hs hl)) r
    (fun ξ h => (fixed_front r ξ h).elim) ?_
  exact (tendsto_fst.eventually n).mono fun _ hy =>
    ⟨forward_ray hs hl b hy, forward_radial hs hl b hy⟩

public lemma incoming_linear (hz : ForwardSky s R z) :
    IsLinearMap ℝ (fun b => s.incoming (s.unstableField b) z) := by
  let : Tick := ⟨0⟩
  obtain ⟨T, p, hi⟩ := hz
  have g : IsLinearMap ℝ (fun b => tail s (fun _ => T) (s.unstableField b) z) :=
    rate_linear measurableSet_Icc
      (fun _ ht => (hs.studio hl).unstable_linear (pass_inside hs hl p ht.2))
      (fun b => (pass_segment hs hl b p).cont.integrableOn_Icc)
  let q := (z.atTime s.glass T).sky s.glass
  let L := -(len q.2 • (s.C q).toLinearMap) + g.mk'
  have e : (fun b => s.incoming (s.unstableField b) z) = ⇑L :=
    funext fun b => (formula hs hl b p hi).self_of_nhds
  rw [e]
  exact L.isLinear

end Forward

/-! ## Adjoint transform

Use as variable endpoint the station's `finish` time on the sky.
For an away ray (one admitting an exit), this gives an exit, hence
in particular a point where the field vanishes. Thus one can ignore
the endpoint term in both equations. -/

def endTime (s : Station c) (z : Z) := s.finish (z.sky s.glass)

section Backward

variable (v : s.U →L[ℝ] ℝ)

omit [c.Ready] in
lemma phase_away (h : Away s s.clear z) : Phase s z :=
  source h.choose_spec.2.1

include hs hl

lemma exit (h : Away s s.clear z) : s.Exit (z.sky s.glass) (endTime s z) :=
  ((hs.studio hl).finish (exit_sky_iff.mpr h)).1

lemma end_pos (h : Away s s.clear z) :
    0 < hgap s (z.atTime s.glass (endTime s z)).1 := by
  have e := exit hs hl h
  rw [← hit_eq (can_of_exit e)]
  exact e.2.2.2

lemma front_ray (h : Away s s.clear z) (ht : t ∈ Icc z.time (endTime s z)) (ξ)
    (hf : WF (s.adjointField v) (z.atTime s.glass t).1 ξ) :
    hgap s (z.atTime s.glass t).1 = 0 ∧ ξ ⬝ᵥ (z.atTime s.glass t).l s.glass ≠ 0 := by
  have e := exit hs hl h
  have a := (can_of_exit e).mono (Icc_subset_uIcc ht)
  have b := (hs.studio hl).front v e t ht ξ
  rw [hit_eq a, l_eq a, dotProduct_smul] at b
  exact ⟨(b hf).1, right_ne_zero_of_smul (b hf).2⟩

lemma outgoing_segment (h : Away s s.clear z) :
    Segment s (endTime s) (s.adjointField v) z := by
  have e := exit hs hl h
  have c := can_of_exit e
  have r := ((hs.studio hl).finish (exit_sky_iff.mpr h)).2
  refine ⟨r.comp z (Z.sky_reg (source c).temp), e.2.1, c, ?_, ?_⟩
  · exact fun ht => hs.adjoints.valid v _ (c.mono (Icc_subset_uIcc ht)).mem
  · intro t ht ξ hf
    have a := front_ray hs hl v h ht ξ hf
    exact ⟨by rintro rfl; exact (end_pos hs hl h).ne' a.1, a.2⟩

lemma segments (h : Away s s.clear z) :
    ∀ᶠ y in 𝓝 z, Segment s (endTime s) (s.adjointField v) y :=
  (h.near hs open_clear).mono fun _ => outgoing_segment hs hl v

lemma term (h : Away s s.clear z) :
    ∀ᶠ a in 𝓝 z ×ˢ atTop,
      rateAt s (Weak.seq (s.adjointField v) a.2) a.1 (endTime s a.1) = 0 := by
  have p := outgoing_segment hs hl v h
  have r := (p.endCan.cont.tendsto.comp (continuousAt_id.prodMk_nhds p.reg.continuousAt)).fst_nhds
  have e := (hs.studio hl).zero v p.endCan.mem (end_pos hs hl h)
  filter_upwards [(r.prodMap tendsto_id).eventually e] with a ha
  let y := a.1.atTime s.glass (endTime s a.1)
  change Weak.seq (s.adjointField v) a.2 y.1 = 0 at ha
  change op s y (Weak.seq (s.adjointField v) a.2 y.1) = _
  rw [ha, map_zero]

public lemma backward_valid (hz : ∃ t, s.Exit (z.sky s.glass) t) :
    (s.backward v).Valid z := by
  have h := exit_sky_iff.mp hz
  have n := segments hs hl v h
  have r := Segment.regular n
  refine is_valid (phase_away h) (hs.adjoints.valid v _ (phase_away h).clear) r ?_ ?_
  · intro ξ hf
    obtain ⟨_, _, rfl⟩ := Segment.front n hf
    rfl
  · filter_upwards [term hs hl v h, tendsto_fst.eventually n.eventually_nhds]
      with a h0 ha
    let : Tick := ⟨a.2⟩
    have d := (source ha.self_of_nhds.endCan).D_deriv (Segment.regular ha).smooth
    exact ⟨d.unique (Segment.along_ray ha (by exact mul_eq_zero_of_right _ h0)),
      Segment.radial ha h0⟩

public lemma backward_flat (h : Away s s.clear z) (hz : hgap s z.1 ≠ 0) (ξ) :
    ¬WF (s.backward v).y z ξ := by
  intro hf
  have n := segments hs hl v h
  obtain ⟨η, w, _⟩ := Segment.front n hf
  have g := front_ray hs hl v h (left_mem_Icc.mpr n.self_of_nhds.lt.le) η
  rw [Z.atTime_time] at g
  exact hz (g w).1

public lemma backward_read (h : Away s s.clear z) (hz : hgap s z.1 ≠ 0) :
    WEq (s.backward v).y (wread (s.backward v).y) z :=
  (backward_valid hs hl v (exit_sky_iff.mpr h)).transform.eq_wread
    (backward_flat hs hl v h hz)

public lemma backward_linear [Tick] (h : Away s s.clear z) :
    IsLinearMap ℝ (fun a => (s.backward a).y z) :=
  have c := can_of_exit (exit hs hl h)
  rate_linear measurableSet_Icc
    (fun _ ht => hs.adjoints.linear (c.mono (Icc_subset_uIcc ht)).mem)
    (fun a => (outgoing_segment hs hl a h).cont.integrableOn_Icc)

/-! Positive gap propagates to the future: otherwise perturb
the endpoint into negative gap and propagate to the past.
Thus from positive gap to exit the integrand even vanishes
(for sufficiently late representatives). -/

omit hl in
lemma positive (hz : 0 < hgap s z.1) (ht : z.time ≤ t) (h : Can s z t) :
    0 < hgap s (z.atTime s.glass t).1 := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [Z.atTime_time]
  let y := z.atTime s.glass t
  have g := h.joins.symm
  have near : ∀ᶠ a in 𝓝 y, ¬s.airGap a.1 < 0 := by
    have e : 0 < s.airGap (y.atTime s.glass z.time).1 := g.lands.symm ▸ hz
    have lt : z.time < y.time := by rwa [show y.time = t from Z.time_atTime]
    filter_upwards [g.can.near_z open_clear,
      g.can.cont_z.fst.eventually (hs.airGap_outer_open.eventually_mem e),
      Z.cont_time.eventually (lt_mem_nhds lt)]
      with a ha he ht'
    intro h0
    have f := flying_iff.mpr ⟨ha.ne, h0⟩
    have p := f.lt hs (ha.joins.subset clear_tube)
    rw [Z.time_atTime] at p
    exact (p.mpr (ht'.trans (f.gt hs))).not_gt he
  by_contra! hn
  have b : ∀ᶠ x in 𝓝 y.1, ¬s.airGap x < 0 :=
    (continuousAt_id.prodMk (continuousAt_const (y := y.2))).eventually near
  exact (mem_closure_iff_frequently.mp (hs.airGap_closure_inside hn)) b

lemma read_zero (h : Away s s.clear z) (hz : 0 < hgap s z.1) :
    wread (s.backward v).y z = 0 := by
  let K := Icc z.time (endTime s z)
  have e : ∀ᶠ a in 𝓝ˢ K ×ˢ atTop,
      Weak.seq (s.adjointField v) a.2 (z.atTime s.glass a.1).1 = 0 := by
    refine isCompact_Icc.mem_nhdsSet_prod_of_forall fun t ht => ?_
    have g := (outgoing_segment hs hl v h).can ht
    exact (g.cont_t.fst.tendsto.prodMap tendsto_id).eventually
      ((hs.studio hl).zero v g.mem (positive hs hz ht.1 g))
  apply tendsto_nhds_unique ((backward_valid hs hl v (exit_sky_iff.mpr h)).transform.tendsto
    (backward_flat hs hl v h hz.ne'))
  apply tendsto_const_nhds.congr'
  obtain ⟨p, hp, q, hq, eq⟩ := eventually_prod_iff.mp e
  filter_upwards [hq] with n hn
  symm
  change (∫ t in K, op s (z.atTime s.glass t)
    (Weak.seq (s.adjointField v) n (z.atTime s.glass t).1)) = 0
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have ht' := eq (subset_of_mem_nhdsSet hp ht) hn
  dsimp only at ht'
  rw [ht', map_zero]

public lemma backward_zero (h : ∃ t, s.Exit (z.sky s.glass) t)
    (hz : 0 < hgap s z.1) : WEq (s.backward v).y 0 z := by
  have a := exit_sky_iff.mp h
  have e := backward_read hs hl v a hz.ne'
  refine e.trans (e.right.eq ?_)
  filter_upwards [a.near hs open_clear,
    continuousAt_fst.eventually (hs.airGap_outer_open.eventually_mem hz)] with y g p
  exact read_zero hs hl v g p

/-! ### Recovering lobby readings from the transform

For a lobby outlet sky direction, pair the adjoint field with
the emission (`energy`). Up to the momentum scale and a scalar
factor depending only on launch event, this gives `rateAt`. Thus
`tap_kernel` turns into the desired adjoint reading formula for
`v(B)`, with actual convergence of the tail integral since the
launch is in negative gap. -/

public def factor (s : Station c) (x : Pt) :=
  -2 * (s.glass x).lapse ^ 2 * Real.exp (-2 * x 0)

omit [c.Ready] hs hl in
public lemma factor_ne {x : Pt} (hx : x ∈ s.clear) :
    factor s x ≠ 0 := by
  have hp := (clear_temporal hx).temporal.lapse_pos
  unfold factor
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne')) (Real.exp_pos _).ne'

omit [c.Ready] hs hl in
lemma energy (w : TenF) (p : Port) (hx : p.hit s.glass t ∈ s.clear) :
    stressPair (s.orbit.pull (p.hit s.glass t)) (w (p.hit s.glass t))
      (emission s.glass p t) t =
      factor s p.1 * rate s.glass w p t := by
  let x := p.hit s.glass t
  let vol := Real.sqrt |(s.glass x).det|
  let l := p.l s.glass t
  let u := (s.glass x).inv.mv (p.q s.glass t)
  let e := (tensor w x).bil u u
  let k := (s.glass p.1).lapse ^ 2
  let d := p.time
  have hv : vol ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (clear_temporal hx).temporal.lorentz.det)).ne'
  rw [← pairDual_apply, emission, map_smul, pairDual_apply, stressPair, pair_sq]
  rw [factor, rate, Port.l, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]
  change k * Real.exp (2 * (t - d)) / (l 0 * vol) *
    (Real.exp (-2 * t) * vol * e) =
    -2 * k * Real.exp (-2 * d) * (-e / (2 * l 0))
  rw [show -2 * d = 2 * (t - d) + (-2 * t) by ring, Real.exp_add]
  field_simp

lemma tap_eq [Tick] (h : Away s s.clear z) (q : Port) :
    s.tap (Listener.field (s := s) (some v) q) (z.sky s.glass) (endTime s z) 1 =
      factor s z.1 / len (z.sky s.glass).2 * (s.backward v).y z := by
  change _ = _ * tail s (endTime s) (s.adjointField v) z
  rw [tap, tail, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  let p := z.sky s.glass
  have g := (outgoing_segment hs hl v h).can ht
  have hx : p.hit s.glass t ∈ s.clear := by
    change (z.sky s.glass).hit s.glass t ∈ _
    rw [hit_eq g]; exact g.mem
  have e : (p.hit s.glass t) 0 = t := by
    unfold p
    rw [hit_eq g]
    exact Z.time_atTime
  have a := (hs.studio hl).point v hx q (emission s.glass p t)
  rw [e, energy _ _ hx] at a
  rw [Pi.one_apply, one_mul, rate_eq _ g, ← mul_assoc,
    div_mul_cancel₀ _ (phase_away h).sky_pos.ne']
  exact a.symm

public lemma lobby_out (hz : Launch R z) (ho : s.Outlet R (z.sky s.glass)) :
    factor s z.1 * wread (s.backward v).y z =
      len (z.sky s.glass).2 * v (s.B (z.sky s.glass)) := by
  have e := (hs.relay hl).finish ho
  have h := exit_sky_iff.mp ⟨_, e⟩
  have g := (flying_iff.mp (hz.flying hs hl)).2
  have a := (backward_valid hs hl v ⟨_, e⟩).transform.tendsto
    (backward_flat hs hl v h g.ne)
  let p := z.sky s.glass
  let m : s.Listener := some v
  have b : wlim (s.tap (m.field p) p (endTime s z) 1) =
      factor s z.1 / len p.2 * wread (s.backward v).y z := by
    apply Tendsto.limUnder_eq
    apply (a.const_mul _).congr
    intro n
    let : Tick := ⟨n⟩
    exact (tap_eq hs hl v h p).symm
  have k := (hs.relay hl).tap_kernel (m := m) (q := p)
    (by unfold m; rintro ⟨⟩) ho (by unfold m; rintro ⟨⟩) e (by unfold m; rintro ⟨⟩)
  have r : v (s.B p) = _ := k.symm.trans b
  change _ = len p.2 * v (s.B p)
  rw [r, ← mul_assoc, mul_div_cancel₀ _ (phase_away h).sky_pos.ne']

end Backward

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkTransform

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.R
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import Mathlib.Analysis.Calculus.Deriv.Abs -- internal
import Mathlib.Analysis.SpecialFunctions.Sqrt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlagAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.ComplexTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.Jac -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.R

-- internal

/-!
# Transport through a cone vertex

The WKB propagator `R` for a phase which is vertex time on the
cones of an axis. The propagator has had the universal focusing
factor taken out: **signed flight duration times amplitude**
propagates smoothly. Transport preserves the Lorenz condition
and the action pairing.

The formulas `front_eq` and `cfront_eq` apply also for inhomogeneous
transport. Only local hypotheses at the endpoint for decoding
(the polar chart elsewhere needn't be specified).

* Half-density propagator: invertibility and regularity of `R`.
* Flag transport: `lorenz`, `action`.
* WKB transport: `front_eq`.
* Complexification, via real projections: `lorenzC`, `actionC`, `cfront_eq`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic

set_option autoImplicit false
set_option synthInstance.maxSize 512

open Set Filter Topology ER Veil
open Wave -- internal

open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate

variable {a : Axis} {x : Pt} {t : ℝ}

namespace Good
open VacuumCollapse.Extensions Conic.Extensions

variable {s : Frozen} {g : TenF}

local notation "G" => (tensor g)
local notation "p" => (a.fire G x t)
local notation "q" => (a.q G x t)
local notation "p₀" => (a.pos (x 0))
local notation "q₀" => (a.q G x (x 0))

/-! ## Half-density propagator -/

public lemma vertex (h : Good a s g x t) : Good a s g x (x 0) := /-impl-/ {
  label := h.label
  launch := h.launch
  clear := h.clear.mono left_mem_uIcc
  decoder := fun h => False.elim (h rfl)
  medium := fun _ hu => h.medium _ (uIcc_subset_uIcc left_mem_uIcc left_mem_uIcc hu) }

-- begin internal

/-- Other fields of the frozen setting play no role. -/
def clean (s : Frozen) : Frozen := ⟨s.a, 0, 0⟩

local notation "op" => (Frozen.eWave (clean s) g)
local notation "seed" => (Sky.phase G p₀ (X.tail x))
local notation "ray" u:max => (Ray.flow G 0 (x 0) u seed)
local notation "pt" u:max => (a.fire G x u)

lemma principal (s : Frozen) (g : TenF) :
    (s.eWave g).prin = wpOf ∘ tensor g := rfl

lemma event : Ray.event t (ray t) = p := by
  rw [Axis.fire, Sky.hit, Sky.ride, a.pos_time]

lemma vertex_pos : pt (x 0) = p₀ := by
  rw [← event, Ray.flow_self]
  simpa [a.pos_time] using Sky.event_phase G (p₀) (X.tail x)

lemma ten_reg {u : Pt} (h : CAt ⊤ G u) : CAt ⊤ g u := by
  apply contDiffAt_pi.mpr; intro m
  induction m using Sym2.inductionOn with
  | _ i j => exact contDiffAt_pi.mp (contDiffAt_pi.mp h i) j

lemma q_eq : q = -Ray.cov (G p) 0 (ray t).2 := by rfl

lemma mv_inv (b ξ : Pt) :
    Raw.mv (invTen (g b)) ξ = (G b).inv.mv ξ := by
  unfold Raw.mv; rw [invTen_unpack]; rfl

/-! Factorization, and regularity along the track. -/

def T (a : Axis) (s : Frozen) (g : TenF) (x : Pt) (t : ℝ) :=
  transport ((clean s).eWave g) true (x 0) t (Sky.phase (tensor g) (a.pos (x 0)) (X.tail x))

def boost (a : Axis) (g : TenF) (x : Pt) (t : ℝ) :=
  Real.sqrt (jacReg a (tensor g) x (x 0) / jacReg a (tensor g) x t)

lemma R_eq : R a s g x t = boost a g x t • T a s g x t := by rfl

lemma path_det {ι : Type} [Fintype ι] [DecidableEq ι] {M : LinearEq ι} {z : Ray.Phase 3} {s : ℝ}
    (ht : Track M true s t z) : (transport M true s t z).det ≠ 0 := by
  have he := congrArg Matrix.det ht.transport_symm
  rw [Matrix.det_mul, Matrix.det_one] at he
  exact right_ne_zero_of_mul_eq_one he

section
variable (h : Good a s g x t)
include h

lemma temporalAt (u : ℝ) (hu : u ∈ uIcc (x 0) t) : TemporalAt ⊤ G (pt u) :=
  (h.clear.sub hu).metric.self_of_nhds

lemma temporal : Temporal (G p) := (temporalAt h _ right_mem_uIcc).temporal

lemma prin_reg (u : ℝ) (hu : u ∈ uIcc (x 0) t) : CAt ⊤ (op).prin (pt u) :=
  let hh := temporalAt h u hu
  hh.temporal.cAt_wpOf.comp _ hh.smooth

lemma wave_reg (u : ℝ) (hu : u ∈ uIcc (x 0) t) : CAt ⊤ op (pt u) := by
  have ht := temporalAt h u hu
  apply Frozen.eWave_cAt (by simpa using ten_reg ht.smooth) ht.temporal
  apply Frozen.data_cAt _ contDiffAt_const contDiffAt_const
  simpa [clean] using h.medium u hu

lemma path : RayPath (op).prin true (x 0) t seed ∧
    ∀ u ∈ uIcc (x 0) t, traj (op).prin true (x 0) u seed = ray u := by
  refine RayPath.of_ray h.clear.flows ?_
  intro u hu
  rw [event, principal]
  exact MatchesWP.of_eq ((temporalAt h u hu).of_le le_top) (EventuallyEq.refl ..)

lemma track : Track op true (x 0) t seed where
  toRayPath := (path h).1
  reg u hu := by
    rw [(path h).2 u hu, event]
    exact (wave_reg h u hu).of_le (by simp)

lemma ctrack : Track ((clean s).cWave g) true (x 0) t seed where
  toRayPath := (path h).1
  reg u hu := by
    rw [show ((clean s).cWave g).prin = (op).prin from rfl, (path h).2 u hu, event]
    have ht := temporalAt h u hu
    apply Frozen.cWave_cAt _ ht.temporal
    · exact (h.medium u hu).of_le (WithTop.coe_le_coe.mpr le_top)
    · exact (ten_reg ht.smooth).of_le (WithTop.coe_le_coe.mpr le_top)

lemma ratio_pos : 0 < jacReg a G x (x 0) / jacReg a G x t :=
  div_pos (reg_pos (vertex h).toRegular) (reg_pos h.toRegular)

lemma boost_pos : 0 < boost a g x t := Real.sqrt_pos.mpr (ratio_pos h)

lemma T_det : (T a s g x t).det ≠ 0 := path_det (track h)

lemma boost_reg : CAt ⊤ (Function.uncurry (boost a g)) (x, t) := by
  have h₀ : CAt ⊤ (fun u : Pt × ℝ => (u.1, u.1 0)) (x, t) := by unfold CAt; fun_prop
  have hb := ((reg_smooth (vertex h).toRegular).then_of h₀ rfl).div
    (reg_smooth h.toRegular) (reg_pos h.toRegular).ne'
  exact hb.sqrt (ratio_pos h).ne'

lemma T_reg : CAt ⊤ (Function.uncurry (T a s g)) (x, t) := by
  have hw := (track h).transport_cAt (k := ⊤)
    (fun u hu => by rw [(path h).2 u hu, event]; simpa using prin_reg h u hu)
    (fun u hu => by rw [(path h).2 u hu, event]; exact wave_reg h u hu)
  have h₀ : CAt ⊤ (fun u : Pt × ℝ => u.1 0) (x, t) := by unfold CAt; fun_prop
  have h₁ : CAt ⊤ (fun u : Pt × ℝ => X.tail u.1) (x, t) := by unfold CAt; fun_prop
  have hz := (Sky.phase_reg h.launch.at_pos (X.tail x)).then_of
    ((h.launch.pos_reg.then_of h₀ rfl).prodMk h₁) rfl
  exact without_expected_type hw.then_of (h₀.prodMk (contDiffAt_snd.prodMk hz)) rfl

lemma T_deriv : HasDerivAt (T a s g x) (gen op p q * T a s g x t) t := by
  have hd := (track h).transport_deriv
  rw [(path h).2 t right_mem_uIcc, bmat] at hd
  rw [event, show (op p).p = wpOf (G p) from rfl,
    Wave.cov, (temporal h).root_wpOf] at hd
  rw [q_eq, ← neg_one_smul ℝ, gen_smul _ _ _ (by simp)]
  exact hd

end

-- end internal

public lemma identity (h : Good a s g x (x 0)) : R a s g x (x 0) = 1 := /-impl-/ by
  rw [R_eq, boost, div_self (reg_pos h.toRegular).ne', Real.sqrt_one, one_smul, T,
    transport_self]

public lemma det (h : Good a s g x t) : (R a s g x t).det ≠ 0 := /-impl-/ by
  rw [R_eq, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (boost_pos h).ne') (T_det h)

public lemma smooth (h : Good a s g x t) :
    CAt ⊤ (Function.uncurry (R a s g)) (x, t) := /-impl-/
  without_expected_type (boost_reg h).smul (T_reg h)

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.vel_eq : vel a g x t = (G p).inv.mv q := /-impl-/ by
  rw [vel, mv_inv]

public lemma vel_neg (h : Good a s g x t) : vel a g x t 0 < 0 := /-impl-/ by
  rw [vel_eq]
  exact h.clear.q_time

public lemma vel_reg (h : Good a s g x t) :
    CAt ⊤ (Function.uncurry (vel a g)) (x, t) := /-impl-/ by
  unfold Function.uncurry
  simp only [vel_eq]
  have hg := temporalAt h t right_mem_uIcc
  have hf := hg.smooth.then_of (h.clear.fire_reg h.launch) rfl
  exact (CAt.matInv hf hg.temporal.lorentz.det).mv (h.clear.q_reg h.launch)

/-! ## Flag transport

`Action.flag` propagates by T with gain compensating flux and scale.
Our boost factor compensates the ray Jacobian. Mind the sign of momentum.
-/

-- begin internal

section

local notation "D" => (a.fire G x '' uIcc (x 0) t)

lemma c_neg (u : Ten ℝ) (ξ : Pt) (v : Ten ℝ) :
    Raw.symC u (-ξ) v = -Raw.symC u ξ v := by
  have neg (h : Ten ℝ) (v : Pt) : Raw.mv h (-v) = -Raw.mv h v :=
    Mat.mv_neg (unpack h) v
  rw [Raw.symC, neg, neg, smul_neg, Raw.symC, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

lemma momentum : Action.momentum g t (ray t) = -q := by
  rw [q_eq, neg_neg, Action.momentum, Ray.momentum, event]; rfl

lemma density_eq (ℓ : ScalF) :
    density a g x t ℓ = jacReg a G x t * Real.exp (2 * ℓ p) *
      Action.rayFlux g t (ray t) := by
  rw [Action.rayFlux, Action.flux, momentum, event, mv_inv,
    Mat.mv_neg, Pi.neg_apply, abs_neg, ← mul_assoc, ← mv_inv]
  rfl

lemma cancel {i j f F b c : ℝ} (hi : 0 < i) (hj : 0 < j) (hf : 0 < f) (hF : 0 < F) :
    j * Real.exp (2*c) * F * Real.sqrt (i/j)^2 *
      (Real.exp (b-c) * Real.sqrt (f/F))^2 =
    i * Real.exp (2*b) * f := by
  rw [mul_pow (Real.exp _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.exp_sub, two_mul, two_mul, Real.exp_add, Real.exp_add]
  field_simp

variable (h : Good a s g x t)
include h

lemma segment : Ray.Segment G (x 0) t seed D :=
  ⟨h.clear.flows, fun u hu => ⟨u, hu, event.symm⟩⟩

lemma clean_reg : COn 0 (clean s).a D := by
  rintro _ ⟨u, hu, rfl⟩
  exact (h.medium u hu).of_le (by simp)

lemma flag {L : ℝ → ℝ} (hL : Action.ScaleLaw (clean s) g L (x 0) t seed) :
    Action.Flag (g p₀) (g p) (-q₀) (-q)
      (Ray.transport G 0 (x 0) t seed) (Action.gain g L (x 0) t seed)
      (T a s g x t)
      (Action.R .c (clean s) g (x 0) t seed) (Action.R .x (clean s) g (x 0) t seed) := by
  rw [← congrArg g (vertex_pos (g := g)), ← momentum, ← momentum, ← event, ← event, Ray.flow_self]
  exact Action.flag (segment h) (clean_reg h) hL

lemma flux_pos : 0 < Action.rayFlux g t (ray t) := by
  obtain ⟨L, hL⟩ := Action.exists_scaleLaw (segment h) (clean_reg h)
  rw [Action.rayFlux, momentum, event]
  exact Action.flux_pos (flag h hL).cone₂

lemma cancel_gain (ℓ : ScalF) :
    density a g x t ℓ * boost a g x t ^2 *
      Action.gain g (fun u => ℓ (pt u)) (x 0) t seed ^2 = density a g x (x 0) ℓ := by
  have hc := cancel (b := ℓ (pt (x 0))) (c := ℓ p)
    (reg_pos (vertex h).toRegular) (reg_pos h.toRegular)
    (flux_pos (vertex h)) (flux_pos h)
  rw [Ray.flow_self] at hc
  rw [density_eq, density_eq, Ray.flow_self]
  exact hc

lemma scale {ℓ : ScalF} (hℓ : ScaleOK a s g x t ℓ) :
    Action.ScaleLaw (clean s) g (fun u => ℓ (pt u)) (x 0) t seed := by
  simp only [← event]
  refine Action.scaleLaw_comp (segment h) ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact (hℓ u hu).1
  · rintro _ ⟨u, hu, rfl⟩; exact (hℓ u hu).2

end

-- end internal

public lemma density_pos (h : Good a s g x t) (ℓ : ScalF) : 0 < density a g x t ℓ := /-impl-/ by
  rw [density_eq]
  exact mul_pos (mul_pos (reg_pos h.toRegular) (Real.exp_pos _)) (flux_pos h)

public lemma lorenz (h : Good a s g x t) (v : Ten ℝ) :
    Raw.symC (invTen (g p)) q (R a s g x t *ᵥ v) = 0 ↔
      Raw.symC (invTen (g p₀)) q₀ v = 0 := /-impl-/ by
  obtain ⟨L, hL⟩ := Action.exists_scaleLaw (segment h) (clean_reg h)
  have hd : (Action.R .c (clean s) g (x 0) t seed).det ≠ 0 := path_det (ctrack h)
  have he := (flag h hL).intertwine_C v
  rw [c_neg, c_neg, Matrix.mulVec_neg, neg_inj] at he
  rw [R_eq, Matrix.smul_mulVec, (Raw.symC_linear ..).map_smul,
    smul_eq_zero_iff_right (boost_pos h).ne', he]
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  exact ⟨fun hv => hi (hv.trans (Matrix.mulVec_zero _).symm),
    fun hv => by rw [hv, Matrix.mulVec_zero]⟩

public lemma action (h : Good a s g x t)
    {ℓ : ScalF} (hℓ : ScaleOK a s g x t ℓ)
    {v w : Ten ℝ} (hv : Raw.symC (invTen (g p₀)) q₀ v = 0)
    (hw : Raw.symC (invTen (g p₀)) q₀ w = 0) :
    density a g x t ℓ *
      Raw.deWitt (invTen (g p)) (R a s g x t *ᵥ v) (R a s g x t *ᵥ w) =
    density a g x (x 0) ℓ * Raw.deWitt (invTen (g p₀)) v w := /-impl-/ by
  rw [R_eq, Matrix.smul_mulVec, Matrix.smul_mulVec,
    (Raw.deWitt_linear ..).map_smul, Raw.deWitt_comm, (Raw.deWitt_linear ..).map_smul,
    Raw.deWitt_comm, (flag h (scale h hℓ)).conserved, ← cancel_gain h]
  · simp only [smul_eq_mul, sq, mul_assoc]
  · rw [c_neg, hv, neg_zero]
  · rw [c_neg, hw, neg_zero]

/-! ## WKB transport

* `material`: For the cone phase (assuming Axis.Decodes geometry) the
  transport operator is the half-density operator, including
  +`divSpace`/2.
* `jac_deriv`: The same `divSpace` is the fractional growth of
  the cone Jacobian.
* `σ_deriv`: The signed square root thus grows at rate `divSpace`/2.
* `front_eq`: Change frame using this factor; the WKB operator becomes
  pure differentiation.
-/

-- begin internal

lemma at_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Pt → ℝ → E}
    (hr : CAt ⊤ (Function.uncurry F) (x, t)) : CAt 1 (F x) t :=
  (hr.then_of ((contDiffAt_const (c := x)).prodMk contDiffAt_id) rfl).of_le (by simp)

lemma dur_reg (s : ℝ) : CAt 1 (fun u => u - s) t :=
  contDiffAt_id.sub contDiffAt_const

/-! ### The zeroth order part of the WKB transport operator -/

section

variable {r : Pt}

lemma b_symbol_inp (j : Inp ℝ) (ξ : Pt) (v : Ten ℝ) :
    (∑ i, ξ i • j.eCoeff.b i) *ᵥ v =
      -(j.r • Raw.eFirst j.g j.u j.p j.a (fun i => ξ i • v)) := by
  rw [Inp.eCoeff_b, Raw.eDrift]
  norm_num [half, Inp.C]
  module

lemma b_symbol (s : Frozen) (g : TenF) (r : Pt) (φ : ScalF) (v : Ten ℝ) :
    (∑ i, pd i φ r • (Frozen.eWave (clean s) g r).b i) *ᵥ v =
      -(normalizer (g r) • Raw.eFirst (g r) (invTen (g r)) (grad4 g r) (s.a r)
        (fun i => grad4 φ r i • v)) :=
  b_symbol_inp ((clean s).input g r) (grad4 φ r) v

variable (s) in
lemma ell (hr : Temporal (G r)) :
    ((op).prin r).ell = normalizer (g r) • (G r).inv := by
  rw [principal, Function.comp_apply, hr.ell_wpOf, normalizer, invTen_unpack]; rfl

variable (s) in
lemma hs_symbol (hr : Temporal (G r)) (φ : ScalF) :
    ∑ i, ∑ j, ((op).prin r).ell i j * pds [i, j] φ r =
      normalizer (g r) * ∑ i, ∑ j, unpack (invTen (g r)) i j * hes4 φ r i j := by
  rw [ell s hr, invTen_unpack]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rfl

variable {dec : Pt → Pt}

local notation "φ" => (fun r => dec r 0)
local notation "V" => (phaseVel (LinearEq.prin op) φ)
local notation "D" => (divSpace V p)
local notation "c" => (vel a g x t 0)
local notation "B" => (gen op p q)

lemma phase_cov (h : CAt ⊤ dec r) : phaseCov φ r = jac dec r 0 :=
  funext fun i => pd_apply i (h.differentiableAt (by simp)) 0

variable (hd : a.Decodes (tensor g) dec x t)
include hd

lemma phase_q : phaseCov φ p = q := by rw [phase_cov hd.smooth, hd.jac]

lemma phase_q' : grad4 φ p = q := phase_q hd

lemma phase_reg : CAt 2 φ p :=
  (contDiffAt_pi.mp hd.smooth 0).of_le (WithTop.coe_le_coe.mpr le_top)

variable (s) in
lemma phase_mv (hc : a.Clear G x t) :
    ((op).prin p).ell.mv (phaseCov φ p) = normalizer (g p) • vel a g x t := by
  rw [phase_q hd, ell s hc.metric.self_of_nhds.temporal, Mat.smul_mv, vel_eq]

variable (s) in
lemma phase_vel (hc : a.Clear G x t) : V p = c⁻¹ • vel a g x t := by
  simp only [phaseVel, phase_mv s hd hc, Pi.smul_apply, smul_eq_mul, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (normalizer_ne hc.metric.self_of_nhds.temporal), mul_one]

variable (s) in
lemma phase_ray (hc : a.Clear G x t) : HasDerivAt (a.fire G x) (V p) t := by
  rw [phase_vel s hd hc, vel_eq]; exact hc.q_unique_vel

variable (h : Good a s g x t)
include h

lemma eikonal :
    fderiv ℝ (fun r => ((op).prin r).ell.bil (phaseCov φ r) (phaseCov φ r)) p = 0 := by
  have he : (fun r => ((op).prin r).ell.bil (phaseCov φ r) (phaseCov φ r)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hd.eikonal h.label h.launch h.clear, h.clear.metric] with r hr ht
    rw [phase_cov hr.1, ell s ht.temporal, Mat.smul_bil, hr.2.1]
    simp
  rw [he.fderiv_eq]
  simp

lemma phase_nonzero : ((op).prin p).ell.mv (phaseCov φ p) 0 ≠ 0 := by
  rw [phase_mv s hd h.clear, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (normalizer_ne (temporal h)) (vel_neg h).ne

omit hd in
lemma prin_diff : DifferentiableAt ℝ (op).prin p :=
  (prin_reg h _ right_mem_uIcc).differentiableAt (by simp)

lemma drift (v : Ten ℝ) :
    (∑ i, ∑ j, unpack (invTen (g p)) i j * hes4 φ p i j) • v +
      Raw.eFirst (g p) (invTen (g p)) (grad4 g p) (s.a p)
        (fun i => grad4 φ p i • v) =
    c • (D • v - (2 : ℝ) • (B *ᵥ v)) := by
  have he := wkb_identity (prin_diff h) (temporal h).wpOf_good (phase_reg hd)
    (eikonal hd h) (phase_nonzero hd h)
  rw [phase_mv s hd h.clear, phase_q hd, hs_symbol s (temporal h)] at he
  have hh := congrArg (· *ᵥ v) he
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, b_symbol, sub_neg_eq_add, mul_smul] at hh
  exact smul_right_injective _ (normalizer_ne (temporal h))
    ((smul_add _ _ _).trans hh)

lemma material {A : TenF} (hA : CAt 1 A p) :
    s.front g φ A p = (2 * c) •
      (deriv (A ∘ a.fire G x) t + (D / 2) • A p - B *ᵥ A p) := by
  have hr := (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    _ (phase_ray s hd h.clear) rfl
  have hs : fderiv ℝ A p (vel a g x t) =
      ∑ i, Raw.mv (invTen (g p)) q i • grad4 A p i := fderiv_eq_sum ..
  rw [Frozen.front, Raw.front, add_assoc, drift hd h, hr.deriv, phase_vel s hd h.clear, map_smul,
    phase_q' hd, ← hs, smul_sub (2*c), smul_add (2*c), smul_smul (2*c) c⁻¹,
    mul_assoc, mul_inv_cancel₀ (vel_neg h).ne]
  module

omit hd h

/-! ### Ray coordinates
Lift spatial slice determinant to space-time to invoke `divSpace_clock`. -/

def coords (a : Axis) (g : TenF) (z : Pt) : Pt :=
  X.cons (z 0) (send a (tensor g) (z 0) (X.tail z))

local notation "F" => (coords a g)

lemma coords_eq (y : X 3) :
    F (X.cons t y) = a.fire G (plug y) t := by
  rw [coords, X.cons_zero, X.tail_cons, send_eq]

include h in
lemma coords_reg : CAt ⊤ F (X.cons t (solid x)) := by
  have hp : CAt ⊤ (fun z : Pt => (z 0, X.tail z)) (X.cons t (solid x)) := by unfold CAt; fun_prop
  exact (X.consEquiv 3).contDiff.contDiffAt.comp _
    (hp.fst.prodMk ((send_reg h.toRegular).then_of hp (by simp)))

lemma coords_det {y : X 3} (hf : DifferentiableAt ℝ F (X.cons t y)) :
    (jac F (X.cons t y)).det = (jac (send a G t) y).det := by
  have hr (j : Fin 4) : (jac F (X.cons t y)) 0 j = if 0 = j then 1 else 0 := by
    rw [jac_apply, ← pd_apply _ hf]
    simp only [coords, X.cons_zero]
    rw [pd_apply j (f := fun z => z) differentiableAt_id]
    rw [pd_id, axis_apply]
  have hslice : send a G t = fun y => X.tailL 3 (F (X.cons t y)) := by
    ext; simp [coords]
  unfold Mat.det
  have minor :
      (jac F (X.cons t y)).toMatrix.submatrix Fin.succ Fin.succ =
        (jac (send a G t) y).toMatrix := by
    ext i j
    change jac F _ i.succ j.succ = jac _ _ i j
    have hk : DifferentiableAt ℝ (fun y => F (X.cons t y)) y :=
      hf.comp _ (f := X.cons t) (by fun_prop)
    rw [jac_apply, jac_apply, hslice, pd_clm _ _ hk, pd_slice _ hf]
    rfl
  rw [← minor, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hr, Ne.symm (Fin.succ_ne_zero _)]

include hd h

lemma coords_flow :
    ∀ᶠ z in 𝓝 (X.cons t (solid x)), pd 0 F z = V (F z) := by
  have ht : Tendsto (fun z => (plug (X.tail z), z 0)) (𝓝 (X.cons t (solid x))) (𝓝 (x, t)) := by
    have hh : ContinuousAt (fun z => (plug (X.tail z), z 0)) (X.cons t (solid x)) :=
      ((plug_reg (solid_ne h.label)).continuousAt.comp_of_eq X.continuous_tail.continuousAt
        (by simp)).prodMk ((continuous_apply _).continuousAt)
    simpa [ContinuousAt, plug_solid h.label] using hh
  filter_upwards [ht.eventually (hd.near h.label h.launch h.clear),
    ht.eventually (h.clear.near h.launch),
    X.continuous_tail.continuousAt.eventually_ne (show _ ≠ 0 by simp [solid_ne h.label]),
    ((coords_reg h).of_le (m := 1) (by simp)).eventually (by simp)] with z hd' hc hn hf
  have hdif : DifferentiableAt ℝ F (X.cons (z 0) (X.tail z)) := by
    simpa using hf.differentiableAt (by simp)
  rw [← X.cons_tail z, ← deriv_time hdif]
  simp only [coords_eq]
  exact (phase_ray s (hd' (label_plug hn)) hc).deriv

lemma jac_deriv (ht : t ≠ x 0) :
    HasDerivAt (jacFire a G x) (jacFire a G x t * D) t := by
  let u := X.cons t (solid x)
  have hu : F u = p := (coords_eq _).trans (by rw [plug_solid h.label])
  have hf : CAt 2 F u := (coords_reg h).of_le (WithTop.coe_le_coe.mpr le_top)
  have hf' := hf.differentiableAt (by simp)
  have hn : (jac F u).det ≠ 0 := by rw [coords_det hf']; exact send_det h.toRegular ht
  obtain ⟨hv, hv₀⟩ := phaseVel_diff (prin_diff h) (phase_reg hd) (phase_nonzero hd h)
  rw [← hu] at hv hv₀
  have he := divSpace_clock hf hn (differentiableAt_const (1 : ℝ)) one_ne_zero hv hv₀
    (by simpa using coords_flow hd h)
  simp only [div_one, one_mul, hu] at he
  have ha := ((jac_reg (k := 1) hf).det.abs hn).differentiableAt (by simp)
  rw [← deriv_time ha] at he
  have hcons : DifferentiableAt ℝ (fun r => X.cons r (solid x)) t := by fun_prop
  have hd₁ : HasDerivAt (fun r => |(jac F (X.cons r (solid x))).det|)
      (|(jac F u).det| * D) t := by
    rw [← he]
    exact (ha.comp t (f := fun r => X.cons r (solid x)) hcons).hasDerivAt
  rw [coords_det hf'] at hd₁
  unfold jacFire
  rw [mul_right_comm]
  refine (hd₁.mul_const _).congr_of_eventuallyEq ?_
  filter_upwards [hcons.continuousAt.eventually (hf.eventually (by simp))] with r hr
  rw [coords_det (hr.differentiableAt (by simp))]

omit hd h

/-- Signed normalized half-density factor. -/
def σ (a : Axis) (g : TenF) (x : Pt) (t : ℝ) := (t - x 0) / boost a g x t

local notation "S" => (σ a g x)

include h

lemma σ_sq (ht : t ≠ x 0) :
    (fun r => S r ^ 2) =ᶠ[𝓝 t] fun r => jacFire a G x r / jacReg a G x (x 0) := by
  have hc := (at_time (reg_smooth h.toRegular)).continuousAt
  have hp := reg_pos (vertex h).toRegular
  filter_upwards [hc.eventually (lt_mem_nhds (reg_pos h.toRegular)), eventually_ne_nhds ht]
    with r hr hn
  rw [σ, div_pow, boost, Real.sq_sqrt (div_pos hp hr).le, div_div_eq_mul_div]
  rw [jacReg, ite_eq_right hn,
    mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hn))]

lemma σ_ne (ht : t ≠ x 0) : S t ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr ht) (boost_pos h).ne'

include hd in
lemma σ_deriv (ht : t ≠ x 0) :
    HasDerivAt S (S t * (D / 2)) t := by
  have hb := (at_time (boost_reg h)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ S t :=
    (differentiableAt_id.sub_const _).div hb (boost_pos h).ne'
  have hu := (hs.hasDerivAt.pow 2).unique
    (((jac_deriv hd h ht).div_const _).congr_of_eventuallyEq (σ_sq h ht))
  rw [mul_div_right_comm, ← (σ_sq h ht).eq_of_nhds] at hu
  have he : deriv S t = S t * (D / 2) := by
    apply mul_left_cancel₀ (σ_ne h ht)
    linear_combination hu / 2
  rw [← he]
  exact hs.hasDerivAt

end

/-- Differentiation in a moving frame, with scalar renormalization. -/
lemma moving {ι : Type} [Fintype ι] {t d : ℝ}
    {M : ℝ → Matrix ι ι ℝ} {b : Matrix ι ι ℝ}
    {s : ℝ → ℝ} {u y : ℝ → ι → ℝ}
    (hM : HasDerivAt M (b * M t) t)
    (hs : HasDerivAt s (s t * d) t)
    (hu : DifferentiableAt ℝ u t)
    (hy : DifferentiableAt ℝ y t)
    (he : (fun r => M r *ᵥ y r) =ᶠ[𝓝 t] fun r => s r • u r) :
    M t *ᵥ deriv y t = s t • (deriv u t + d • u t - b *ᵥ u t) := by
  have e := (hM.mulVec hy.hasDerivAt).unique
    ((hs.smul hu.hasDerivAt).congr_of_eventuallyEq he)
  rw [← Matrix.mulVec_mulVec, he.eq_of_nhds, Matrix.mulVec_smul] at e
  rw [smul_sub, smul_add, smul_smul]
  exact eq_sub_of_add_eq' e

-- end internal

/-- WKB transport identity in the cone frame. -/
public lemma front_eq (h : Good a s g x t)
    (ht : t ≠ x 0) {dec : Pt → Pt} (hd : a.Decodes G dec x t)
    {A : TenF} (hA : CAt 1 A p) :
    s.front g (fun z => dec z 0) A p =
    (2 * vel a g x t 0 / (t - x 0)) • (R a s g x t *ᵥ deriv
      (fun u => (u - x 0) • ((R a s g x u)⁻¹ *ᵥ A (a.fire G x u))) t) := /-impl-/ by
  let u := A ∘ a.fire (tensor g) x
  let y := fun r => (r - x 0) • ((R a s g x r)⁻¹ *ᵥ u r)
  have hu : CAt 1 u t :=
    hA.comp t (at_time (h.clear.fire_reg h.launch))
  have hR := at_time (smooth h)
  have hy : CAt 1 y t := without_expected_type
    (dur_reg (x 0)).smul ((hR.matrix_inv_vc h.det).mulVec hu)
  have hb := (at_time (boost_reg h)).continuousAt
  have he : (fun r => T a s g x r *ᵥ y r) =ᶠ[𝓝 t] fun r => σ a g x r • u r := by
    filter_upwards [hb.eventually_ne (boost_pos h).ne',
      hR.matrix_det_vc.continuousAt.eventually_ne h.det] with r hr hRd
    apply smul_right_injective _ hr
    dsimp only
    rw [← Matrix.smul_mulVec, ← R_eq, smul_smul, σ, mul_div_cancel₀ _ hr]
    unfold y
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRd), Matrix.one_mulVec]
  have em := moving (T_deriv h) (σ_deriv hd h ht) (hu.differentiableAt (by simp))
    (hy.differentiableAt (by simp)) he
  change _ = _ • (_ *ᵥ deriv y t)
  rw [material hd h hA, R_eq, Matrix.smul_mulVec, em, smul_smul (boost ..), σ,
    mul_div_cancel₀ _ (boost_pos h).ne', smul_smul,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
  rfl

/-! ## Complexification via arbitrary real test component -/

local notation "ι" f:max => (fun i => Complex.ofReal (f i))

public lemma identityC (h : Good a s g x (x 0)) : RC a s g x (x 0) = 1 := /-impl-/ by
  rw [RC, identity h]
  exact map_one (Complex.ofRealHom.mapMatrix (m := IdS))

public lemma detC (h : Good a s g x t) : (RC a s g x t).det ≠ 0 := /-impl-/ by
  change (Complex.ofRealHom.mapMatrix _).det ≠ 0
  rw [← Complex.ofRealHom.map_det]
  exact Complex.ofReal_ne_zero.mpr (det h)

public lemma smoothC (h : Good a s g x t) :
    CAt ⊤ (Function.uncurry (RC a s g)) (x, t) := /-impl-/ by
  refine contDiffAt_matrix.mpr fun i j => ?_
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_matrix.mp (smooth h) i j)

public lemma smoothInvC (h : Good a s g x t) :
    CAt ⊤ (fun z => (RC a s g z.1 z.2)⁻¹) (x, t) := /-impl-/
  without_expected_type h.smoothC.matrix_inv_vc h.detC

-- begin internal

open ER.ComplexTest (lift)

abbrev Test := ℂ →L[ℝ] ℝ

lemma tests {v w : ℂ} (h : ∀ f : Test, f v = f w) : v = w :=
  Complex.ext (h Complex.reCLM) (h Complex.imCLM)

lemma lift_tests {E : Type} [Fintype E] {v w : E → ℂ}
    (h : ∀ f, lift f v = lift f w) : v = w :=
  funext fun i => tests fun f => congrFun (h f) i

lemma mv_test (f : Test) (M : Square ℝ) (v : Ten ℂ) :
    lift f (M.map Complex.ofReal *ᵥ v) = M *ᵥ lift f v := by
  funext i
  change f (∑ j, M i j • v j) = ∑ j, M i j • f (v j)
  rw [map_sum]
  simp_rw [map_smul]

lemma cast_inv (M : Square ℝ) : (M.map Complex.ofReal)⁻¹ = M⁻¹.map Complex.ofReal := by
  let f := Complex.ofRealHom
  change (f.mapMatrix M)⁻¹ = f.mapMatrix M⁻¹
  simp only [Matrix.inv_def, ← f.map_det, ← f.map_adjugate, Ring.inverse_eq_inv, ← map_inv₀]
  exact (Matrix.map_smul' _ _ _ (map_mul f)).symm

lemma mv_cast (M : Square ℝ) (v : Ten ℝ) :
    M.map Complex.ofReal *ᵥ ι v = ι(M *ᵥ v) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

lemma witt_split (u v v' w : Ten ℂ) (c : ℂ) (k : ℝ) :
    k • Raw.deWitt u (v + c • v') w =
      k • Raw.deWitt u v w + c * (k • Raw.deWitt u v' w) := by
  rw [Raw.deWitt_comm, (Raw.deWitt_linear ..).map_add,
    (Raw.deWitt_linear ..).map_smul, smul_eq_mul,
    Raw.deWitt_comm u w v, Raw.deWitt_comm u w v', smul_add, mul_smul_comm]

local notation "U" => (invTen (g p))
local notation "U₀" => (invTen (g p₀))

lemma mixed (h : Good a s g x t) {ℓ : ScalF} (hℓ : ScaleOK a s g x t ℓ)
    {v : Ten ℝ} {w : Ten ℂ} (hv : Raw.symC U₀ q₀ v = 0)
    (hw : Raw.symC (ι U₀) (ι q₀) w = 0) :
    density a g x t ℓ • Raw.deWitt (ι U) (RC a s g x t *ᵥ ι v) (RC a s g x t *ᵥ w) =
      density a g x (x 0) ℓ • Raw.deWitt (ι U₀) (ι v) w := by
  apply tests; intro f
  rw [RC, mv_cast, map_smul, map_smul, ComplexTest.deWitt, ComplexTest.deWitt, mv_test]
  exact action h hℓ hv (by rw [← ComplexTest.symC, hw, map_zero])

-- end internal

public lemma lorenzC (h : Good a s g x t) (v : Ten ℂ) :
    Raw.symC (ι(invTen (g p))) (ι q) (RC a s g x t *ᵥ v) = 0 ↔
      Raw.symC (ι(invTen (g p₀))) (ι q₀) v = 0 := /-impl-/ by
  have iff (w : Fin 4 → ℂ) : w = 0 ↔ ∀ f, lift f w = 0 := by
    constructor
    · rintro rfl; simp
    · exact fun hw => lift_tests fun f => by rw [hw, map_zero]
  rw [iff, iff]
  simp only [ComplexTest.symC, RC, mv_test, lorenz h]

public lemma actionC (h : Good a s g x t)
    {ℓ : ScalF} (hℓ : ScaleOK a s g x t ℓ)
    {v w : Ten ℂ} (hv : Raw.symC (ι(invTen (g p₀))) (ι q₀) v = 0)
    (hw : Raw.symC (ι(invTen (g p₀))) (ι q₀) w = 0) :
    density a g x t ℓ •
      Raw.deWitt (ι(invTen (g p))) (RC a s g x t *ᵥ v) (RC a s g x t *ᵥ w) =
    density a g x (x 0) ℓ • Raw.deWitt (ι(invTen (g p₀))) v w := /-impl-/ by
  have e : v = ι(lift Complex.reCLM v) + Complex.I • ι(lift Complex.imCLM v) :=
    funext fun i => by
      change v i = ↑(v i).re + Complex.I * ↑(v i).im
      rw [mul_comm, Complex.re_add_im]
  have hft (f : Test) : Raw.symC U₀ q₀ (lift f v) = 0 := by rw [← ComplexTest.symC, hv, map_zero]
  rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, witt_split, witt_split,
    mixed h hℓ (hft _) hw, mixed h hℓ (hft _) hw]

local notation "pull" A:max =>
  (fun u => (u - x 0) • ((RC a s g x u)⁻¹ *ᵥ A (a.fire G x u)))

-- begin internal

lemma pull_diff (h : Good a s g x t) {A : Pt → Ten ℂ} (hA : CAt 1 A p) :
    DifferentiableAt ℝ (pull A) t := by
  have hF : CAt 1 (a.fire G x) t := at_time (h.clear.fire_reg h.launch)
  have hR := at_time h.smoothC
  exact without_expected_type
    ((dur_reg (x 0)).smul ((hR.matrix_inv_vc h.detC).mulVec (hA.comp t hF))).differentiableAt
      (by simp)

-- end internal

public lemma cfront_eq (h : Good a s g x t)
    (ht : t ≠ x 0) {dec : Pt → Pt} (hd : a.Decodes G dec x t)
    {A : Pt → Ten ℂ} (hA : CAt 1 A p) :
    s.cfront g (fun z => dec z 0) A p =
    (2 * vel a g x t 0 / (t - x 0)) • (RC a s g x t *ᵥ deriv (pull A) t) := /-impl-/ by
  apply lift_tests; intro f
  have hd' := ((lift f).hasFDerivAt.comp_hasDerivAt _ (pull_diff h hA).hasDerivAt).deriv
  rw [ComplexTest.cfront _ _ _ _ (hA.differentiableAt (by simp)),
    h.front_eq ht hd (((lift f).contDiff.contDiffAt).then_of hA rfl),
    map_smul, RC, mv_test, ← hd']
  simp only [Function.comp_def, map_smul, RC, cast_inv, mv_test]

public lemma cfront_hasDeriv (h : Good a s g x t)
    (ht : t ≠ x 0) {dec : Pt → Pt} (hd : a.Decodes G dec x t)
    {A : Pt → Ten ℂ} (hA : CAt 1 A p) :
    HasDerivAt (pull A)
      (((t - x 0) / (2 * vel a g x t 0)) •
        ((RC a s g x t)⁻¹ *ᵥ s.cfront g (fun z => dec z 0) A p)) t := /-impl-/ by
  rw [h.cfront_eq ht hd hA, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.detC), Matrix.one_mulVec, smul_smul,
    div_mul_div_cancel₀ (mul_ne_zero two_ne_zero h.vel_neg.ne),
    div_self (sub_ne_zero.mpr ht), one_smul]
  exact (pull_diff h hA).hasDerivAt

end Good

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic

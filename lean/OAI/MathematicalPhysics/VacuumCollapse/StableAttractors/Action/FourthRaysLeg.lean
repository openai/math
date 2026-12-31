module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlag
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransport
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysLyapunov
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Primitive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Exact displacement transport on a ray (ERays.5)

Internal for ActionProof. Facts on regular cone data.
`Leg`: ray segment, Wave transport generator, scale law and
gain-normalized transports. C/J and screen transport, decay.

The precise
computations here also enter the infinitesimal action test in ActionProof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ER.Tensor
open Fourth ER ER.Raw Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise Accelerate FastAdditive

section Cone

variable {g : Ten ℝ} {ξ : X 4} (h : Cone g ξ)

lemma cone_iff' :
    Cone g ξ ↔ Temporal (unpack g) ∧ (Mat.inv (unpack g)).bil ξ ξ = 0 ∧ ξ ≠ 0 := by
  rw [← invTen_unpack]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

lemma freq_smul (a : ℝ) (ξ : X 4) : freq (a • ξ) = |a| * freq ξ :=
  len_smul a (X.tail ξ)

namespace Cone

include h

lemma time : mv (invTen g) ξ 0 ≠ 0 := (null_spatial h.temporal h.null h.ne).1

lemma tail : X.tail ξ ≠ 0 := Function.ne_iff.mpr (null_spatial h.temporal h.null h.ne).2

lemma freq_pos : 0 < freq ξ := len_pos.mpr h.tail

lemma flux_pos : 0 < flux g ξ := fluxFactor_pos h.temporal h.ne h.null

lemma freq_sm : CAt ⊤ freq ξ :=
  (contDiffAt_len h.tail).comp _ X.contDiff_tail.contDiffAt

lemma flux_sm : CAt ⊤ (Function.uncurry flux) (g, ξ) :=
  fluxFactor_smooth h.temporal h.ne h.null

lemma det : Mat.det (unpack g) ≠ 0 := h.temporal.lorentz.det

lemma inv : IsInv g (invTen g) := invTen_isInv h.det

lemma pair : PairNull (invTen g) ξ (timePartner (invTen g) ξ) :=
  timePartner_pair h.null h.time

lemma scale {a : ℝ} (ha : a ≠ 0) : Cone g (a • ξ) :=
  ⟨h.temporal, by ein_tensor [quad, bil] with [h.null], smul_ne_zero ha h.ne⟩

lemma screen : ∃ e, Screen g ξ e := by
  obtain ⟨i, hi⟩ := (null_spatial h.temporal h.null h.ne).2
  exact ⟨_, gramScreen_screen h.temporal hi⟩

end Cone
end Cone

/-- Constraint readout. -/
abbrev cRead (g : Ten ℝ) (ξ : X 4) := symC (invTen g) ξ

lemma mv_smul (ξ : X 4) (u : Ten ℝ) (a : ℝ) : mv u (a • ξ) = a • mv u ξ := by ein_tensor [mv]

lemma bil_scale (u : Ten ℝ) (a : ℝ) (x y : X 4) :
    bil u (a • x) (a • y) = a^2 * bil u x y := by ein_tensor [bil]

lemma quad_scale (N : Ten ℝ) (r : ℝ) (w : X 4) : quad N (r • w) = r^2 * quad N w :=
  bil_scale ..

lemma deWitt_scale (u : Ten ℝ) (r : ℝ) (w v : Ten ℝ) :
    deWitt u (r • w) (r • v) = r^2 * deWitt u w v := by
  rw [(deWitt_linear ..).map_smul, deWitt_comm u (r • w),
    (deWitt_linear ..).map_smul, deWitt_comm u v w, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

/-! ## Following one ray

The `Leg` holds the data, with `Valid` for the ray,
`Calm` to include auxiliary coefficients, and `Ready` when
also given the scalar scale. The normalized transport `P`
removes the gain (physical scale and flux factors).
-/

/-- Full input specifying this ray and wave system; endpoints will vary freely. -/
structure Leg where
  g : TenF
  f : Frozen
  s : ℝ
  z : Ray.Phase 3

namespace Leg
open VacuumCollapse.Extensions
open scoped ER.PolyRel.Tactic
variable (l : Leg)

abbrev G := tensor l.g
abbrev I (t : ℝ) := uIcc l.s t
abbrev pose (t : ℝ) := Ray.flow l.G 0 l.s t l.z
abbrev x (t : ℝ) := Ray.event t (l.pose t)
abbrev ξ (t : ℝ) := momentum l.g t (l.pose t)
abbrev point (t : ℝ) := (l.x t, l.ξ t)
abbrev metric (t : ℝ) := l.g (l.x t)
abbrev u (t : ℝ) := invTen (l.metric t)
abbrev k (t : ℝ) := mv (l.u t) (l.ξ t)
abbrev speed (t : ℝ) := (l.k t 0)⁻¹
abbrev p (t : ℝ) := grad4 l.g (l.x t)
abbrev a (t : ℝ) := l.f.a (l.x t)

/-- Geometric conditions for `l` through endpoint `t`. -/
structure Valid (t : ℝ) : Prop where
  flows : Ray.Flows l.G 0 l.s t l.z

/-- Also the auxiliary fields (`f.a`) continuous along the ray. -/
structure Calm (t : ℝ) : Prop extends l.Valid t where
  aux (r) : r ∈ l.I t → CAt 0 l.f.a (l.x r)

/-- Also the scale law for the given `L`. Just along the ray segment. -/
structure Ready (L : ℝ → ℝ) (t : ℝ) : Prop extends l.Calm t where
  law : ScaleLaw l.f l.g L l.s t l.z

lemma k_eq (t) : (l.G (l.x t)).inv.mv (l.ξ t) = l.k t := by
  unfold G tensor
  rw [← invTen_unpack]
  rfl

lemma velocity_eq (t) : Ray.velocity l.G 0 t (l.pose t) = l.k t := l.k_eq t

lemma start_pose : l.pose l.s = l.z := Ray.flow_self

variable {l} {L : ℝ → ℝ} {t r : ℝ}

namespace Valid
variable (h : l.Valid t)
include h

lemma cutV (hr : r ∈ l.I t) : l.Valid r := ⟨h.flows.mono hr⟩

lemma start : l.Valid l.s := h.cutV left_mem_uIcc

lemma eventually : ∀ᶠ r in 𝓝 t, l.Valid r :=
  ((continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
    h.flows.eventually).mono fun _ ha => ⟨ha⟩

lemma temporal : TemporalAt 2 l.G (l.x t) := h.flows.good.metric

lemma smooth : CAt 2 l.g (l.x t) := cAt_unpack_iff.mp h.temporal.smooth

lemma tick : Ray.tick l.G 0 t (l.pose t) = l.speed t := by
  rw [h.flows.good.tick_eq, l.velocity_eq]

private lemma coord : Coord.NullAt l.G l.x l.ξ (l.speed t) univ t := by
  rw [← h.tick, ← one_mul (Ray.tick ..)]
  exact h.flows.along.nullAt

lemma cone : Cone (l.metric t) (l.ξ t) := by
  have p := h.flows.good.velocity_pos
  rw [l.velocity_eq, ← k_eq] at p
  rw [cone_iff']
  refine ⟨h.temporal.temporal, h.coord.null, fun e => ?_⟩
  simp [e] at p

omit h in
lemma conn_eq (l : Leg) (t) (v : X 4) :
    conn l.G (l.x t) v = fun i j => ∑ a, unpack (gamma (l.u t) (l.p t) i) a j * v a := by
  unfold conn G
  simp only [← unpack_gamma]

lemma dx : HasDerivAt l.x (l.speed t • l.k t) t := by
  rw [← l.k_eq t]
  exact hasDerivWithinAt_univ.mp h.coord.deriv

lemma dξ : HasDerivAt l.ξ (l.speed t • freqDrift (l.u t) (l.p t) (l.ξ t)) t := by
  refine (hasDerivWithinAt_univ.mp h.coord.momentum).congr_deriv ?_
  rw [l.k_eq, conn_eq]
  ein_tensor [k, Mat.mv, Mat.tp, dotProduct, gamma, mv, freqDrift, bil]

/-- Normalized Hamilton flow. -/
lemma dpoint : HasDerivAt l.point (v l.g (l.x t) (l.ξ t)) t := h.dx.prodMk h.dξ

lemma dg : HasDerivAt l.metric (l.speed t • gDrift (l.u t) (l.p t) (l.ξ t)) t := by
  have d := (h.smooth.diff (by decide)).hasFDerivAt.comp_hasDerivAt t h.dx
  rw [map_smul, fderiv_eq_sum] at d
  exact d

/-- The `HamAt` input to Einstein transport identities. Last zero: no extra rescaling
of the momentum along the ray. -/
lemma ham (T : Set ℝ) : HamAt T t l.metric l.ξ (l.p t) (l.speed t) 0 := by
  refine ⟨h.cone.det, h.cone.ne, h.cone.null, h.dg.hasDerivWithinAt, ?_⟩
  rw [zero_smul, add_zero]
  exact h.dξ.hasDerivWithinAt

lemma reg : CAt 0 l.point t :=
  contDiffAt_zero.mpr ⟨{r | l.Valid r}, h.eventually, fun _ hv =>
    (dpoint hv).continuousAt.continuousWithinAt⟩

lemma regX : CAt 0 l.x t := h.reg.fst
lemma regξ : CAt 0 l.ξ t := h.reg.snd

lemma regG : CAt 0 l.metric t := (h.smooth.of_le (by decide)).comp t h.regX
lemma regP : CAt 0 l.p t := (grad4_cAt (k := 0) (h.smooth.of_le (by decide))).comp t h.regX

lemma regU : CAt 0 l.u t :=
  ((invTen_cAt h.cone.det).of_le (by decide)).comp t (f := l.metric) h.regG

lemma regK : CAt 0 l.k t := by
  have := h.regU; have := h.regξ
  change CAt 0 (fun r => mv (l.u r) (l.ξ r)) t
  polysmooth

lemma regSpeed : CAt 0 l.speed t := (contDiffAt_pi.mp h.regK 0).inv h.cone.time

end Valid

/-! ### The scalar rates -/

variable (l)

abbrev logFlux (p : X 4 × X 4) : ℝ := Real.log (flux (l.g p.1) p.2)

abbrev vel (r) := v l.g (l.x r) (l.ξ r)

abbrev fluxRate (r : ℝ) : ℝ := fderiv ℝ l.logFlux (l.point r) (l.vel r)
abbrev scale (r) := scaleRate l.f l.g (l.x r) (l.ξ r)
abbrev gr (r) := l.f.gainRate l.g (l.x r) (l.ξ r)

lemma gr_eq (r) : l.gr r = l.scale r - l.fluxRate r / 2 := rfl

variable {l}

namespace Valid
variable (h : l.Valid t)
include h

lemma regLog : CAt 2 l.logFlux (l.point t) :=
  (((h.cone.flux_sm.of_le (by decide)).comp (l.point t)
    (f := fun p : X 4 × X 4 => (l.g p.1, p.2))
      ((h.smooth.comp (l.point t) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd))).log
    h.cone.flux_pos.ne'

lemma dlog : HasDerivAt (l.logFlux ∘ l.point) (l.fluxRate t) t :=
  (h.regLog.diff (by decide)).hasFDerivAt.comp_hasDerivAt t h.dpoint

lemma regV : CAt 0 l.vel t := by
  have := h.regU; have := h.regP; have := h.regξ
  have hf : CAt 0 (fun r => freqDrift (l.u r) (l.p r) (l.ξ r)) t := by polysmooth
  exact h.regSpeed.smul (h.regK.prodMk hf)

lemma regFlux : CAt 0 l.fluxRate t :=
  ((h.regLog.fderiv_right (by decide)).comp t (f := l.point) h.reg).clm_apply h.regV

end Valid

namespace Calm
variable (h : l.Calm t)
include h

lemma cutC (hr : r ∈ l.I t) : l.Calm r :=
  ⟨h.cutV hr, fun _ hu => h.aux _ (uIcc_subset_uIcc left_mem_uIcc hr hu)⟩

lemma regA : CAt 0 l.a t := (h.aux t right_mem_uIcc).comp _ h.regX

lemma regScale : CAt 0 l.scale t := by
  have := h.regA
  have hv : CAt 0 (fun r => (l.vel r).1) t := h.regV.fst
  change CAt 0 (fun r => -(Raw.z (l.a r) ⬝ᵥ (l.vel r).1)) t
  polysmooth

lemma regGainRate : CAt 0 l.gr t := h.regScale.sub (h.regFlux.div_const 2)

/-- Take any primitive for the scale law. Used for pointwise rate estimates,
built even without a scale function on spacetime. -/
lemma ready : ∃ L, l.Ready L t := by
  have c : ContinuousOn (fun r => -l.scale r) (l.I t) :=
    fun _ hr => (h.cutC hr).regScale.continuousAt.neg.continuousWithinAt
  let f : C(l.I t, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp c⟩
  refine ⟨_, h, fun r hr => ((Ode.prim_deriv f r).hasDerivWithinAt).congr_deriv ?_⟩
  exact congrArg (fun r => -l.scale r) (Ode.clamp_mem hr)

end Calm

abbrev amp (l : Leg) (L : ℝ → ℝ) (r : ℝ) := gain l.g L l.s r l.z

lemma Valid.amp_eq (h : l.Valid t) (L : ℝ → ℝ) :
    l.amp L t = Real.exp (L l.s - L t + (l.logFlux (l.point l.s) - l.logFlux (l.point t))/2) := by
  have hz : rayFlux l.g l.s l.z = flux (l.metric l.s) (l.ξ l.s) := by
    simp only [metric, x, ξ, l.start_pose]; rfl
  rw [amp, gain, hz, Real.exp_add]
  congr 1
  change Real.sqrt (_ / flux (l.metric t) (l.ξ t)) = Real.exp ((Real.log _ - Real.log _)/2)
  rw [← Real.log_div h.start.cone.flux_pos.ne' h.cone.flux_pos.ne',
    Real.exp_half, Real.exp_log (div_pos h.start.cone.flux_pos h.cone.flux_pos)]

namespace Ready
variable (h : l.Ready L t)
include h

lemma cut (hr : r ∈ l.I t) : l.Ready L r :=
  have ss := uIcc_subset_uIcc left_mem_uIcc hr
  ⟨h.cutC hr, fun _ hu => (h.law _ (ss hu)).mono ss⟩

lemma amp_self : l.amp L l.s = 1 := by rw [h.start.amp_eq]; simp

lemma pos : 0 < l.amp L t := by rw [h.amp_eq]; exact Real.exp_pos _

/-- Generator of the scalar gain. -/
lemma d_amp (hr : r ∈ l.I t) :
    HasDerivWithinAt (l.amp L) (l.amp L r * l.gr r) (l.I t) r := by
  have hv := h.cutV hr
  have d : HasDerivWithinAt L (-l.scale r) (l.I t) r := h.law r hr
  have a := ((d.const_sub (L l.s)).add (((hv.dlog.hasDerivWithinAt).const_sub
    (l.logFlux (l.point l.s))).div_const 2)).exp
  rw [hv.amp_eq, l.gr_eq, sub_eq_add_neg (l.scale r), ← neg_div]
  rw [neg_neg] at a
  exact a.congr_of_mem (fun _ hu => (h.cutV hu).amp_eq L) hr

end Ready

/-! ### The amplitudes -/

variable (l)

abbrev eqn (j : Shape) := j.wave l.f l.g

/-- The displacement transport: fundamental matrix for wave principal amplitudes
on this ray in the slice half-density convention. -/
abbrev disp (j : Shape) (t) := R j l.f l.g l.s t l.z

/-- Gain-normalized transport. -/
def P (L : ℝ → ℝ) (j : Shape) (t : ℝ) := (l.amp L t)⁻¹ • l.disp j t

abbrev gen (j) (t) := Wave.gen (l.eqn j) (l.x t) (l.ξ t)

/-- Pure drifts, per affine parameter. -/
def drift (j : Shape) (t : ℝ) : (j.Idx → ℝ) → j.Idx → ℝ :=
  match j with
  | .x => xDrift (l.u t) (l.a t) (Raw.C (l.metric t) (l.u t) (l.p t) (l.a t)) (l.ξ t)
  | .c => cDrift (l.metric t) (l.u t) (l.a t) (Raw.C (l.metric t) (l.u t) (l.p t) (l.a t)) (l.ξ t)
  | .red => eDrift (l.metric t) (l.u t) (l.p t) (l.a t) (l.ξ t)

private abbrev coef (j) (t) :=
  Wave.bmat (l.eqn j) true t (Wave.traj (l.eqn j).prin true l.s t l.z)

lemma prin (j : Shape) (y) : (l.eqn j y).p = Wave.wpOf (l.G y) :=
  by cases j <;> rfl

variable {l}

/-- Identify the coefficient used in constructing Wave.transport as our generator.
No regularity of lower-order coefficients is needed. -/
private lemma Valid.coef_eq (h : l.Valid t) (j : Shape) : l.coef j t = l.gen j t := by
  obtain ⟨_, eq⟩ := Wave.RayPath.of_ray (q := (l.eqn j).prin) h.flows fun _ hr =>
    Wave.MatchesWP.of_eq (h.cutV hr).temporal (Eventually.of_forall (l.prin j))
  unfold coef Wave.bmat
  rw [eq _ right_mem_uIcc]
  dsimp only
  rw [l.prin, Wave.cov, h.temporal.temporal.root_wpOf]
  rfl

lemma Valid.gen_mul (h : l.Valid t) (j : Shape) (w : j.Idx → ℝ) :
    l.gen j t *ᵥ w = l.speed t • l.drift j t w + l.gr t • w := by
  have hg : CAt 1 l.g (l.x t) := h.smooth.of_le (by decide)
  have ht := h.temporal.temporal
  have c := h.cone
  cases j with
  | x => exact l.f.gen_xWave hg ht c.ne c.null w
  | c => exact l.f.gen_cWave hg ht c.ne c.null w
  | red => exact l.f.gen_eWave hg ht c.ne c.null w

lemma Calm.drift_reg (h : l.Calm t) (j : Shape) (w : j.Idx → ℝ) :
    CAt 0 (fun t => l.drift j t w) t := by
  have := h.regG; have := h.regU; have := h.regP; have := h.regA; have := h.regξ
  cases j <;> dsimp only [drift] <;> polysmooth

lemma Calm.gen_mul_reg (h : l.Calm t) (j : Shape) (w : j.Idx → ℝ) :
    CAt 0 (fun t => l.gen j t *ᵥ w) t :=
  ((h.regSpeed.smul (h.drift_reg j w)).add
    (h.regGainRate.smul contDiffAt_const)).congr_of_eventuallyEq
    (h.toValid.eventually.mono fun _ hv => hv.gen_mul j w)

lemma Calm.gen_reg (h : l.Calm t) (j : Shape) : CAt 0 (l.gen j) t := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => ?_
  simpa using contDiffAt_pi.mp (h.gen_mul_reg j (Pi.single k 1)) i

private lemma coeff_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ → E} {s t : ℝ}
    (A : E →L[ℝ] F →L[ℝ] F) (h : COn 0 B (uIcc s t)) : Ode.Coeff (A ∘ B) s t :=
  fun u hu => A.contDiff.contDiffAt.comp u (h u hu)

/-- ODE in displacement normalization. We don't assume regularity
of the potential; use coefficient regularity directly. -/
lemma Calm.d_disp (h : l.Calm t) (j : Shape) :
    HasDerivAt (l.disp j) (l.gen j t * l.disp j t) t := by
  rw [← h.coef_eq]
  have c := coeff_comp (B := l.coef j) (s := l.s) (t := t)
    (Matrix.mulRealCLM (p := j.Idx)) (fun _ hr =>
      let hc := h.cutC hr
      (hc.gen_reg j).congr_of_eventuallyEq (hc.toValid.eventually.mono fun _ hv => hv.coef_eq j))
  exact (c.flows 1).hasDerivAt

lemma Calm.d_disp_mul (h : l.Calm t) (j : Shape) (w : j.Idx → ℝ) :
    HasDerivAt (fun t => l.disp j t *ᵥ w) (l.gen j t *ᵥ (l.disp j t *ᵥ w)) t := by
  rw [Matrix.mulVec_mulVec]
  exact (Matrix.mulVecRealCLM.flip w).hasFDerivAt.comp_hasDerivAt _ (h.d_disp j)

def pureGen (l : Leg) (j : Shape) (t : ℝ) := l.gen j t - l.gr t • 1

lemma Valid.pure (h : l.Valid t) (j : Shape) (w : j.Idx → ℝ) :
    l.pureGen j t *ᵥ w = l.speed t • l.drift j t w := by
  rw [pureGen, Matrix.sub_mulVec, h.gen_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    add_sub_cancel_right]

lemma disp_self (l : Leg) (j : Shape) : l.disp j l.s = 1 := Wave.transport_self ..

namespace Ready
variable (h : l.Ready L t)
include h

lemma P_self (j) : l.P L j l.s = 1 := by rw [P, h.amp_self, inv_one, one_smul, l.disp_self]

/-- ODE after stripping scalar gain. -/
lemma d_P (j : Shape) (w : j.Idx → ℝ) (hr : r ∈ l.I t) :
    HasDerivWithinAt (fun v => l.P L j v *ᵥ w)
      (l.speed r • l.drift j r (l.P L j r *ᵥ w)) (l.I t) r := by
  have hu := h.cut hr
  rw [← hu.pure]
  simp only [P, Matrix.smul_mulVec]
  have ne := hu.pos.ne'
  refine (((h.d_amp hr).inv ne).smul (hu.d_disp_mul j w).hasDerivWithinAt).congr_deriv ?_
  rw [Matrix.mulVec_smul, pureGen, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Pi.inv_apply]
  match_scalars <;> field_simp

/-- Uniqueness for gain-normalized transport. -/
lemma unique (j : Shape) (w : j.Idx → ℝ) (W : ℝ → j.Idx → ℝ)
    (init : W l.s = w)
    (sol : ∀ r ∈ l.I t, HasDerivWithinAt W (l.speed r • l.drift j r (W r)) (l.I t) r) :
    W t = l.P L j t *ᵥ w := by
  have c := coeff_comp (B := l.pureGen j) (s := l.s) (t := t) Matrix.mulVecRealCLM (fun _ hr =>
    let hu := h.cut hr
    (hu.gen_reg j).sub (hu.regGainRate.smul contDiffAt_const))
  rw [c.eq_prop_apply (f := W), c.eq_prop_apply (f := fun r => l.P L j r *ᵥ w), init, h.P_self,
    Matrix.one_mulVec]
  · exact fun _ hr => (h.d_P j w hr).congr_deriv ((h.cut hr).pure j _).symm
  · exact fun _ hr => (sol _ hr).congr_deriv ((h.cut hr).pure j _).symm

lemma pureJ (w : X 4) :
    l.P L .red t *ᵥ symJ (l.metric l.s) (l.ξ l.s) w =
      symJ (l.metric t) (l.ξ t) (l.P L .x t *ᵥ w) := by
  symm
  refine h.unique .red _ (fun r => symJ (l.metric r) (l.ξ r) (l.P L .x r *ᵥ w))
    (by rw [h.P_self, Matrix.one_mulVec]) ?_
  intro r hr
  have d := ((h.cut hr).ham (l.I t)).symJ_deriv (a := l.a r) (μ := 0)
    (v := fun r => l.P L .x r *ᵥ w) (by rw [zero_smul, add_zero]; exact h.d_P .x w hr)
  rw [add_zero, zero_smul, add_zero] at d
  exact d

lemma pureC (w : Ten ℝ) :
    cRead (l.metric t) (l.ξ t) (l.P L .red t *ᵥ w) =
      l.P L .c t *ᵥ cRead (l.metric l.s) (l.ξ l.s) w := by
  refine h.unique .c _ (fun r => cRead (l.metric r) (l.ξ r) (l.P L .red r *ᵥ w))
    (by rw [h.P_self, Matrix.one_mulVec]) ?_
  intro r hr
  have d := ((h.cut hr).ham (l.I t)).symC_deriv (a := l.a r) (μ := 0)
    (h := fun r => l.P L .red r *ᵥ w) (by rw [zero_smul, add_zero]; exact h.d_P .red w hr)
  rw [add_zero, zero_smul, add_zero] at d
  exact d

lemma kernel {w : Ten ℝ} (hw : cRead (l.metric l.s) (l.ξ l.s) w = 0) :
    cRead (l.metric t) (l.ξ t) (l.P L .red t *ᵥ w) = 0 := by
  rw [h.pureC, hw, Matrix.mulVec_zero]

end Ready

/-! ### Screen readout -/

abbrev parallel (l : Leg) (t) := Ray.transport l.G 0 l.s t l.z

def screenV (l : Leg) (e : Basis2 ℝ) (t : ℝ) : Basis2 ℝ :=
  fun i => (l.parallel t).mv (e i)

lemma screen_self (l : Leg) (e) : l.screenV e l.s = e := by
  funext i
  simp [screenV, parallel]

namespace Valid
variable (h : l.Valid t)
include h

lemma k_parallel : (l.parallel t).mv (l.k l.s) = l.k t := by
  rw [← l.velocity_eq, ← l.velocity_eq t, l.start_pose]
  exact h.flows.transport_velocity_null

lemma iso (v w : X 4) : bil (l.metric t) ((l.parallel t).mv v) ((l.parallel t).mv w) =
    bil (l.metric l.s) v w := by
  change (l.G (l.x t)).bil _ _ = (l.G (l.x l.s)).bil v w
  rw [← Mat.pull_bil, h.flows.transport_iso]
  simp only [x, l.start_pose]

lemma dot (w : X 4) : l.ξ t ⬝ᵥ w = bil (l.metric t) (l.k t) w := by
  ein_tensor [k, mv, bil, dotProduct] with [h.cone.inv]

lemma screen {e} (he : Screen (l.metric l.s) (l.ξ l.s) e) :
    Screen (l.metric t) (l.ξ t) (l.screenV e t) := by
  constructor
  · intro i
    unfold screenV
    rw [h.dot, ← h.k_parallel, h.iso, ← h.start.dot, he.ker]
  · exact fun _ _ => (h.iso ..).trans (he.ortho ..)

lemma parallel_spin (e : Basis2 ℝ) (hr : r ∈ l.I t) :
    ∃ de, HasDerivWithinAt (l.screenV e) de (l.I t) r ∧
      spin (l.metric r) (l.u r) (l.p r) (l.speed r • l.ξ r) (l.screenV e r) de = 0 := by
  have hbase := (h.cutV hr).flows.good.base
  rw [(h.cutV hr).tick, l.velocity_eq] at hbase
  have d := h.flows.parallel
  unfold Coord.Parallel Coord.CovAt at d
  let de (i : Fin 2) :=
    0 - (conn l.G (l.x r) (l.speed r • l.k r)).mv (l.screenV e r i)
  refine ⟨de, hasDerivWithinAt_pi.mpr (fun i => ?_), ?_⟩
  · unfold de
    rw [← hbase]
    exact d (e i) r hr
  · unfold spin de
    rw [mv_smul, conn_eq]
    ein_tensor [k, bil, Mat.mv, dotProduct]

end Valid

namespace Ready
variable (h : l.Ready L t)
include h

/-- Exact TT conservation on the constraint kernel (after stripping gain).
Read on a parallel screen frame. This is a constant because spin is zero. -/
lemma pureRead {e w} (he : Screen (l.metric l.s) (l.ξ l.s) e)
    (hw : cRead (l.metric l.s) (l.ξ l.s) w = 0) :
    readTT (l.screenV e t) (l.P L .red t *ᵥ w) = readTT e w := by
  let W r := l.P L .red r *ᵥ w
  have d r (hr : r ∈ l.I t) :
      HasDerivWithinAt (fun r => readTT (l.screenV e r) (W r)) 0 (l.I t) r := by
    obtain ⟨de, d, s⟩ := h.parallel_spin e hr
    have hu := h.cut hr
    have d' := (hu.ham (l.I t)).readTT_deriv (a := l.a r) (h := W) (μ := 0)
      (by rw [zero_smul, add_zero]; exact h.d_P _ _ hr) (hu.kernel hw) d
      (mem_of_superset self_mem_nhdsWithin fun _ hv => (h.cut hv).screen he) hr
    rw [s, ttDrift, mul_zero, zero_smul, zero_smul, add_zero] at d'
    exact d'
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d
    (fun _ _ => by simp) (convex_Icc ..) left_mem_uIcc right_mem_uIcc
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, l.screen_self, W, h.P_self,
    Matrix.one_mulVec]
    using hm

lemma conserved {w v}
    (hw : cRead (l.metric l.s) (l.ξ l.s) w = 0)
    (hv : cRead (l.metric l.s) (l.ξ l.s) v = 0) :
    deWitt (l.u t) (l.P L .red t *ᵥ w) (l.P L .red t *ᵥ v) =
      deWitt (l.u l.s) w v := by
  have c := h.cone
  have b := h.start.cone
  obtain ⟨_, he⟩ := b.screen
  rw [deWitt_screen c.inv c.pair (h.screen he) (h.kernel hw) (h.kernel hv),
    h.pureRead he hw, h.pureRead he hv, deWitt_screen b.inv b.pair he hw hv]

lemma pureFlag :
    Flag (l.metric l.s) (l.metric t) (l.ξ l.s) (l.ξ t) (l.parallel t)
      1 (l.P L .red t) (l.P L .c t) (l.P L .x t) :=
  ⟨h.start.cone, h.cone, h.pureC, h.pureJ, h.screen,
    fun he hw => by rw [one_smul]; exact h.pureRead he hw,
    fun hw hv => by rw [one_pow, one_mul]; exact h.conserved hw hv⟩

lemma amp_P (j) : l.amp L t • l.P L j t = l.disp j t := smul_inv_smul₀ h.pos.ne' _

/-- Integrated forward Lyapunov estimates in the same normalization. -/
lemma pureDrops (hst : l.s ≤ t) {n : NormsF} {σ : ℝ}
    (hn : ∀ r ∈ l.I t, CAt 1 n (l.x r))
    (hd : ∀ r ∈ l.I t, Decay l.f l.g n (l.x r) σ) :
    Drops (n (l.x l.s)) (n (l.x t)) (Real.exp (σ * (t - l.s))) (l.P L .c t) (l.P L .x t) := by
  have bound (j : Lyapunov.Side) (w : X 4) (W : ℝ → X 4) (hw : W l.s = w)
      (d : ∀ r ∈ l.I t, HasDerivWithinAt W
        (l.speed r • j.drift l.f l.g (l.x r) (l.ξ r) (W r)) (l.I t) r) :
      quad (j.norm (n (l.x t))) (W t) ≤
        Real.exp (σ * (t - l.s)) ^ 2 * quad (j.norm (n (l.x l.s))) w := by
    rw [← hw]
    refine Lyapunov.drop (ξ := l.ξ) j hst ?_ (fun _ hr => (hn _ hr).diff le_rfl) hd d
    exact fun _ hr =>
      let hu := h.cut hr
      ⟨hu.cone.null, hu.cone.time, hu.dx.hasDerivWithinAt⟩
  constructor
  · exact fun w => bound .c w (fun r => l.P L .c r *ᵥ w) (by rw [h.P_self, Matrix.one_mulVec])
      (fun _ hr => h.d_P .c w hr)
  · exact fun w => bound .x w (fun r => l.P L .x r *ᵥ w) (by rw [h.P_self, Matrix.one_mulVec])
      (fun _ hr => h.d_P .x w hr)

end Ready

end Leg

lemma Leg.calm (l : Leg) {D} {t}
    (h : Ray.Segment l.G l.s t l.z D) (hf : COn 0 l.f.a D) : l.Calm t :=
  ⟨⟨h.flows⟩, fun _ hr => hf _ ((h.mono hr).mem)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

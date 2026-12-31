module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver.Kinematics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthAffine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymBootstrap

/-!
# Real phase geometry of a dark probe

We have a ray with linearization, guaranteeing the recipe in `Flare`
makes sense all along. Here we verify the resulting phase (eikonal
and density equations to high accuracy) and prepare the kinematic
bounds for using the phase on a tube. See `Quiver` for final assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false
noncomputable section

namespace Quiver
open StableAttractors.Extensions
open scoped Dominance Est EvRW Price VDom

open _root_.Filter Topology PS Packet Fifth
open scoped EstAuto SymbolEst.Linear Accelerate FastAdditive

/-! ## Local time bootstrap -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem time_drift [Epoch] {x : ℋ (ℝ → Y)} {d ℓ : ℝ} {t : ℋ ℝ}
    (hd : 0 ≤ d) (h : Field d ℓ (t, x t))
    (hx : Ev (∀ᶠ u in 𝓝 t, HasDerivAt x (wind (u, x u)) u)) :
    K.Wander (2*d) (-d) x t := by
  refine Gauge.Drift.bootstrap_deriv (g := fun u => wind (u, x u)) hx ?_
  intro n _ hn
  est [h.wind_sym]

theorem time_linear {x : ℋ (ℝ → E)} {A : ℋ (ℝ → E →L[ℝ] E)}
    {d m : ℝ} {t : ℋ ℝ} (hx : K.Bd m (x t)) (ha : K.Sym d d A t)
    (he : Ev (∀ᶠ u in 𝓝 t, HasDerivAt x (A u (x u)) u)) :
    K.Sym d m x t := by
  suffices h : K.Wander d m x t from h.sym hx.dom
  refine Gauge.Drift.bootstrap_deriv (g := fun u => A u (x u)) he ?_
  intro n _ hn
  est [hn.sym hx.dom]

end

/-! ## Running levels

Extract the local frequency exponent from the exponential in time.
The bias (detection-time adjustment) doesn't change the final level. -/

section
variable [Epoch] {P : Probe} {t : ℋ ℝ}

theorem start [Ladder] (ht : ordinary.Dom t 1) : Level t q :=
  ⟨by price, le_rfl, by simpa using exp_zero ht⟩

theorem finish [Ladder] [ProbeGeometry] (ht : ordinary.Dom (t-probeEnd) 1) :
    Level t (q-j) := by
  refine ⟨le_rfl, by price, ?_⟩
  let r : ℝ := (s-1/2)*j
  have hs : ordinary.Dom (t - r * Real.log K.val) 1 := by
    unfold r
    vdom [ProbeGeometry.bias, ht]
  have he : Ev (Real.exp (t - r*Real.log K.val) = Real.exp t / K.val^r) := by
    evt []
    rw [Real.exp_sub, Real.rpow_def_of_pos K.pos, mul_comm r]
  have hmag := exp_zero hs
  evrw [he] at hmag
  dominance +zeta only [hmag]

/-- Interior times (enough for local identities). -/
abbrev Air (P : Probe) (t : ℋ ℝ) :=
  Ev (t ∈ interior (probeWindow P))

theorem Air.mem (ht : Air P t) : Ev (t ∈ probeWindow P) :=
  ht.mono fun h => interior_subset h

theorem safe_air (h : Safe P t) : Air P t :=
  h _ (by simp only [sub_self]; exact .zero)

theorem end_safe [ProbeGeometry] (P : Probe) : Safe P probeEnd := by
  intro u hu
  have hq : 0 < q := Epoch.tiny_pos _
  have pf := ProbeGeometry.flight P
  have h₁ : Ev (|u-probeEnd| < probeStop P - probeEnd) := by
    dominance only [hu, hq, pf.room, pf.stop.mono (fun h => sub_nonneg.mpr h.le)]
  have h₂ : Ev (|u-probeEnd| < 1) := by dominance
  evt [h₁, h₂, pf.late (-(2*Δ)+1)]
  rw [probeWindow, interior_Icc]
  constructor <;> price

theorem end_air [ProbeGeometry] (P : Probe) : Air P probeEnd := safe_air (end_safe P)

theorem Air.bd [ProbeGeometry] (ht : Air P t) : K.Bd 0 t :=
  ProbeGeometry.time ht.mem

theorem Air.level [Ladder] [ProbeGeometry] (ht : Air P t) :
    ∃ ℓ, Level t ℓ := by
  have hl : Ev (Real.exp (-(2*Δ)) ≤ Real.exp t) :=
    ht.mem.mono fun h => Real.exp_le_exp.mpr h.1
  have hr : Ev (Real.exp t ≤ Real.exp (probeStop P)) :=
    ht.mem.mono fun h => Real.exp_le_exp.mpr h.2
  have hm : K.Mag ((s-1/2)*j) (Real.exp (probeStop P)) := by
    simpa using (finish (ProbeGeometry.flight P).span).exp
  have hm' : K.Modt (Real.exp t) := by dominance only [hr, hm]
  obtain ⟨a, ha⟩ := hm'.mag (by dominance only [hl])
  have ha₁ : 0 ≤ a := by dominance only [ha, hl]
  have ha₂ : a ≤ (s-1/2)*j := by dominance only [ha, hr, hm]
  have hs : 0 < s-1/2 := by price
  refine ⟨q - a/(s-1/2), ?_, ?_, ?_⟩
  · exact sub_le_sub_left ((div_le_iff₀ hs).mpr (by rwa [mul_comm])) _
  · exact sub_le_self _ (by positivity)
  · rwa [sub_sub_cancel, mul_div_cancel₀ _ hs.ne']

/-! ## Ray and linearized flow

* `center`: ray with launch-normalized momentum (even as it travels).
* `probe_field`: uniform Hamiltonian estimates in a thin tube, by
  the geometry of the probe patch and the Hamiltonian calculus.
* `shift`: linear displacement from horizontal detector perturbation.
  Its two blocks correspond to `R, S` of the probe.
-/

section
variable [Cur]

def center (P : Probe) (t : ℝ) : W := (t, probeDim P t)

theorem center_p (P : Probe) (t : ℝ) :
    charge • (probeDim P t).2 = (probeRay P t).2 := by
  simp [probeDim, Ray.dil, ← charge_inv, smul_inv_smul₀ charge_ne]

theorem center_inflate (P : Probe) (t : ℝ) :
    inflate (center P t) = probePoint P t := by
  rw [center, inflate]
  exact Prod.ext rfl (center_p P t)

end

section
variable {ℓ : ℝ}

theorem dim_mag [ProbeGeometry] (ht : Air P t) (h : Level t ℓ) :
    K.Mag (ℓ-q) (probeDim P t).2 := by
  have hev : Ev (Real.exp (-κ*t) = Real.exp t ^ (-κ)) := by
    evt []
    rw [← Real.exp_mul, mul_comm]
  have he : -κ*((s-1/2)*(q-ℓ)) = ℓ-q := by
    rw [s, add_sub_cancel_left]
    field_simp [κ_pos.ne']
    ring
  have hm : K.Mag (ℓ-q) (Real.exp (-κ*t)) := by
    evrw [hev]
    dominance only [h.exp, he]
  obtain ⟨_, _, hr, hl, _⟩ := (ProbeGeometry.flight P).patch t ht.mem
  have hv : ordinary.Dom ((probeDim P t).2 0) ‖(probeDim P t).2‖ := by vdom []
  dominance only [hv, hm, hr, hl]

theorem ray_mag [ProbeGeometry] (ht : Air P t) (h : Level t ℓ) :
    K.Mag ℓ (probeRay P t).2 := by
  simp_rw [← center_p]
  dominance only [dim_mag ht h]

end

theorem probe_field [Ladder] [ProbeGeometry] [FlightFilm] {ℓ : ℝ} {w : ℋ W}
    (ht : Air P t) (h : Level t ℓ)
    (hw : K.Bd (-0.01*q) (w - center P t)) :
    Field j ℓ w := by
  have hZ : K.Bd (-0.01*q) ((inflate w).1 - (probePoint P t).1) ∧
      K.Bd (0.99*q) ((inflate w).2 - (probePoint P t).2) := by
    simp_rw [← center_inflate, ← inflateL_apply, ← Prod.fst_sub, ← Prod.snd_sub, ← map_sub,
      inflateL_apply]
    dsimp only [inflate]
    constructor <;> est
  have hm : K.Mag ℓ (probePoint P t).2 := ray_mag ht h
  have hh : K.Mag ℓ (inflate w).2 := by dominance only [hZ.2, hm, h.lower]
  let U := patchAt _ ℓ hh h.lower h.upper
  refine field_patch _ U ?_ rfl (show z ≤ j by price) (show q-ℓ ≤ j by price [h.lower]) h.upper
  exact (FlightFilm.probe_patch P (P := U) ht.mem le_rfl hZ.1
    (dir_cv hm hZ.2 (by price [h.lower]))).1

theorem Air.field [Ladder] [ProbeGeometry] [FlightFilm] {ℓ : ℝ}
    (ht : Air P t) (h : Level t ℓ) :
    Field j ℓ (center P t) :=
  probe_field ht h (by simp only [sub_self]; exact .zero)

theorem Air.dim_deriv [ProbeGeometry] (ht : Air P t) :
    Ev (∀ᶠ u in 𝓝 t, HasDerivAt (probeDim P) (wind (center P u)) u) := by
  unfold Air at ht
  have hs := (ProbeGeometry.flight P).sol_dim
  evt [ht, hs]
  filter_upwards [isOpen_interior.mem_nhds ht] with u hu
  exact (hs.deriv u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)

theorem Air.center_drift [Ladder] [ProbeGeometry] [FlightFilm] (ht : Air P t) :
    K.Wander (2*j) (-j) (center P) t := by
  obtain ⟨ℓ, h⟩ := ht.level
  have hd : K.Wander (2*j) (-j) (probeDim P) t :=
    time_drift (by price) (ht.field h) ht.dim_deriv
  unfold center
  est

theorem Air.center_sym [Ladder] [ProbeGeometry] [FlightFilm] (ht : Air P t) :
    K.Sym (2*j) 0 (center P) t := by
  refine (ht.center_drift.kmono (by price : -j ≤ 0)).ksym ?_
  obtain ⟨ℓ, h⟩ := ht.level
  have hx := ((ProbeGeometry.flight P).patch t ht.mem).2.1
  have hp := dim_mag ht h
  unfold center
  vdom +splitProd [hx, hp, h.upper, ht.bd]

theorem Air.near (ht : Air P t) {f : ℋ (ℝ → Prop)}
    (h : ∀ u : ℋ ℝ, Air P u → Ev (f u)) :
    Ev (∀ᶠ u in 𝓝 t, f u) := by
  have h' : Ev (∀ u ∈ interior (probeWindow P), f u) :=
    Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr (h u)
  unfold Air at ht
  evt [h', ht]
  filter_upwards [isOpen_interior.mem_nhds ht] using h'

section
open Ray

variable [Cur]

def push (P : Probe) (t : ℝ) (v : X 3) : Y :=
  fderiv ℝ (flow (print0 false) 0 probeEnd t) (probeDim P probeEnd) (v, 0)

/-- Phase-space displacement on the linearized Lagrangian graph. -/
def shift (P : Probe) (t : ℝ) (v : X 3) : Y :=
  (((route P).R t).mv v, charge⁻¹ • ((route P).S t).mv v)

theorem push_eq (P : Probe) (t : ℝ)
    (h : Flows (print0 false) 0 probeEnd t (probeDim P probeEnd)) (v : X 3) :
    push P t v = shift P t v := by
  let F := flow (print0 false) 0 probeEnd t
  let y := probeDim P probeEnd
  have hd : DifferentiableAt ℝ F y := h.differentiableAt
  have h' := HasFDerivAt.comp (f := fun x => (x, y.2)) y.1 hd.hasFDerivAt
    ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1))
  rw [shift]
  dsimp only [route]
  rw [jac_mv, Mat.smul_mv, jac_mv, ← charge, inv_smul_smul₀ charge_ne]
  exact Prod.ext (DFunLike.congr_fun h'.fst.fderiv v).symm
    (DFunLike.congr_fun h'.snd.fderiv v).symm

end

section
open Ray
variable [ProbeGeometry]

theorem Air.sol (ht : Air P t) :
    Ev (Sol (print0 false) 0 (probeDim P) (Set.uIcc probeEnd t)) := by
  have hs := (ProbeGeometry.flight P).sol_dim
  evt [hs, ht.mem, (end_air P).mem] with hs ht he
  exact hs.mono (Set.uIcc_subset_Icc he ht)

theorem Air.push (ht : Air P t) : Ev (∀ v, push P t v = shift P t v) :=
  ht.sol.mono fun h => push_eq _ _ h.flows

theorem Air.lagrangian (ht : Air P t) :
    Ev (∀ v w, ((route P).S t).mv v ⬝ᵥ ((route P).R t).mv w =
      ((route P).S t).mv w ⬝ᵥ ((route P).R t).mv v) := by
  evt [ht.sol] with hs
  intro v w
  have h : omega (shift P t v) (shift P t w) = omega (v, (0:X 3)) (w, 0) := by
    simp_rw [← push_eq _ _ hs.flows]
    exact hs.flows.symplectic _ _
  simpa [shift, omega, taut, smul_dotProduct, sub_eq_zero, charge_ne] using h

end

section
variable [Ladder] [ProbeGeometry] [FlightFilm]

theorem Air.law (ht : Air P t) : Ev (Law (center P t)) :=
  let ⟨_, h⟩ := ht.level
  (ht.field h).law

theorem Air.push_deriv (ht : Air P t) :
    Ev (∀ v, HasDerivAt (fun u => Quiver.push P u v)
      (linear (center P t) (Quiver.push P t v)) t) := by
  evt [ht.sol, ht.law] with hs hl
  intro v
  rw [linear_eq _ hl]
  have h := hs.flows.deriv_fderiv_apply (v, 0)
  rw [hs.flow_eq] at h
  exact h

theorem Air.shift_deriv (ht : Air P t) :
    Ev (∀ v, HasDerivAt (fun u => shift P u v)
      (shear (center P t) (0, shift P t v)) t) := by
  have he : Ev (∀ᶠ u in 𝓝 t, ∀ v, Quiver.push P u v = shift P u v) :=
    ht.near (fun _ h => h.push)
  evt [he, ht.push_deriv] with he hd
  intro v
  rw [← he.self_of_nhds v]
  exact (hd v).congr_of_eventuallyEq (he.mono fun _ hu => (hu v).symm)

theorem Air.shift_sym (ht : Air P t) (v : X 3) :
    K.Sym (2*j) (4*j) (fun u => shift P u v) t := by
  apply time_linear (A := fun u => linear (center P u))
  · have he := ht.push.mono fun h => h v
    evrw [← he]
    unfold Quiver.push
    est [(ProbeGeometry.flight P).jac_bound _ _ (end_air P).mem ht.mem]
  · obtain ⟨_, h⟩ := ht.level
    est [(ht.field h).linear_sym, ht.center_drift]
  · exact ht.near (fun _ h => h.shift_deriv.mono (fun hd => hd v))

theorem Air.R (ht : Air P t) :
    K.Sym (2*j) (4*j) (route P).R t := by
  have he : Ev ((route P).R = fun u i k => (shift P u (axis (X 3) k)).1 i) := by
    evt []
    funext u i k
    exact (Mat.mv_axis_apply _ _ _).symm
  evrw [he]
  est [ht.shift_sym]

theorem Air.S (ht : Air P t) :
    K.Sym (2*j) (q+4*j) (route P).S t := by
  have he : Ev ((route P).S = fun u i k => charge * (shift P u (axis (X 3) k)).2 i) := by
    evt []
    funext u i k
    simp [shift, Mat.mv_axis_apply, mul_inv_cancel_left₀ charge_ne]
  evrw [he]
  est [ht.shift_sym]

omit [Ladder] [FlightFilm] in
theorem Air.det_lo (ht : Air P t) : K.Lo (-4*j) ((route P).R t).det :=
  (ProbeGeometry.flight P).spatial t ht.mem

omit [Ladder] [FlightFilm] in
theorem Air.det_ne (ht : Air P t) : Ev (((route P).R t).det ≠ 0) := ht.det_lo.ne_zero

theorem Air.inv (ht : Air P t) :
    K.Sym (20*j) (12*j) (fun u => ((route P).R u).inv) t := by
  have hb : K.Bd (12*j) ((route P).R t).inv :=
    (ht.R.kval.mat_inv ht.det_lo).mono (by norm_num; price)
  have hd : K.Wander (20*j) (-12*j) (route P).R t :=
    ht.R.drift.kpay (by price) (by price)
  exact hd.sym_mat_inv ht.det_ne hb.dom (by dominance)

theorem Air.det (ht : Air P t) :
    K.Sym (2*j) (12*j) (fun u => ((route P).R u).det) t :=
  ht.R.det.mono (by dominance)

theorem Air.jac_lo (ht : Air P t) : K.Lo (-6*j) ((route P).jacAmp t) := by
  unfold Route.jacAmp
  dominance only [ht.det_lo, ht.det.kval]

theorem Air.jac (ht : Air P t) :
    K.Sym (35*j) (2*j) (route P).jacAmp t := by
  have hs : K.Sym (2*j) (24*j) (fun u => ((route P).R u).det ^ 2) t := by
    est [ht.det]
  have hd : K.Wander (35*j) (-8*j) (fun u => ((route P).R u).det ^ 2) t :=
    hs.drift.kpay (by price) (by price)
  have he : Ev ((route P).jacAmp =
      fun u => (((route P).R u).det ^ 2) ^ (-(1/4 : ℝ))) := by
    evt []
    funext u
    rw [Route.jacAmp, ← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (sq_nonneg _), Real.rpow_neg (sq_nonneg _)]
    norm_num
  evrw [he]
  refine (hd.rpow ?_ ?_ _).mono ?_
  · dominance only [ht.det_lo]
  · exact ht.det_ne.mono fun hn => sq_pos_of_ne_zero hn
  · dominance only [ht.det_lo]

end

/-! ## Taking the real phase to second order

We record the identities used to verify the approximate eikonal,
transport velocity, and density on the wave tube. The first two
identities are sharp on axis; the error terms off axis will be
ordinary momentum-space Taylor remainders (using both position and
momentum deviations). The density law is just the log derivative of
the spatial determinant.
-/

def logDet (B : Route) (t : ℝ) : ℝ :=
  ((pd () B.R t).mm (B.R t).inv).tr

omit [Epoch] in
theorem rate_eq {B : Route} {t : ℝ}
    (h : CAt 1 B.R t) (hn : (B.R t).det ≠ 0) :
    B.rate t = -(logDet B t) / 2 := by
  have he : ((B.R t).inv.mm (pd () B.R t)).tr = logDet B t := by
    simp only [logDet, Mat.tr, Mat.mm_apply]
    rw [Finset.sum_comm]
    simp [mul_comm]
  have hne : (B.R t).dens ≠ 0 := by
    unfold Mat.dens
    positivity
  change deriv (fun u => (B.R u).dens⁻¹) t / (B.R t).dens⁻¹ = _
  have hd : DifferentiableAt ℝ (fun u => (B.R u).dens) t := by
    simpa [Mat.dens] using! (h.det.diff1.norm ℝ hn).sqrt (norm_ne_zero_iff.mpr hn)
  rw [deriv_fun_inv'' hd hne, ← pd_real _ t, pd_dens () h.diff1 hn, he]
  field_simp

theorem Air.rate [Ladder] [ProbeGeometry] [FlightFilm] (ht : Air P t) :
    K.Sym slack slack (route P).rate t := by
  have h : K.Sym slack slack (fun t => -(logDet (route P) t) / 2) t := by
    have h₁ : K.Sym (2*j) (4*j+2*j) (pd () (route P).R) t := ht.R.kpd _
    unfold logDet
    est [ht.inv, h₁]
  apply h.congr
  apply ht.near
  intro u hu
  evt [hu.R.uc 1 le_top, hu.det_ne] with hd hn
  exact rate_eq hd hn

section
variable [Cur]

def palm (P : Probe) (t : ℝ) (y : X 3) : W :=
  center P t + (0, shift P t y)

theorem palm_inflate (P : Probe) (t : ℝ) (y : X 3) :
    inflate (palm P t y) = (route P).point (t, y) := by
  simp only [inflate, palm, center, shift, Prod.fst_add, Prod.snd_add, add_zero, smul_add,
    center_p, smul_inv_smul₀ charge_ne]
  rfl

/-- Data needed for simultaneous verification at any label. -/
structure State (P : Probe) (t : ℝ) : Prop where
  reg : CAt 1 (route P).R t
  det : ((route P).R t).det ≠ 0
  sol : HasDerivAt (probeDim P) (wind (center P t)) t
  dshift (y) : HasDerivAt (fun u => shift P u y)
    (shear (center P t) (0, shift P t y)) t
  euler : Ray.taut (center P t).2 (wind (center P t)) = rad (center P t)

end

theorem Air.state [Ladder] [ProbeGeometry] [FlightFilm] (ht : Air P t) :
    Ev (State P t) := by
  evt [ht.R.uc 1 le_top, ht.det_ne, ht.dim_deriv, ht.shift_deriv,
    (ProbeGeometry.flight P).sol_dim, ht.mem] with hr hd hv hder hs hm
  exact ⟨hr, hd, hv.self_of_nhds, hder, (hs.good _ hm).taut_rhs⟩

namespace State
open Ray
variable [Cur] {t : ℝ} (h : State P t)
include h

theorem dx (y : X 3) :
    (route P).dx (t, y) =
    (wind (center P t)).1 + (shear (center P t) (0, shift P t y)).1 :=
  (h.sol.fst_val.add (h.dshift y).fst_val).deriv

theorem tau (y : X 3) :
    (route P).τ (t, y) = -charge *
      (rad (center P t) + omega (shift P t y) (wind (center P t)) +
       omega (shift P t y) (shear (center P t) (0, shift P t y)) / 2) := by
  have hΦ : (fun u => (route P).Φ (u, y)) = fun u =>
      charge * (((center P u).2.2 + (1/2 : ℝ) • (shift P u y).2) ⬝ᵥ (shift P u y).1) := by
    funext u
    rw [← smul_eq_mul, ← smul_dotProduct, smul_add, smul_comm charge]
    simp only [center, shift, center_p, smul_inv_smul₀ charge_ne]
    rfl
  have hp : (route P).p (t, y) =
      charge • ((center P t).2.2 + (shift P t y).2) := by
    simp only [center, shift, smul_add, center_p, smul_inv_smul₀ charge_ne]
    rfl
  have hd := h.dshift y
  have hd₀ : HasDerivAt (fun u => (center P u).2.2)
      (wind (center P t)).2 t := h.sol.snd_val
  have ha := hd₀.add (hd.snd_val.const_smul (1/2 : ℝ))
  have hb := (ha.dotProd hd.fst_val).const_mul charge
  simp only [Pi.add_apply, Pi.smul_apply] at hb
  rw [Route.τ, hΦ, hb.deriv, h.dx, hp, ← h.euler]
  simp [omega, taut, add_dotProduct, dotProduct_add]
  ring

end State

section
variable [Cur]

def column (P : Probe) (t : ℝ) (i : Fin 3) : W :=
  (0, shift P t (((route P).R t).inv.mv (axis (X 3) i)))

namespace State
variable {t : ℝ} (h : State P t)
include h

theorem density :
    logDet (route P) t = ∑ i, (shear (center P t) (column P t i)).1 i := by
  have he (y : X 3) :
      (shear (center P t) (0, shift P t y)).1 = (pd () (route P).R t).mv y := by
    have hd : HasDerivAt (fun u => ((route P).R u).mv y)
        (shear (center P t) (0, shift P t y)).1 t :=
      (h.dshift y).fst_val
    rw [← hd.deriv, ← pd_real, pd_mv () h.reg.diff1 (by fun_prop), pd_const, Mat.mv_zero,
      add_zero]
  simp [logDet, Mat.tr, column, he, ← Mat.mm_mv, Mat.mv_axis_apply]

theorem trace_eq (y : X 3) (hy : Law (palm P t y)) :
    (route P).g.div ((route P).point (t, y)) + (route P).trace (t, y) =
      ∑ i, (shear (palm P t y) (column P t i)).1 i := by
  have hc (i : Fin 3) :
      column P t i = (0, axis (X 3) i,
        charge⁻¹ • ((route P).Hess t).mv (axis (X 3) i)) := by
    simp [column, shift, Mat.mv_inv_mv h.det, Route.Hess, Mat.mm_mv]
  simp only [hc, hy.shear_col, palm_inflate, Mat.mv_axis_apply,
    Finset.sum_add_distrib, Route.trace]
  rw [Finset.sum_comm]
  rfl

end State
end

/-- A point in the tube: naming the time and displacement separately. -/
abbrev Spoke (P : Probe) (t : ℋ ℝ) (y : ℋ (X 3)) := InTube P (t, y)

theorem Spoke.air {y : ℋ (X 3)} (h : Spoke P t y) : Air P t := safe_air h.1

theorem Spoke.small {y : ℋ (X 3)} (h : Spoke P t y) : K.Bd (-0.41*q) y := h.2

variable [Ladder] [ProbeGeometry] [FlightFilm]

theorem Air.shift_bd (ht : Air P t) {a : ℝ} {y : ℋ (X 3)} (hy : K.Bd a y) :
    K.Bd (a+4*j) (shift P t y) := by
  unfold shift
  est [ht.R.kval, ht.S.kval, show K.Bd (-q) charge⁻¹ by dominance]

theorem Air.column_bd (ht : Air P t) (i) :
    K.Bd (16*j) (column P t i) := by
  have h₁ : K.Bd (12*j) (((route P).R t).inv.mv (axis (X 3) i)) := by est [ht.inv.kval]
  unfold column
  est [ht.shift_bd h₁]

namespace Spoke
variable {y : ℋ (X 3)} (h : Spoke P t y)
include h

theorem shift_small : K.Bd (-0.409*q) (shift P t y) :=
  (h.air.shift_bd h.small).mono (by price)

theorem step : K.Bd (-0.409*q) ((0 : ℝ), shift P t y) := by
  est [h.shift_small, show K.Bd (-0.409*q) (0 : ℋ ℝ) from .zero]

theorem along {ℓ : ℝ} (hl : Level t ℓ) (s : ℋ ℝ) (hs : K.Bd 0 s) :
    Field j ℓ (center P t + s • (0, shift P t y)) :=
  probe_field h.air hl (by simp only [add_sub_cancel_left]; est [h.step])

theorem field {ℓ : ℝ} (hl : Level t ℓ) :
    Field j ℓ (palm P t y) := by
  unfold palm
  simpa only [one_smul] using h.along hl 1 (by dominance)

theorem law : Ev (Law (palm P t y)) :=
  let ⟨_, hl⟩ := h.air.level
  (h.field hl).law

theorem ham_eq :
    Ev ((route P).g.ham ((route P).point (t, y)) = charge * rad (palm P t y)) := by
  evt [h.law] with hy
  simp only [scale_eq hy.data, palm_inflate, mul_inv_cancel_left₀ charge_ne]
  rfl

theorem ham_bd {ℓ : ℝ} (hl : Level t ℓ) :
    K.Bd ℓ ((route P).g.ham ((route P).point (t, y))) := by
  evrw [h.ham_eq]
  est [(h.field hl).rad_sym.kval]

theorem velocity (i : Fin 3) :
    K.Bd (-0.8*q) ((route P).dx (t, y) i -
      pd (.inr i) (route P).g.ham ((route P).point (t, y))) := by
  obtain ⟨_, hl⟩ := h.air.level
  let r : ℋ Y :=
    wind (palm P t y) - wind (center P t) - shear (center P t) (0, shift P t y)
  have hr : K.Bd (-0.8*q) r := (wind_taylor h.step (h.along hl)).mono (by price)
  have : K.Bd (-0.8*q) (-r.1 i) := by est
  refine this.congr ?_
  evt [h.law, h.air.state] with hy hs
  rw [hs.dx, ← palm_inflate]
  change _ = _ - pd _ nominal.ham _
  rw [← hy.fst]
  simp [r]; ring

theorem eikonal :
    K.Bd (-0.2*q) ((route P).τ (t, y) + (route P).g.ham ((route P).point (t, y))) := by
  obtain ⟨_, hl⟩ := h.air.level
  evrw [h.ham_eq]
  refine ((charge_bd.mul (rad_taylor h.shift_small (h.along hl))).mono (by price)).congr ?_
  evt [h.air.state] with hs
  rw [hs.tau, palm]
  ring

theorem tau_bd {ℓ : ℝ} (hl : Level t ℓ) : K.Bd ℓ ((route P).τ (t, y)) := by
  dominance only [h.ham_bd hl, h.eikonal, hl.lower]

theorem density :
    K.Bd (-0.3*q) ((route P).rate t +
      ((route P).g.div ((route P).point (t, y)) + (route P).trace (t, y)) / 2) := by
  obtain ⟨_, hl⟩ := h.air.level
  let A : ℋ (W →L[ℝ] Y) := shear (palm P t y) - shear (center P t)
  have hb : K.Bd (-0.4*q) A := (shear_step h.step (h.along hl)).mono (by price)
  have : K.Bd (-0.3*q) ((∑ i, (A (column P t i)).1 i) / 2) := by
    est [h.air.column_bd]
  refine this.congr ?_
  evt [h.air.state, h.law] with hs hy
  rw [rate_eq hs.reg hs.det, hs.trace_eq _ hy, hs.density]
  simp [A, Finset.sum_sub_distrib]
  ring

end Spoke

theorem Air.axis_grad (ht : Air P t) :
    Ev ((route P).grad (t, 0) =
      Ray.cov (print0 false ((route P).pole t).1) 0 ((route P).pole t).2) := by
  evt [ht.state, FilmKit.data] with hs hd
  have h0 : (route P).τ (t, 0) = -(nominal.ham ((route P).pole t)) := by
    rw [hs.tau]
    have he : shift P t 0 = 0 := by
      simp [shift]
    rw [he]
    simp [Ray.omega, Ray.taut, scale_eq hd, center_inflate,
      mul_inv_cancel_left₀ charge_ne]
    rfl
  simp [Route.grad, h0, Glass.ham, nominal, hd.tensor, Route.p, Ray.cov]
  rfl

end

/-! ## The quadric itself

The phase polynomial in spatial coordinates has symmetric Hessian
by the Lagrangian property. We also compute its full gradient. -/

section

variable {B : Route} {t : ℝ}

structure BaseData (B : Route) (t : ℝ) : Prop where
  center : CAt 1 B.center t
  pos : CAt 1 B.R t
  inv : CAt 1 (fun u => (B.R u).inv) t
  mom : CAt 1 B.S t
  det : (B.R t).det ≠ 0
  sym (v w : X 3) :
    (B.S t).mv v ⬝ᵥ (B.R t).mv w = (B.S t).mv w ⬝ᵥ (B.R t).mv v

namespace BaseData

theorem shift_det (hd : (B.R t).det ≠ 0) (y v : X 3) :
    B.label t (B.x (t, y) + v) = y + (B.R t).inv.mv v := by
  simp [Route.label, Route.x, add_assoc, Mat.mv_add, Mat.inv_mv_mv hd]

theorem left_det (hd : (B.R t).det ≠ 0) (y : X 3) :
    B.label t (B.x (t, y)) = y := by simpa using shift_det hd y 0

variable (h : BaseData B t)
include h

theorem quad (y v : X 3) :
    B.Φ (t, y + (B.R t).inv.mv v) = B.Φ (t, y) + v ⬝ᵥ B.p (t, y) + B.χ t v := by
  rw [dotProduct_comm v]
  simp only [Route.Φ, Route.p, Route.χ, Mat.mv_add, Mat.mv_inv_mv h.det, smul_add,
    add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_add]
  rw [h.sym ((B.R t).inv.mv v) y, Mat.mv_inv_mv h.det]
  ring

omit h in
theorem chi_eq (B : Route) (t : ℝ) :
    B.χ t = fun x => ((B.Hess t).clm x ⬝ᵥ x) / 2 := by
  funext x
  simp [Route.χ, Route.Hess, Mat.mm_mv]

theorem hess_sym (x v : X 3) :
    (B.Hess t).clm x ⬝ᵥ v = (B.Hess t).clm v ⬝ᵥ x := by
  simpa [Route.Hess, Mat.mm_mv, Mat.mv_inv_mv h.det] using
    h.sym ((B.R t).inv.mv x) ((B.R t).inv.mv v)

omit h in
theorem chi_diff (B : Route) (t : ℝ) (x : X 3) :
    DifferentiableAt ℝ (B.χ t) x := by
  rw [chi_eq]
  unfold dotProduct
  fun_prop

theorem dchi (x v : X 3) :
    fderiv ℝ (B.χ t) x v = (B.Hess t).clm v ⬝ᵥ x := by
  apply ((chi_diff B t x).along_line v).unique
  rw [chi_eq]
  have hl := hasDerivAt_affine x v 0
  convert! (((B.Hess t).clm.hasFDerivAt.comp_hasDerivAt _ hl).dotProd hl).div_const 2 using 1
  simp only [Function.comp_apply, zero_smul, add_zero]
  rw [h.hess_sym x]
  ring

-- Note orientation: differentiate j first; use Hessian symmetry, then take i derivative.

theorem ddchi (i j : Fin 3) :
    pd i (pd j (B.χ t)) 0 = B.Hess t i j := by
  have he : pd j (B.χ t) = dotCLM _ ((B.Hess t).clm (axis (X 3) j)) :=
    funext fun x => h.dchi x _
  rw [he, pd, ContinuousLinearMap.fderiv, dotCLM_apply]
  simp [dotProduct, Mat.mv_axis_apply]

theorem here_shift (y v : X 3) :
    B.here (B.pt (t, y) + X.cons 0 v) =
      (t, y + (B.R t).inv.mv v) := by
  simp [Route.here, Route.pt, shift_det h.det]

theorem here_center (y : X 3) : B.here (B.pt (t, y)) = (t, y) := by
  simpa using h.here_shift y 0

attribute [local est] CAt.mv

theorem Φ_reg (y : X 3) : CAt 1 B.Φ (t, y) := by
  unfold Route.Φ
  est [h.center, h.pos, h.mom]

theorem here_reg (y : X 3) : CAt 1 B.here (B.pt (t, y)) := by
  unfold Route.here Route.label
  have hc : CAt 1 (fun x : X 4 => x 0) (B.pt (t, y)) := by est
  have hi : CAt 1 (fun x => (B.R (x 0)).inv) (B.pt (t, y)) :=
    h.inv.comp (g := fun u => (B.R u).inv) _ hc
  have hh : CAt 1 (fun x => B.center (x 0)) (B.pt (t, y)) :=
    h.center.comp (g := B.center) _ hc
  est

theorem phi_diff (y : X 3) : DifferentiableAt ℝ B.phi (B.pt (t, y)) := by
  have hd := (h.Φ_reg y).diff1
  rw [← h.here_center] at hd
  exact hd.comp _ (h.here_reg y).diff1

theorem here_space (y v : X 3) :
    fderiv ℝ (fun x => (B.here x).2) (B.pt (t, y)) (X.cons 0 v) =
      (B.R t).inv.mv v := by
  apply ((h.here_reg y).diff1.snd.along_line _).unique
  simp_rw [← X.cons_smul, mul_zero, h.here_shift, Mat.mv_smul]
  exact hasDerivAt_affine _ _ _

theorem phi_space (y v : X 3) :
    fderiv ℝ B.phi (B.pt (t, y)) (X.cons 0 v) = v ⬝ᵥ B.p (t, y) := by
  apply ((h.phi_diff y).along_line _).unique
  simp_rw [← X.cons_smul, mul_zero, Route.phi, h.here_shift, h.quad, smul_dotProduct,
    smul_eq_mul]
  have hl : HasDerivAt (fun r : ℝ => r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have hc := (chi_diff B t _).hasFDerivAt.comp_hasDerivAt _ hl
  rw [h.dchi] at hc
  simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const (v ⬝ᵥ B.p (t, y))).const_add (B.Φ (t, y))).add hc)

theorem track (y : X 3) :
    HasDerivAt (fun u => B.pt (u, y)) (axis (X 4) 0 + X.cons 0 (B.dx (t, y))) t := by
  have hx : CAt 1 (fun u => B.x (u, y)) t := by
    unfold Route.x
    est [h.center, h.pos]
  rw [← X.cons_one_zero, ← X.cons_add, add_zero, zero_add]
  exact (hasDerivAt_id' t).xcons hx.diff1.hasDerivAt

theorem along_pt (y : X 3) : ∀ᶠ u in 𝓝 t, B.here (B.pt (u, y)) = (u, y) := by
  filter_upwards [h.pos.det.continuousAt.eventually_ne h.det] with u hu
  simp [Route.here, Route.pt, left_det hu]

theorem here_time (y : X 3) :
    pd 0 (fun x => (B.here x).2) (B.pt (t, y)) = -((B.R t).inv.mv (B.dx (t, y))) := by
  have hd := (h.here_reg y).diff1.snd.hasFDerivAt.comp_hasDerivAt _ (h.track y)
  have hd' : HasDerivAt (fun u => (B.here (B.pt (u, y))).2) 0 t :=
    (hasDerivAt_const t y).congr_of_eventuallyEq
      ((h.along_pt y).mono fun _ hu => congrArg Prod.snd hu)
  have he := hd.unique hd'
  rw [map_add, h.here_space] at he
  exact eq_neg_of_add_eq_zero_left he

theorem phi_time (y : X 3) :
    pd 0 B.phi (B.pt (t, y)) = B.τ (t, y) := by
  have hd := (h.phi_diff y).hasFDerivAt.comp_hasDerivAt (f := fun u => B.pt (u, y)) t (h.track y)
  have he : (fun u => B.Φ (u, y)) =ᶠ[𝓝 t] B.phi ∘ fun u => B.pt (u, y) :=
    (h.along_pt y).mono fun _ hu => congrArg B.Φ hu.symm
  rw [Route.τ, (hd.congr_of_eventuallyEq he).deriv, map_add, h.phi_space, dotProduct_comm,
    add_sub_cancel_right]
  rfl

theorem ok : B.Ok t where
  left := left_det h.det
  right x := by simp [Route.x, Route.label, Mat.mv_inv_mv h.det]
  shift := shift_det h.det
  quad := h.quad
  dot := h.here_time
  grad y i := by
    cases i using Fin.cases with
    | zero => exact h.phi_time y
    | succ i =>
      rw [pd, ← cons_axis, h.phi_space]
      simp [Route.grad, dotProduct]
  chi_const := by simp [Route.χ]
  chi_grad i := by simp [pd, h.dchi]
  chi_hess := h.ddchi
  jac_ne := by unfold Route.jacAmp; have := h.det; positivity

end BaseData

end

/-! ## Costs of the phase

In estimating the oscillations, exploit finer control of the first
derivatives, or subtract an affine function also (`via_affine`).
Apply these tools from `Fifth.Affine` on and near the tube,
in spacetime and in comoving coordinates. -/

section
variable [Epoch] [Ladder] [ProbeGeometry] [FlightFilm]
  {P : Probe} {t : ℋ ℝ}

theorem Air.cx (ht : Air P t) :
    K.Sym (2*j) 0 (fun u => ((route P).center u).1) t := by
  change K.Sym _ _ (fun u => (center P u).2.1) _
  est [ht.center_sym]

theorem Air.cp (ht : Air P t) :
    K.Sym (2*j) q (fun u => ((route P).center u).2) t := by
  change K.Sym _ _ (fun u => (probeRay P u).2) _
  simp_rw [← center_p]
  change K.Sym _ _ (fun u => charge • (center P u).2.2) _
  est [ht.center_sym]

theorem Air.ok (ht : Air P t) : Ev ((route P).Ok t) := by
  evt [ht.cx.uc 1 le_top, ht.cp.uc 1 le_top, ht.R.uc 1 le_top,
    ht.inv.uc 1 le_top, ht.S.uc 1 le_top, ht.det_ne, ht.lagrangian] with hx hp hr hi hs hd hl
  exact BaseData.ok ⟨hx.prodMk hp, hr, hi, hs, hd, hl⟩

theorem Air.regular (ht : Air P t) :
    Route.Regular (route P) t where
  time := ht.bd
  ok := ht.ok
  centerX := ht.cx.kcost (by price)
  centerP := ht.cp.kcost (by price)
  pos := by est [ht.R]
  inv := by est [ht.inv]
  mom := by est [ht.S]
  jac := by est [ht.jac]
  jacInv := by dominance only [ht.jac_lo]
  rate := ht.rate
  center_mag h := ray_mag ht h

namespace Spoke
variable {y : ℋ (X 3)} (h : Spoke P t y)
include h

theorem near :
    K.Bd (-0.4*q) ((route P).x (t, y) - ((route P).center t).1) := by
  simp only [Route.x, add_sub_cancel_left]
  est [h.air.R.kval, h.small]

theorem close :
    K.Bd (0.6*q) ((route P).p (t, y) - ((route P).center t).2) := by
  simp only [Route.p, add_sub_cancel_left]
  est [h.air.S.kval, h.small]

omit [Ladder] [FlightFilm] in
theorem time_sym :
    K.Sym (10*j) 0 (fun w : ZY => w.1) (t, y) := by
  apply Gauge.Drift.ksym
  · have hj : 0 < j := Epoch.tiny_pos _
    est
  · exact h.air.bd

omit [ProbeGeometry] [FlightFilm] in
theorem label_sym :
    K.Sym (10*j) (-4*j) (fun w : ZY => w.2) (t, y) := by
  apply Gauge.Drift.ksym
  · est
  · exact h.small.mono (by price)

omit h [Epoch] [Ladder] [ProbeGeometry] [FlightFilm] in
theorem at_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ℝ → E)} {d m : ℝ} (hf : K.Sym d m f t) (y : ℋ (X 3)) :
    K.Sym d m (fun w => f w.1) (t, y) := by
  est

theorem x_sym :
    K.Sym (10*j) 0 (route P).x (t, y) := by
  unfold Route.x
  est [at_pair h.air.cx y, h.air.R, h.label_sym]

theorem p_sym :
    K.Sym (10*j) q (route P).p (t, y) := by
  unfold Route.p
  est [at_pair h.air.cp y, h.air.S, h.label_sym]

theorem pt :
    K.Sym slack 0 (route P).pt (t, y) := by
  unfold Route.pt
  est [h.time_sym, h.x_sym]

theorem Φ :
    K.Sym (10*j) q (route P).Φ (t, y) := by
  unfold Route.Φ
  est [at_pair h.air.cp y, h.air.R, h.air.S, h.label_sym]

omit h [Epoch] [Ladder] [ProbeGeometry] [FlightFilm] in
theorem time_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ZY → E)} {d m : ℝ} {w : ℋ ZY} (hf : K.Sym d m f w) :
    K.Sym d (m+d) (fun v => deriv (fun u => f (u, v.2)) v.1) w := by
  refine (hf.kpd (.inl ())).congr ?_
  evt [hf.uc 1 le_top] with hu
  filter_upwards [hu.ev_nat] with v hv
  exact (pd_real _ _).symm.trans (pd_inl () hv.diff1).symm

theorem dx :
    K.Sym (10*j) (10*j) (route P).dx (t, y) :=
  (time_deriv h.x_sym).kmono (by price)

theorem tau : K.Sym slack q (route P).τ (t, y) := by
  have h₀ : K.Sym (10*j) (q+10*j) (route P).τ (t, y) := by
    unfold Route.τ
    est [time_deriv h.Φ, h.p_sym, h.dx]
  obtain ⟨_, hl⟩ := h.air.level
  exact (h₀.drift.kpay (by price) (by price)).ksym ((h.tau_bd hl).mono hl.upper)

theorem back : Ev ((route P).here ((route P).pt (t, y)) = (t, y)) := by
  evt [h.air.ok] with hok
  simp [Route.here, Route.pt, hok.left]

variable {x : ℋ (X 4)}

omit [Ladder] [ProbeGeometry] [FlightFilm] in
theorem timeshift (hx : K.Bd (-0.6*q) (x - (route P).pt (t, y))) :
    Safe P (x 0) := by
  intro u hu
  apply h.1
  have hq : 0 < q := Epoch.tiny_pos _
  have : K.Bd (-0.03*q) ((x - (route P).pt (t, y)) 0) := by vdom [hx, hq]
  change K.Bd _ (x 0 - t) at this
  vdom [this, hu]

omit h [Epoch] [Ladder] [ProbeGeometry] [FlightFilm] in
theorem at_head {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ℝ → E)} {d m : ℝ} (hf : K.Sym d m f (x 0)) :
    K.Sym d m (fun z => f (z 0)) x := by
  est

theorem here_drift (hx : K.Bd (-0.6*q) (x - (route P).pt (t, y))) :
    K.Wander slack (-(10*j)) (route P).here x := by
  have hb : K.Bd 0 x := by dominance only [hx, h.pt.kval]
  have ht := safe_air (h.timeshift hx)
  have hd : K.Sym (20*j) (12*j) (route P).here x := by
    unfold Route.here Route.label
    est [at_head ht.cx, at_head ht.inv]
  exact hd.drift.kpay (by price) (by price)

theorem here :
    K.Sym slack 0 (route P).here ((route P).pt (t, y)) := by
  apply ((h.here_drift (by simp only [sub_self]; exact .zero)).kmono (by price)).ksym
  evrw [h.back]
  est [h.air.bd, h.small]

theorem move_here (hx : K.Bd (-0.6*q) (x - (route P).pt (t, y))) :
    K.Bd (-0.59*q) ((route P).here x - (t, y)) := by
  have h₁ := hx.wander_lip (fun _ hz => h.here_drift hz)
  evrw [h.back] at h₁
  exact h₁.mono (by price)

theorem here_spoke (hx : K.Bd (-0.6*q) (x - (route P).pt (t, y))) :
    Spoke P ((route P).here x).1 ((route P).here x).2 :=
  ⟨h.timeshift hx, by vdom [h.move_here hx, h.small]⟩

theorem phi (hx : K.Bd (-0.6*q) (x - (route P).pt (t, y))) :
    K.Sym slack q (route P).phi x := by
  unfold Route.phi
  have hΦ : K.Sym (10*j) q (route P).Φ ((route P).here x) :=
    (h.here_spoke hx).Φ
  est [h.here_drift hx]

theorem phi_pt :
    K.Sym slack q (route P).phi ((route P).pt (t, y)) :=
  h.phi (by simp only [sub_self]; exact .zero)

theorem move_p (hx : K.Bd (-0.6*q) (x - (route P).pt (t, y))) :
    K.Bd (0.42*q) ((route P).p ((route P).here x) - (route P).p (t, y)) := by
  have hh (z : ℋ (X 4)) (hz : K.Bd (-0.6*q) (z - (route P).pt (t, y))) :
      K.Sym slack q (fun x => (route P).p ((route P).here x)) z := by
    have hp : K.Sym (10*j) q (route P).p ((route P).here z) :=
      (h.here_spoke hz).p_sym
    est [h.here_drift hz]
  have h₁ := hx.wander_lip (fun z hz => (hh z hz).drift)
  evrw [h.back] at h₁
  exact h₁.mono (by price)

theorem carrier {ℓ : ℝ} (hl : Level t ℓ) :
    K.Sym ℓ 0 (fun x => osc ((route P).phi x)) ((route P).pt (t, y)) := by
  have hm : K.Bd ℓ ((route P).p (t, y)) := by
    dominance only [h.close, h.air.regular.center_mag hl, hl.lower]
  apply Gauge.Drift.kcis
  apply via_gradient h.phi_pt.drift _ (by price [hl.lower]) (by price [hl.lower])
  intro i
  evrw [h.air.ok.mono fun hok => hok.grad y i]
  unfold Route.grad
  est [h.tau_bd hl]

theorem localize (hx : K.Bd (-0.6*q) (x - (route P).pt (t, y))) :
    K.Sym (0.51*q) 0
      (fun x => osc ((route P).phi x - x ⬝ᵥ (route P).grad (t, y))) x :=
  (affine_near (fun _ hz => (h.phi hz).drift)
    (h.air.ok.mono fun hok => hok.grad y) hx (by price) (by price) (by price)).kcis

theorem envelope :
    K.Sym (0.61*q) 0
      (fun x => osc ((route P).phi (X.cons t x) - x ⬝ᵥ ((route P).center t).2))
      ((route P).x (t, y)) := by
  let f : ℋ (X 3 → ℝ) := fun x => (route P).phi (X.cons t x)
  have hd : K.Wander slack q f ((route P).x (t, y)) :=
    Gauge.Drift.comp (f := X.cons t) h.phi_pt.drift (by est)
  apply Gauge.Drift.kcis
  apply via_affine hd _ (by price) (by price)
  intro i
  have eq : Ev (pd i f ((route P).x (t, y)) = (route P).p (t, y) i) := by
    evt [h.phi_pt.uc.diff le_top, hd.uc.diff le_top, h.air.ok] with hφ hf hok
    rw [← X.cons_succ ((route P).τ (t, y)) ((route P).p (t, y)) i]
    change _ = (route P).grad (t, y) _
    rw [← hok.grad, pd, pd]
    apply (hf.along_line _).unique
    simpa only [← cons_axis, Route.pt, ← X.cons_smul, mul_zero, ← X.cons_add, add_zero]
      using hφ.along_line (axis (X 4) i.succ)
  evrw [eq]
  vdom [h.close]

theorem bend {v : ℋ (X 3)} (hv : K.Bd (-0.6*q) v) :
    K.Sym (0.51*q) 0 ((route P).χ t) v := by
  unfold Route.χ
  est [h.air.inv.kval.dom, h.air.S.kval.dom]

theorem bend_time {v : ℋ (X 3)} (hv : K.Bd (-0.6*q) v) :
    K.Sym slack 0 (fun u => osc ((route P).χ u v)) t := by
  have hχ : K.Sym slack 0 (fun u => (route P).χ u v) t := by
    unfold Route.χ
    est [h.air.inv, h.air.S, hv.dom]
  exact hχ.drift.kcis

theorem phase : Route.Phase (route P) (t, y) where
  pt := h.pt
  p := h.p_sym.kcost (by price)
  τ := h.tau
  dx := by est [h.dx]
  here := h.here
  phi := h.phi_pt
  near := h.near.mono (by price)
  close := h.close.mono (by price)
  carrier hl := h.carrier hl
  envelope := h.envelope
  localize hx := h.localize hx
  bend hv := h.bend hv
  bend_time hv := h.bend_time hv
  move hx := ⟨h.move_here hx, h.move_p hx⟩
  velocity := h.velocity
  eikonal := h.eikonal
  density := h.density

end Spoke

/-! ## Eulerian detector coordinates -/

omit [Epoch] [Ladder] [ProbeGeometry] [FlightFilm] in
theorem pole_pt (B : Route) (t : ℝ) : (B.pole t).1 = B.pt (t, 0) := by
  simp [Route.pole, Route.pt, Route.x, Ray.event]

theorem detector (P : Probe) (i : ℋ ℤ) (x : ℋ (X 4))
    (hx : K.Bd (-0.8*q) (x - fromPrint false i ((route P).pole probeEnd).1)) :
    K.Sym (0.7*q) 0 (detectOsc P i) x := by
  let b : ℋ Z4 := (route P).pole probeEnd
  let y : ℋ (X 4) := fromPrint false i b.1
  let a : ℋ (X 4) := printEu false b.1 b.2
  have h : Spoke P probeEnd 0 := ⟨end_safe P, .zero⟩
  have hd : Ev (∀ k, pd k (fun z => (route P).phi (toPrint false i z)) y = a k) := by
    evt [h.air.ok, h.air.axis_grad, Photo.data, h.phi_pt.uc.diff le_top,
      (Photo.to_reg false i y).uc.diff le_top] with hok hg he hφ hπ
    intro k
    dsimp only [y, b, a] at *
    rw [pd_comp k _ hπ]
    · simp only [he.to_from, printEu, ← he.jac_to false i, Mat.mv_apply, Mat.tp_apply,
        jac_apply, Axes.coord_pi, smul_eq_mul]
      simp only [pole_pt, hok.grad, hg]
    · rw [he.to_from, pole_pt]
      exact hφ
  have hm (z' : ℋ (X 4)) (hz' : K.Bd (-0.8*q) (z'-y)) :
      K.Wander slack q (fun x => (route P).phi (toPrint false i x)) z' := by
    have hz : K.Bd (-0.6*q) (toPrint false i z' - (route P).pt (probeEnd, 0)) := by
      have hf := hz'.wander_lip (fun u _ => Photo.to_reg false i u)
      have he : Ev (toPrint false i y = (route P).pt (probeEnd, 0)) := by
        evt [Photo.data] with he
        exact (he.to_from ..).trans (pole_pt ..)
      evrw [he] at hf
      exact hf.mono (by price)
    have hi : K.Wander slack (-slack) (toPrint false i) z' :=
      (Photo.to_reg false i z').kpay (by price) (by price)
    exact ((h.phi hz).comp (hi.fits (fun _ => by dominance only))).drift
  have hsub : K.Wander (0.7*q) 0
      (fun z => (route P).phi (toPrint false i z) - z ⬝ᵥ a + y ⬝ᵥ a) x := by
    exact (affine_near hm hd hx (by price) (by price) (by price)).add (by est)
  unfold detectOsc
  simp only [sub_dotProduct, show ∀ a b c : ℝ, a-(b-c) = a-b+c from by intros; ring]
  exact hsub.kcis

end

end Quiver
open Quiver Packet Fifth

public theorem phase_geometry [Epoch] [Ladder] [ProbeGeometry] [FlightFilm] : Geometry where
  level := fun _ _ h => (safe_air h).level
  start := start
  finish := Quiver.finish
  regular := fun _ _ h => (safe_air h).regular
  phase := fun _ w h => Spoke.phase (t := w.1) (y := w.2) h
  detector := fun P i x => detector P i x

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

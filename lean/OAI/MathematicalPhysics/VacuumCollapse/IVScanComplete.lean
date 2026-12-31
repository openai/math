module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.Sight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.IVPigmentScatter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Launch
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Echoes
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan.Slice
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Local
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Building the scan

We route a finite number of copies with physical clearance, simultaneously
as a stage. In ordinary variables we handle coordinates and passage through
gates. At a standard bench we then justify running the physical legs far
enough in both directions, with bounds and avoidance; match tubes; choose
separated copies. Finally we link the expanding readings, and tune
polarizations to obtain the choir.

Here we use physical launch and lane frequencies (unsigned except when
testing quartets and their readings).
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Reduced ray symbol on the decoded metric

A null ray for the decoded metric is also one for the body metric and
for the inverse of the reduced principal matrix. We need both
identifications along the ray: the former characterizes the wave cone
and velocity; the latter computes momentum transport.
-/

section
namespace Stabilization.Scan
open SmoothBranching.Extensions
open Stabilization.Branching

open SmoothBranching.WJ Stabilization.Branching.WJ _root_.Filter SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {u : V 4 → Ten ℝ} {x : V 4} {p : V 3}

theorem null_decoded {v : Ten ℝ} (h : Good v) (hp : p ≠ 0) :
    RayNull v (wav (decode v) p) := by
  rw [decode, wav_scale (Real.exp_pos _)]
  exact rayNull_wav h hp

theorem tang_decoded {v : Ten ℝ} (h : Good v) (hp : p ≠ 0) :
    tang (decode v) p = rayVel (body v) (wav (decode v) p) := by
  rw [decode, tang_scale (Real.exp_pos _), wav_scale (Real.exp_pos _),
    rayVel_wav h.sliced hp]

theorem push_decoded (hc : ContDiffAt ℝ 2 u x) (h : Good (u x)) (hp : p ≠ 0) (q : Param) :
    pushCov (decode ∘ u) x p = rayDK (q, j1 u x) (wav (decode (u x)) p) := by
  let g : Met := fun y => den (u y) • mat (body (u y))
  have hn : ∀ᶠ y in 𝓝 x, Good (u y) :=
    hc.continuousAt.eventually (isOpen_good.eventually_mem h)
  have hg : Regular g x :=
    ⟨(den_cd hc h).smul (mat.contDiff.contDiffAt.comp x (body_cd hc)),
     hn.mono fun _ hy => hy.sliced.smul hy.den_pos⟩
  have hw : wav (decode (u x)) p = wav (g x) p := by
    rw [decode, wav_scale (Real.exp_pos _)]
    exact (wav_scale h.den_pos).symm
  have hk : pushCov (decode ∘ u) x p = pushCov g x p := by
    have hm : (fun y => ham ((decode ∘ u) y) p) =ᶠ[𝓝 x] (fun y => ham (g y) p) :=
      hn.mono fun _ hy => (ham_scale (Real.exp_pos _)).trans (ham_scale hy.den_pos).symm
    exact congrArg Neg.neg (funext fun _ => hm.pd_eq)
  rw [hk, hw]
  have hi : (fun y => (g y)⁻¹) = psym ∘ u := funext fun _ => mat_inv_real_smul ..
  funext i
  rw [pushCov_apply hg hp, aff, congrFun hi x, hi, pd_comp
    (show DifferentiableAt ℝ psym (u x) from (psym_cd contDiffAt_id h).differentiableAt one_ne_zero)
    (hc.differentiableAt (by decide))]
  rfl

end Stabilization.Scan
end

/-!
## Link between single-beam integrals and stencil readings

The two price identities: compare the principal-symbol phase variation
with the sky variation; compare the outgoing readout with the stress
raytest (including its attenuation). For nonzero frequency multiplier
`s` the phase price is `s` and the readout price is `-(s/2)`.
All comparisons use the same unnormalized null square `coSquare v`
where `v` is the wave covector raised with the stripped body metric.
-/

namespace SmoothBranching.Stab.Pigment.Ex
open Stabilization.Branching Stabilization.Branching.Stab

open Stabilization Stabilization.Beam
open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

structure Link (u : U) (a : Sky) (l : Lane) (s : ℝ) : Prop where
  gate : l.gate₂ = gate u a
  event : l.event = a.t
  path (t) : l.z t = (a.atTime (Ha.met u) t).1
  cov (t) : l.ξ t = s • (a.atTime (Ha.met u) t).cov (Ha.met u)

open Set Matrix SmoothBranching.Bichar Stabilization.Branching.EAlg.Reduced

local notation "G" => Ten ℝ
local notation "X" => V 4

private def coSquare (v : X) := dualTen (vecMulVec v v)

private theorem coSquare_smul (r : ℝ) (v : X) : coSquare (r • v) = r^2 • coSquare v := by
  rw [coSquare, coSquare, smul_vecMulVec, vecMulVec_smul, smul_smul, map_smul, pow_two]

private theorem coSquare_dot (v : X) (k : G) :
    coSquare v ⬝ᵥ k = bil (mat k) v v := by
  rw [coSquare, dualTen_dot, bil, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change v i * v j * mat k i j = _
  ring

-- Trace-reversal term drops on a null square
-- (compare inherited Port.Control.norm_emit).

private theorem norm_emit {w : G} {ζ : X} (h : RayNull w ζ) :
    normE w *ᵥ emit w ζ = dvol (body w) • coSquare (invG w *ᵥ ζ) := by
  rw [emit_norm h.good, dewitt_mulVec, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, raise_mulVec, rev]
  have sq : mat (ten (vecMulVec ζ ζ)) = vecMulVec ζ ζ :=
    mat_ten_of_isSymm (transpose_vecMulVec ..)
  have tr0 : tr (body w) (ten (vecMulVec ζ ζ)) = 0 := by
    rw [tr_trace, sq, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact h.null
  rw [tr0, zero_div, zero_smul, sub_zero, sq, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, (isSymm_mat _).inv.eq]
  rfl

section point

variable {u : U} {e : Sky} {s : ℝ}
local notation "g" => Ha.met u
local notation "w" => u.uncurry (Prod.fst e)
local notation "ζ" => e.cov g
local notation "v" => invG w *ᵥ ζ
local notation "A" => Real.exp (2 * size w)
variable (h : RayNull (u.uncurry e.1) (e.cov (Ha.met u)))
include h

private theorem v0 : v 0 ≠ 0 := h.q

private theorem src : e.src g = -(1 / (2 * A * v 0)) • coSquare v := by
  have hn : e.nullVec g = (-A⁻¹) • v := by
    rw [Sky.nullVec, show g e.1 = decode w by rfl, decode, mat_inv_real_smul, smul_mulVec,
      neg_smul]
    rfl
  rw [Sky.src, hn]
  rw [← coSquare, coSquare_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  field_simp [v0 h]

private theorem phase_price (k : U) (hs : s ≠ 0) :
    -bil (fderiv ℝ psym w (k.uncurry e.1)) (s • ζ) (s • ζ) /
        (2 * (psym w *ᵥ (s • ζ)) 0) =
      s * Sky.rhs g (Sky.variation u.uncurry k.uncurry) e := by
  rw [bil_smul_left, bil_smul_right, fderiv_psym_null h.good h.null,
    psym, mulVec_smul, smul_mulVec, Sky.rhs, src h]
  change _ = s * -(_ ⬝ᵥ ten (fderiv ℝ decode w (k.uncurry e.1)))
  rw [fderiv_decode, map_smul, ten_mat, smul_dotProduct, dotProduct_smul, coSquare_dot]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [v0 h, h.good.den_pos.ne']

local notation "D" => dvol (body w)

private theorem d_pos : 0 < D := dvol_pos h.good.sliced.det_ne

private theorem flux_sq (τ : ℝ) :
    (flux w * Real.exp τ)^2 = A * den w * D * Real.exp (2 * τ) := by
  rw [flux, mul_pow, mul_pow, Real.sq_sqrt (mul_pos h.good.den_pos (d_pos h)).le,
    two_mul, two_mul, Real.exp_add, Real.exp_add]
  ring

private theorem emit_pay (hs : s ≠ 0) :
    emit w (s • ζ) = (D * s^2) • ((normE w)⁻¹ *ᵥ coSquare v) := by
  apply mv_inj h.good.normE_det
  rw [norm_emit (h.smul hs), mulVec_smul, coSquare_smul, mulVec_smul, mv_inv h.good.normE_det,
    smul_smul]

private theorem readout_price (z : G) (τ : ℝ) (hs : s ≠ 0) :
    Cross.readout w (s • ζ) z τ =
      -(s / 2) * (z ⬝ᵥ stress g u.uncurry (-1 * τ) e) := by
  rw [Cross.readout, stress, emit_pay h hs, src h, flux_sq h,
    dotProduct_smul, dotProduct_smul, mulVec_smul]
  rw [psym, mulVec_smul, smul_mulVec, dotProduct_smul, neg_one_mul, mul_neg, Real.exp_neg]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [v0 h, h.good.den_pos.ne', (d_pos h).ne']

end point

open MeasureTheory

variable {u : U} {e : Sky}
local notation "g" => Ha.met u

private theorem gate_mem (ht : Transit g e) :
    gate u e ∈ Ico (entry g e 0.126) e.t :=
  ht.entry_mem ⟨by norm_num, by norm_num⟩

private theorem ray_null (ht : Transit g e) {t} (ht' : entry g e 0.126 ≤ t) :
    RayNull (u.uncurry (e.atTime g t).1) ((e.atTime g t).cov g) := by
  have h := (ht.through ht').lives.finish
  have hg : Good (u.uncurry (e.atTime g t).1) :=
    (sliced_decode _).mp h.1.sliced
  exact Scan.null_decoded hg h.2

variable {B : BackgroundE} {l : Lane} {s : ℝ}

theorem Transit.radialY (ht : Transit g e) (hb : B.u = u.uncurry)
    (hl : Link u e l s) (hs : s ≠ 0) (k : U) :
    Cross.radialY B l (fun x => fderiv ℝ psym (B.u x) (k.uncurry x)) =
      s * y u k e := by
  rw [y, phase, ← integral_const_mul, Cross.radialY, hl.gate, hl.event,
    intervalIntegral.integral_of_le (gate_mem ht).2.le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t hm => ?_
  rw [BackgroundE.Y, BackgroundE.q, BackgroundE.a, hl.path, hl.cov, hb]
  exact phase_price (ray_null ht ((gate_mem ht).1.trans hm.1)) k hs

theorem Transit.radialZ (ht : Transit g e) (hb : B.u = u.uncurry)
    (hl : Link u e l s) (hs : s ≠ 0) (k : U) {stop} (hstop : e.t ≤ stop) :
    Cross.radialZ B l k.uncurry stop = -(s / 2) * cutZ u k stop e := by
  rw [cutZ, raytest, ← integral_const_mul, Cross.radialZ, hl.event,
    intervalIntegral.integral_of_le hstop, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t hm => ?_
  rw [hl.path, hl.cov, hb]
  have mem := gate_mem ht
  exact readout_price (ray_null ht ((mem.1.trans mem.2.le).trans hm.1)) _ _ hs

end SmoothBranching.Stab.Pigment.Ex

section
namespace Stabilization.Scan
open Stabilization.Branching

open Set Filter
open SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Bichar Stabilization.Branching.Cal SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Pigment
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-!
## Two skies

Switching between incident beams in physical coordinates and periodic
crossing data in the expanding chamber. Keeping sign convention out of
ray flow: all frequencies in this section are unsigned, except when
testing the quartet condition.
-/

section

abbrev C := SmoothBranching.Cyl.atlas .f

/-- Map an expanding sky to physical coordinates. -/
def send (u : U) (e : Sky) : Sky :=
  (ofF e.1, C.push (Ha.met u) e.1 e.2)

/-- Map a physical sky back to the expanding chamber. -/
def read (a : Shell) (q : Sky) : Sky :=
  (toF q.1, C.back (met a.g) (toF q.1) q.2)

def sendChord (u : U) (h : Chord) : Chord :=
  ⟨ofF h.x, fun i => (send u (h.sky i)).2⟩

def readChord (a : Shell) (h : Chord) : Chord :=
  ⟨toF h.x, fun i => (read a (h.sky i)).2⟩

def deck : Set (V 4) := {x | 0.126 ≤ radF (sp x)}

structure Face (a : Shell) (u : U) : Prop where
  base : Base a.g
  live : Live a.g
  match_met : EqOn (Ha.met u) (geP a.g) (sp ⁻¹' Ha.ke 0.196)

variable {a : Shell} {u : U}

namespace Face

variable {x : V 4} {e q : Sky} (h : Face a u)
include h

theorem germ (hx : x ∈ deck) : Ha.met u =ᶠ[𝓝 x] geP a.g := by
  have ht : 0.123 < radF (sp x) := lt_of_lt_of_le (by norm_num) hx
  filter_upwards [(continuous_radF.comp continuous_sp).continuousAt.eventually
    (lt_mem_nhds ht)] with y hy
  exact h.match_met ⟨hy.le, (radF_lt _).le.trans (by norm_num)⟩

variable [ChangeAPI]

theorem chart (hx : x ∈ deck) : C.At (Ha.met u) (met a.g) x := by
  have k := h.live.atlas_at x (h.base.face_eP (le_trans (by norm_num) hx))
  exact ⟨k.source.congr (h.germ hx), k.target, k.cd, k.cd_w, k.pos, k.sign,
    (h.germ hx).trans k.eqn, by
      unfold Change.Positive
      rw [(h.germ hx).eq_of_nhds]
      exact k.positive⟩

theorem read_send (hx : e.1 ∈ deck) : read a (send u e) = e := by
  simp only [read, send, toF_ofF, (h.chart hx).back_push, Prod.mk.eta]

theorem send_read (hx : toF q.1 ∈ deck) (hq : q.1 ∈ domD) :
    send u (read a q) = q := by
  simp only [send, read, ofF_toF hq, (h.chart hx).push_back, Prod.mk.eta]

theorem read_continuous (hx : e.1 ∈ deck) (hp : e.2 ≠ 0) :
    ContinuousAt (read a) (send u e) := by
  have hf : ContinuousAt (fun q : Sky => toF q.1) (send u e) :=
    (contDiffAt_toF (ofF_mem _)).continuousAt.comp (f := Prod.fst) (x := send u e)
      continuousAt_fst
  refine hf.prodMk (ContinuousAt.comp (f := fun y : Sky => (toF y.1,y.2)) (x := send u e)
    (g := fun y : Sky => C.back (met a.g) y.1 y.2)
    ?_ (hf.prodMk continuousAt_snd))
  dsimp [send]
  rw [toF_ofF]
  have hc := h.chart hx
  exact (hc.cd_back (k := 2) ((contDiff_ofF.of_le (by decide)).contDiffAt)
    hc.target.cd (hc.push_ne hp)).continuousAt

theorem push_wave (hx : e.1 ∈ deck) :
    (jacmat ofF e.1)ᵀ *ᵥ wav (met a.g (send u e).1) (send u e).2 =
      wav (Ha.met u e.1) e.2 := by
  have hc := h.chart hx
  have b := hc.wav_back (C.push (Ha.met u) e.1 e.2)
  rw [hc.back_push, show C.σ = 1 from rfl, one_smul] at b
  exact b.symm

omit h [ChangeAPI] in
private theorem valid_pull_iff {G A : Mat 4 4} {s : Stencil}
    {ξ : Fin 4 → V 4} {w : ℝ} (ha : A.det ≠ 0) (hw : 0 < w) :
    s.IsValid (w • pull G A) (fun i => Aᵀ *ᵥ ξ i) ↔ s.IsValid G ξ := by
  refine ⟨fun hv => ?_, fun hv => (hv.pull ha).smul hw⟩
  have k := hv.smul (inv_pos.mpr hw)
  rw [inv_smul_smul₀ hw.ne'] at k
  have l := k.pull (A := A⁻¹) (by simpa using inv_ne_zero ha)
  simpa only [pull_pull_inv _ ha, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    mat_mul_inv ha, Matrix.transpose_one, Matrix.one_mulVec] using l

theorem send_valid {d : Chord} {s : Stencil} (hx : d.x ∈ deck) :
    (sendChord u d).Valid s (met a.g) ↔ d.Valid s (Ha.met u) := by
  have hc := h.chart hx
  have hw : d.ξ (Ha.met u) =
      fun i => (C.jac d.x)ᵀ *ᵥ (sendChord u d).ξ (met a.g) i := by
    funext i
    simp only [Chord.ξ, Matrix.mulVec_smul]
    exact congrArg _ (h.push_wave (e := d.sky i) hx).symm
  unfold Chord.Valid
  rw [hw, hc.pull_jac]
  exact (valid_pull_iff hc.jac_unit.ne_zero (pow_pos hc.pos 2)).symm

theorem send_atTime {t : ℝ} (ht : Through (Ha.met u) deck e.t e.phase t) :
    (send u e).atTime (met a.g) (Real.exp t) = send u (e.atTime (Ha.met u) t) := by
  have ht' := ht.mem t right_mem_uIcc
  have ht'' : Real.exp t = C.time (tx t (ray (Ha.met u) e.t e.phase t).1) :=
    (by simpa only [tx_zero] using! (ofF_time ht').symm)
  have k := ChangeAPI.ray_map ht (fun _ => h.chart)
  have ht0 : tx e.t e.phase.1 = e.1 := by simp [Sky.t, Sky.phase]
  simp only [Change.phase, ht0] at k
  rw [ht'']
  unfold Sky.atTime
  change ray (met a.g) (send u e).t (send u e).phase _ = _ at k
  rw [k]
  unfold Sky.ofPhase Change.time
  simp
  rfl

end Face

end

/-!
## No earlier visits

If a chamber ray enters a collar level, the associated physical ray has no
earlier visits on the inner side of that level. We use the same barrier as
for latitude gates, but here only in the small collar, with the original
chart.
-/

section

open SmoothBranching.World SmoothBranching.Geometry

namespace Collar

variable {r : ℝ} {g : Fabric}

theorem rising (hb : Base g) (h : r ∈ Icc 0.126 0.14) {x : V 4} (hx : x ∈ X)
    (he : lat x = cut r) :
    Rising (Cone.ofSlice (met g x)) x lat := by
  have hr := radiusAt_half.trans_le h.1
  have hm : x ∈ domI :=
    mem_domI_of_lat hx (he ▸ cut_lt_one (lt_of_lt_of_le (by norm_num) h.1))
  rw [← ofE_toE hm] at he ⊢
  have eq := le_antisymm ((lat_ofE_le hr.le).mp he.le) ((le_lat_ofE hr.le).mp he.ge)
  have lo : 0.112 ≤ rad (sp (toE x)) := eq ▸ le_trans (by norm_num) h.1
  rw [rising_lat_iff (eq ▸ hr), hb.ori_e lo]
  exact hb.rad_e ⟨lo, eq ▸ h.2⟩

theorem earlier (hb : Base g) (h : r ∈ Icc 0.126 0.14) (e : Sky)
    (hall : ∀ s, Through (met g) X e.t e.phase s)
    {t : ℝ} (he : lat (e.atTime (met g) t).1 ≤ cut r) {s : ℝ} (hs : s < t) :
    lat (e.atTime (met g) s).1 < cut r := by
  have hd (q) := (contDiffAt_lat (k := 1) (hall q).finish).differentiableAt one_ne_zero
  have dv (q) := (hd q).hasFDerivAt.comp_hasDerivAt _ (hall q).lives.base_deriv
  by_contra! hh
  refine he.not_gt (Sector.after_crossing (f := lat ∘ fun r => tx r (ray (met g) e.t e.phase r).1)
    hs (fun q _ => (dv q).continuousAt) ?_ hh)
  intro q _ eq
  rw [(dv q).deriv]
  exact rising hb h (hall q).finish eq _
    (tang_causal (hall q).lives.finish.1.sliced (hall q).lives.finish.2)
    (fun he => by simpa [tang] using congrFun he 0)

end Collar

/-- No earlier visits, in physical latitude. -/
theorem Face.earlier [ChangeAPI] {a : Shell} {u : U} (h : Face a u)
    {e q : Sky} (ht : Ex.Transit (Ha.met u) e)
    (hq : send u e = q)
    (hall : ∀ s, Through (met a.g) X q.t q.phase s)
    {r : ℝ} (hr : r ∈ Icc 0.126 0.14)
    {s : ℝ} (hs : s ≤ Real.exp (Ex.entry (Ha.met u) e r)) :
    lat (q.atTime (met a.g) s).1 ≤ cut r := by
  have he : lat (q.atTime (met a.g) (Real.exp (Ex.entry (Ha.met u) e r))).1 ≤ cut r := by
    rw [← hq, h.send_atTime (ht.through (ht.entry_mem hr).1)]
    exact (lat_ofF_le hr.1 hr.2).mpr (ht.hits hr).le
  rcases hs.eq_or_lt with rfl | hs
  · exact he
  · exact (Collar.earlier h.base hr q hall he hs).le

end

/-!
## Choosing lanes

A chamber lane associated to an incoming leg. Sign is in the phase,
not in the underlying geodesic. We choose two successive gates in
the entrance collar and a later, wavelength-dependent threshold.
-/

section

open Stabilization.Beam Stabilization.Branching.Cal.Beam

def sill (r : ℝ) : ℝ := 0.130 + r ^ (0.1 : ℝ)

def lane (u : U) (e : Sky) (i : Fin 4) (r T : ℝ) : Lane where
  lo := Ex.entry (Ha.met u) e 0.12625
  gate₁ := Ex.entry (Ha.met u) e 0.1265
  gate₂ := Ex.gate u e
  pass := Ex.entry (Ha.met u) e (sill r)
  event := e.t
  hi := 3 * T
  z t := (e.atTime (Ha.met u) t).1
  ξ t := let a := e.atTime (Ha.met u) t
         Stencil.sign i • wav (Ha.met u a.1) a.2

end

/-!
## Route of a lane

Ordinary travel through the collar. The physical extent is chosen to leave
room on the far side of all chamber calculations.

We do not cut off the lane trajectory here; beyond the open working interval
no properties are needed.
-/

section

open Stabilization.Beam Stabilization.Branching.Cal.Beam Stabilization.Branching.Rig.Probe.Gaussian

def path (a : Shell) (q : Sky) (i : Fin 4) (T : ℝ) : BeamPath where
  g := a.g
  x := q.1
  p := q.2
  freq := Stencil.sign i
  lo := -Real.exp (4 * T)
  hi := Real.exp (4 * T)
  L := 0
  H := 0

structure Route (B : BackgroundE) (l : Lane) (d : BeamPath) (r : ℝ) : Prop
    extends Sweep.Progress l d r where
  order : l.lo < l.gate₁ ∧ l.gate₁ < l.gate₂ ∧ l.gate₂ < l.pass ∧ l.pass < l.event
  ray : ∀ t ∈ l.interval, B.Ray l t
  reach : ∀ t ∈ l.interval, Real.exp t ∈ d.interval
  center : ∀ t ∈ l.interval, d.center (Real.exp t) = ofF (l.z t)
  covector : ∀ t ∈ l.interval,
    (jacmat ofF (l.z t))ᵀ *ᵥ d.covector (Real.exp t) = l.ξ t
  match_event : ofF (l.z l.event) = d.x

variable {u : U} {e : Sky} {i : Fin 4} {r T : ℝ}
local notation "l" => lane u e i r T

theorem lane_event : (l).z (l).event = e.1 := by
  simp [lane, Sky.atTime, ray_self, Sky.ofPhase, Sky.t, Sky.phase]

theorem lane_freq : (l).ξ (l).event = Stencil.sign i • wav (Ha.met u e.1) e.2 := by
  simp [lane, Sky.atTime, ray_self, Sky.ofPhase, Sky.t, Sky.phase]

theorem entry_strict (h : Ex.Transit (Ha.met u) e) :
    StrictMonoOn (Ex.entry (Ha.met u) e) (Icc 0.126 0.14) := by
  intro a ha b hb hab
  rw [← h.lt (h.entry_mem ha).1 hb, h.hits ha]
  exact hab

private theorem ray {B : BackgroundE} (hb : u.uncurry = B.u) {t : ℝ}
    (hc : ContDiffAt ℝ 2 u.uncurry ((l).z t))
    (hg : Reduced.Good (u.uncurry ((l).z t)))
    (ht : Lives (Ha.met u) e.t e.phase t) : B.Ray l t := by
  have hi := Stencil.sign_ne_zero i
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [← hb]
    exact (null_decoded hg ht.finish.2).smul hi
  · refine ht.base_deriv.congr_deriv ?_
    simp only [← hb, lane, Reduced.rayVel_smul _ hi]
    exact tang_decoded hg ht.finish.2
  · refine (ht.deriv_cov.const_smul (Stencil.sign i)).congr_deriv ?_
    simp only [BackgroundE.jet, ← hb, lane, Reduced.rayDK_smul _ hi]
    exact congrArg _ (push_decoded hc hg ht.finish.2 (B.p _))

theorem route [ChangeAPI] {a : Shell} {q : Sky} {B : BackgroundE}
    (hf : Face a u) (h : Ex.Transit (Ha.met u) e) (hs : send u e = q)
    (ht : ∀ t, Through (met a.g) X q.t q.phase t)
    (hb : u.uncurry = B.u) (hc : ContDiff ℝ 2 u.uncurry)
    (hp : ∀ x ∈ Sweep.hall, B.Point x)
    (hr : sill r ∈ Icc 0.130 0.14) (hT : 0 < T) :
    Route B l (path a q i T) r := by
  have hsill : sill r ∈ Icc 0.126 0.14 := ⟨le_trans (by norm_num) hr.1, hr.2⟩
  have lo : (0.12625 : ℝ) ∈ Icc 0.126 0.14 := ⟨by norm_num, by norm_num⟩
  have g₁ : (0.1265 : ℝ) ∈ Icc 0.126 0.14 := ⟨by norm_num, by norm_num⟩
  have g₂ : (0.12675 : ℝ) ∈ Icc 0.126 0.14 := ⟨by norm_num, by norm_num⟩
  have low (t) (ht : t ∈ (l).interval) : Ex.entry (Ha.met u) e 0.126 ≤ t :=
    (h.entry_mem lo).1.trans ht.1.le
  have high (t) (ht : t ∈ (l).interval) : 0.1261 ≤ radF (sp ((l).z t)) :=
    le_trans (by norm_num) (not_lt.mp <| mt (h.lt (low t ht) lo).mp ht.1.not_gt)
  have move (t) (ht : t ∈ (l).interval) :=
    hf.send_atTime (h.through (low t ht))
  simp only [hs] at move
  refine {
    hall := high
    below := fun t ht => (h.le (low t ht) hsill).mpr
    above := fun t ht he => not_lt.mp <| mt (h.lt (low t ht) hsill).mp he.not_gt
    event := by rw [lane_event]; exact h.high.le
    incoming := ?_
    order := ⟨entry_strict h lo g₁ (by norm_num), entry_strict h g₁ g₂ (by norm_num),
      entry_strict h g₂ hsill (lt_of_lt_of_le (by norm_num) hr.1), (h.entry_mem hsill).2⟩
    ray := ?_
    reach := ?_
    center := fun t ht => congrArg Prod.fst (move t ht)
    covector := ?_
    match_event := by rw [lane_event]; exact congrArg Prod.fst hs
  }
  · intro t _ hq x hx heq
    have hy := hf.earlier h hs ht g₂ hq
    change (q.atTime (met a.g) t).1 = _ at heq
    rw [heq, lat_ofF_le g₂.1 g₂.2] at hy
    exact (by norm_num : (0.12675 : ℝ) < 0.127).not_ge (hx.trans hy)
  · intro t ht
    refine ray hb hc.contDiffAt ?_ (h.through (low t ht)).lives
    rw [hb]
    exact (hp _ (lt_of_lt_of_le (by norm_num) (high t ht))).good
  · intro t ht
    have he : t < 3 * T := ht.2
    exact ⟨(neg_lt_zero.mpr (Real.exp_pos _)).trans (Real.exp_pos _),
      Real.exp_lt_exp.mpr (he.trans (mul_lt_mul_of_pos_right (by norm_num) hT))⟩
  · intro t ht
    change _ *ᵥ (Stencil.sign i • wav (met a.g (q.atTime (met a.g) _).1) (q.atTime (met a.g) _).2) = _
    rw [Matrix.mulVec_smul, move t ht]
    exact congrArg _ (hf.push_wave (e := e.atTime _ t) (h.through (low t ht)).finish)

end

/-!
## Sights for expanding arrivals

Via the reversed chamber, the port estimates apply in physical
coordinates, with no additional Jacobian in the launch.
-/

open SmoothBranching.PRS SmoothBranching.Rig Stabilization.Branching.Rig

variable [SiteCore] [HeaderWorld] [ChangeAPI]
variable {φ : Farm} {a : Shell} {u : U} {e : Sky}

omit [SiteCore] [HeaderWorld] [ChangeAPI] in
private theorem back (x : V 4) (p : V 3) (g : Met) :
    (Geo.send true).back g (revT x) p = - C.back g x p := by
  have hj : C.jac x = (Geo.send true).jac (revT x) * revM := by
    change jacmat ofF x = _
    rw [ofF_eq, jacmat_comp (diff_into _ _) (contDiff_revT.differentiable (by simp) _),
      jac_revT]
    rfl
  rw [Change.back, Change.back, hj, Matrix.transpose_mul, transpose_revM,
    ← Matrix.mulVec_mulVec, mulVec_revM, show C.σ = 1 from rfl,
    show (Geo.send true).σ = -1 from rfl, neg_one_smul, one_smul, sp_neg, sp_revT]
  rfl

omit [ChangeAPI] in
theorem matchedFace (h : Ex.Matched φ a u) : Face a u := by
  obtain ⟨_, hh⟩ := h.header
  exact ⟨hh.base, hh.live, h.met⟩

theorem reverse (h : Ex.Matched φ a u) (he : e.1 ∈ deck) :
    Geo.toCart a.g true (revT e.1, -e.2) = send u e := by
  obtain ⟨_, hh⟩ := h.header
  have hf : revT e.1 ∈ Cyl.face .i (PRS.face true a.g) := by
    apply hh.rev.base.face_i
    rw [sp_revT]
    exact ((le_radF_iff (by norm_num) (by norm_num)).mp he).trans (by norm_num [rflip])
  have hl : ∀ b, Live (PRS.face b a.g)
    | false => hh.live
    | true => hh.rev.live
  have hp := (Geo.send_at hl hf).push_back (send u e).2
  have hb : C.back (met a.g) e.1 (send u e).2 = e.2 :=
    ((matchedFace h).chart he).back_push _
  rw [back, hb] at hp
  exact Prod.ext rfl hp

omit [SiteCore] [HeaderWorld] [ChangeAPI] in
theorem deck_of_transit (ht : Ex.Transit (Ha.met u) e) : e.1 ∈ deck :=
  le_trans (by norm_num) ht.high.le

theorem clear [Ex.API] [Geo.SightAPI] (h : Ex.Matched φ a u) (he : Ex.Reaches φ a e) :
    ∃ B ≥ 1, ∀ᶠ v in 𝓝 (send u e), Geo.Clear a true v B (Flight.rate φ.θ.S) := by
  obtain ⟨_, hh⟩ := h.header
  rw [← reverse h (deck_of_transit (h.transit he))]
  exact Geo.SightAPI.clear hh he.sight (by simpa using he.small)

end Stabilization.Scan
end

section
namespace Stabilization.Scan
open scoped SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter
open SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.Cal SmoothBranching.Stab.Pigment Stabilization.Beam Stabilization.Branching.Cal.Beam
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-!
## Standardness and vacuum background on the bench

For convenience we include the direct physical background check here
(cf. `Gaussian.Lab.background`, where it handled a somewhat different
high regularity requirement).
-/

section

open Stabilization.Branching.Rig.Probe.Gaussian

namespace Bench

variable [SiteCore] [Zoom]
variable {φ : Hy Farm} {a : Hy Shell} {B : Hy BackgroundE} {u : Hy U}
variable (h : Bench φ a B u)
include h

theorem header : Ev (∃ r, Header φ r a) := h.matched.mono Ex.Matched.header

theorem p_pos : Ev (0 < a.p) := h.header.mono fun ⟨_, hh⟩ => hh.p_pos

theorem echo : Ev (Echo a.p a.g) := h.header.mono fun ⟨_, hh⟩ => hh.echo

theorem time : a.P ≐[mac] 1 :=
  (NearStd.refl (h.shell.map Shell.P)).order_one (h.header.mono fun ⟨_, hh⟩ => hh.P_pos.ne')

theorem gaussian : Background a.g where
  compact := by
    refine ⟨a.g '' band 0 (0 + Cyl.shift a.p), by ustd [h.shell], ?_⟩
    filter_upwards [h.header] with _ hh
    obtain ⟨_, hh⟩ := hh
    refine ⟨(isCompact_band ..).image_of_continuousOn (fun x hx =>
      (hh.isCd.contDiffAt hx.1).continuousAt.continuousWithinAt), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hh.base.good _ hx.1
    · intro x hx
      obtain ⟨i, hx⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hh.p_pos)
      exact ⟨_, hx, hh.echo.int_mul i x⟩
  jet {x} hx k := by
    refine ⟨?_, ?_⟩
    · filter_upwards [h.cd k, hx] with _ c m
      refine ContDiffAt.comp _ ?_ (contDiffAt_const.add (contDiffAt_id.const_smul _))
      simpa using c.contDiffAt m
    let K : Hy ℝ := ‖Cyc.lift a.p k a.g‖
    refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
      (show K ≲[mac] 1 from (h.shell.map (fun s => ‖Cyc.lift s.p k s.g‖)).level_bound)
    filter_upwards [h.p_pos, h.echo, h.cd k, hx] with _ hp he hc hx
    have hk := (Cyc.lift a.p k a.g).ball.bound hx
    rw [Cyc.val_lift hp he hc, cnorm, ← add_zero (dir x), ← jnorm_comp_add_left] at hk
    simpa only [smul_add, rad_smul_dir] using hk

theorem cd_body : Ev (ContDiff ℝ 2 u.uncurry) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => by simpa using (h.mild.jet x 2).1

end Bench

end

/-!
## Cost through the archive

We use physical sight bounds on the whole fixed bench; only frequencies
vary. The cost on the physical archive is still subpower. The estimates
are as in `Gaussian.Mission`, with the archive here extending to both
`± exp (4 * T)`; we include the avoidance statement for the protected
readings on the opposite side.
-/

section

open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Bichar Stabilization.Branching.Rig.Probe.Gaussian

structure FlightData [Zoom] (a : Hy Shell) (q : Hy Sky) (A : Hy ℝ) : Prop where
  clear : Ev (Geo.Clear a true q A (Flight.rate S))
  base : A ≲[subp] 1
  size : rad q.1 ≐[subp] 1
  freq : rad q.2 ≐[subp] 1

namespace FlightData

open Stabilization.Branching.Rig.Flight SmoothBranching.Rig.Flight
private theorem radial (x : Hy (V 4)) : Ev (|x 0| ≤ rad x) :=
  .of_forall ((norm_le_pi_norm x 0).trans (norm_le_rad _))

variable [Zoom] {a : Hy Shell} {q : Hy Sky} {A : Hy ℝ}
variable (h : FlightData a q A) (i : Fin 4)
include h
local notation "d" => path a q i T

theorem through : Ev (∀ t, Reach (met a.g) q.1 q.2 t) :=
  h.clear.mono fun h => h.through

variable [Early]

omit h in
private theorem tick :
    Ev (0 < Real.exp (4*T)) ∧ 1 ≺[subp] Real.exp (4*T) ∧ Real.exp (4*T) ≐[attic] 1 := by
  have he (t : ℝ) : Real.exp (4*t) = Real.exp t ^ 4 := by
    simpa using Real.exp_nat_mul t 4
  refine ⟨.of_forall (Real.exp_pos _), ?_, ?_⟩ <;>
    simp_rw [he] <;> ugrow [attic_tick]

private theorem age_le {t : Hy ℝ} (ht : Ev (t ∈ (d).interval)) : age q.1 t ≲ T := by
  change Ev (-Real.exp (4*T) < t ∧ t < Real.exp (4*T)) at ht
  exact attic_log (by ugrow [ht, tick, h.size, radial q.1, subp_attic])

private theorem fee {t : Hy ℝ} (ht : Ev (t ∈ (d).interval)) :
    cost A (rate S) q.1 t ≲[subp] 1 :=
  cost_bound h.base (by ugrow []) (h.age_le i ht)

omit h in
private theorem log_bound : Real.log (1 + Real.exp (4*T)) ≲[subp] 1 := by
  have hm : Real.log (1 + Real.exp (4*T)) ≲ T := attic_log (by ugrow [tick])
  ugrow [hm, T_tick]

theorem physical [SiteCore] [TrailTheory] {φ : Hy Farm} {B : Hy BackgroundE}
    {u : Hy U} (hb : Bench φ a B u) : Physical d where
  bg := hb.gaussian
  event := by
    refine ev_and.mpr ⟨h.through.mono fun h => (h 0).start, ?_⟩
    change Ev (-Real.exp (4*T) < q.1 0 ∧ q.1 0 < Real.exp (4*T))
    exact ev_and.mpr ⟨by ugrow [tick, h.size, radial q.1], by ugrow [tick, h.size, radial q.1]⟩
  left := by simpa only [path, abs_neg, abs_of_pos (Real.exp_pos _)] using log_bound
  right_log := by simpa only [path, abs_of_pos (Real.exp_pos _)] using log_bound
  freq := by
    change Stencil.sign i ≐[subp] 1
    rcases Stencil.sign_cases i with h | h <;> simp only [h] <;> ugrow []
  through := h.through.mono fun h q _ => h q
  radius {t} _ := by
    let z : Hy (V 4) := pos (met a.g) q.1 q.2 t
    change rad z ≐[subp] 1 + |t|
    unfold z
    ugrow [h.base, h.size, radial q.1, radial (pos (met a.g) q.1 q.2 t),
      h.clear.mono fun h => (h.bounds t).lower, h.clear.mono fun h => (h.bounds t).upper]
  size := h.size
  vacuum := hb.vacuum
  flow {t} ht w := by
    refine Budget.Bound.trans (.of_le (.of_forall <|
      add_nonneg (div_nonneg (norm_nonneg _) (rad_nonneg _)) (mul_nonneg (norm_nonneg _) (rad_nonneg _)))
      (h.clear.mono fun h => (h.bounds t).flow w)) ?_
    unfold phaseNorm
    have hw : Ev (0 ≤ ‖w.1‖ ∧ 0 ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ ‖w‖ ∧ ‖w.2‖ ≤ ‖w‖) :=
      .of_forall ⟨norm_nonneg _, norm_nonneg _, norm_fst_le _, norm_snd_le _⟩
    ugrow [hw, h.fee i ht, h.size]
  speed {t} ht := by
    have air := hb.gaussian.air.mono mac_subp
    have arc : Arc (met a.g) q.1 q.2 t :=
      air.arc (h.through.mono fun h => h t) (by ugrow [h.size, h.freq])
        (h.clear.mono fun h s _ => h.bounds s) h.base (by ugrow []) (h.age_le i ht)
    have hs : ‖Stencil.sign i‖ = 1 := by
      rcases Stencil.sign_cases i with hs | hs <;> simp [hs]
    simp_rw [BeamPath.terminal, norm_smul, path, hs, one_mul]
    exact arc.terminal_size air

private theorem avoids : Ev (∀ x ∈ avoid a, x ∉ (d).tube (width r)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_not.mpr fun hm => ?_
  have hh : Ev (rad ((d).center (x 0)) ≤
      cost A (rate S) q.1 (x 0) * dist x ((d).center (x 0))) := by
    filter_upwards [h.clear, hx] with _ hc hx
    obtain ⟨z, hz, he⟩ := hx
    rw [← he, dist_comm]
    exact hc.away _ z hz
  have ht := h.fee i (hm.mono fun h => h.1)
  have hd : Ev (0 ≤ dist x ((d).center (x 0))) := .of_forall dist_nonneg
  refine ev_not.mp ?_ (hm.mono fun h => h.2)
  simp only [not_lt]
  ugrow [hh, ht, hd, width_pitch]

end FlightData

private theorem echo_avoid [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {a : Shell}
    (h : Header φ r a) (n : ℤ) : MapsTo (dy (n * a.p)) (avoid a) (avoid a) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x + tx (↑(-n)*a.P) 0, show a.sheet.gap _ ≤ 0 from (h.echo_gap (-n)).trans_le hx, ?_⟩
  change PRS.into false _ = dy _ (PRS.into false x)
  rw [PRS.into_shift, dy, ← exp_shift, shift_mul, Int.cast_neg, neg_mul, neg_neg]

theorem FlightData.misses [SiteCore] [HeaderFace] [Zoom] [Early]
    {a : Hy Shell} {q : Hy Sky} {A : Hy ℝ} (h : FlightData a q A) (i : Fin 4)
    {φ : Hy Farm} {B : Hy BackgroundE} {u : Hy U} (hb : Bench φ a B u) :
    Ev (∀ x ∈ avoid a, ∀ n : ℤ, dy (n * a.p) x ∉ (path a q i T).tube (width r)) := by
  filter_upwards [h.avoids i, hb.header] with _ hm hh
  obtain ⟨_, hh⟩ := hh
  exact fun _ hx n => hm _ (echo_avoid hh n hx)

end

/-!
## Matching tubes

The time coordinate is exact in the working region. Thus width
comparisons only need equal-time slice Lipschitz estimates.
-/

section

open Stabilization.Branching.Rig.Probe.Gaussian

namespace Route

section
variable {B : BackgroundE} {l : Lane} {d : BeamPath} {r : ℝ} (h : Route B l d r)
include h

theorem deck {t} (ht : t ∈ l.interval) : l.z t ∈ Scan.deck :=
  le_trans (by norm_num) (h.hall _ ht)

theorem time {t} (ht : t ∈ l.interval) : ofF (l.z t) 0 = Real.exp t := by
  rw [ofF_time (h.deck ht), (h.ray _ ht).time]

end

variable [Zoom] [Early]
variable {B : Hy BackgroundE} {l : Hy Lane} {d : Hy BeamPath}
variable (h : Ev (Route B l d r))
include h

private theorem tube_hall : Ev (l.tube r ⊆ Sweep.hall) := by
  obtain ⟨δ, hδ, hnear⟩ := near_inner (a := 0.126) (b := 0.1261)
    (by norm_num) (by norm_num) (by norm_num)
  have hlt : Ev (r ^ (0.36 : ℝ) < δ) := by ugrow [hδ, Fixed.tick]
  filter_upwards [h, hlt] with _ hr hlt
  rintro x ⟨hx, hd⟩
  exact hnear (hr.hall _ hx) (hd.trans hlt)

private theorem maps : Ev (MapsTo ofF (l.tube r) (d.tube (width r))) := by
  obtain ⟨A, _, hA⟩ := compare_ofF
  have hlt : Ev (|A| * r ^ (0.36 : ℝ) < width r) := by
    unfold width
    ugrow [Fixed.tick]
  filter_upwards [h, tube_hall h, hlt] with _ hr hh hlt
  intro x hx
  have hk : x ∈ Scan.deck := (show 0.126 < radF _ from hh hx).le
  refine ⟨by rw [ofF_time hk]; exact hr.reach _ hx.1, ?_⟩
  rw [ofF_time hk, hr.center _ hx.1]
  refine (hA (hr.deck hx.1) hk (hr.ray _ hx.1).time.symm).1.trans_lt ?_
  exact mul_lt_mul_of_pos_right ((mul_le_mul (le_abs_self _) hx.2.le dist_nonneg
    (abs_nonneg _)).trans_lt hlt) (rad_pos_iff.mpr (ofF_ne _))

private theorem lower {x : Hy (V 4)} (hx : Ev (x ∈ l.tube r)) :
    dist x (l.z (x 0)) ≲[subp] dist (ofF x) (d.center (ofF x 0)) / rad (ofF x) := by
  obtain ⟨_, C, hC⟩ := compare_ofF
  have hm : Ev (dist x (l.z (x 0)) ≤ C * (dist (ofF x) (d.center (ofF x 0)) / rad (ofF x))) := by
    filter_upwards [h, tube_hall h, hx] with _ hr hh hx
    have hk := (show 0.126 < radF _ from hh hx).le
    rw [← mul_div_assoc, le_div_iff₀ (rad_pos_iff.mpr (ofF_ne _)), ofF_time hk,
      hr.center _ hx.1, dist_comm, dist_comm (ofF _)]
    exact (hC hk (hr.deck hx.1) (hr.ray _ hx.1).time).2
  have hp : Ev (0 ≤ dist x (l.z (x 0))) := .of_forall dist_nonneg
  ugrow [hm,hp]

omit [Early] in
private theorem freq (hp : Physical d) {t : Hy ℝ} (ht : Ev (t ∈ l.interval)) :
    ‖l.ξ t‖ ≐[subp] 1 := by
  obtain ⟨A, C, hAC⟩ := covector_size
  let s : Hy ℝ := ‖d.covector (Real.exp t)‖ * rad (d.center (Real.exp t))
  have hs : s ≐[subp] 1 := by
    refine hp.speed ?_
    filter_upwards [h, ht] with _ hr ht using hr.reach _ ht
  have hh : Ev (‖l.ξ t‖ ≤ A * s ∧ 0 ≤ s ∧ s ≤ C * ‖l.ξ t‖) := by
    unfold s
    filter_upwards [h, ht] with _ hr ht
    rw [← hr.covector _ ht, hr.center _ ht]
    exact ⟨(hAC (hr.deck ht) _).1, mul_nonneg (norm_nonneg _) (rad_nonneg _),
      (hAC (hr.deck ht) _).2⟩
  ugrow [hh, hs]

variable [SiteCore] {φ : Hy Farm} {a : Hy Shell} {u : Hy U}

theorem chart (hb : Bench φ a B u) (hf : Ev (d.g = a.g)) : Chart B l d where
  metric := by
    filter_upwards [hb.matched, hb.body, hf, tube_hall h] with _ hm he hf hh
    intro x hx
    have he' : 0.126 < radF (sp x) := hh hx
    rw [← he, hf]
    exact hm.met ⟨le_trans (by norm_num) he'.le, (radF_lt _).le.trans (by norm_num)⟩
  mapsTo := maps h
  center := h.mono fun hr _ ht => by rw [hr.time ht, hr.center _ ht]
  covector := h.mono fun hr _ ht => by rw [hr.time ht, hr.covector _ ht]
  event := h.mono fun hr => hr.match_event
  lower := lower h

theorem base (hb : Bench φ a B u) (ht : Timing l) (hp : Physical d) : Beam.Base B l where
  toTiming := ht
  point := by
    filter_upwards [tube_hall h, hb.point] with _ hh hb using fun x hx => hb x (hh hx)
  compact := by
    obtain ⟨K, hK, hk⟩ := (Std.ev_exists (k := 2) (by ustd [hb.background])).mp hb.compact
    refine ⟨K, hK, ?_⟩
    filter_upwards [hk, tube_hall h] with _ hk hh using
      ⟨hk.1, fun x hx => hk.2 x (hh hx)⟩
  u := fun {x} _ => (hb.mild.jet x).congr (hb.body.mono fun he => by rw [he])
  p := fun {x} _ => by simpa only [Ground.uncurry_curry] using hb.params.jet x
  energies := hb.energies.mono fun he _ _ => he.contDiffAt
  ray := h.mono Route.ray
  space {t} ht := by
    have hc : Ev (‖sp (l.z t)‖ ≤ rflip 0.126) := by
      filter_upwards [h, ht] with _ hr ht
      exact (norm_le_rad _).trans ((le_radF_iff (by norm_num) (by norm_num)).mp (hr.deck ht))
    ugrow [hc]
  freq := freq h hp

end Route

end

/-!
## Track near a reference sky

All local statements apply around a level-2 reference launch; no
uniformity over the illuminated set is needed.
-/

section

open SmoothBranching.Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port

variable [SiteCore] [Zoom]

structure Leg (φ : Hy Farm) (a : Hy Shell) (B : Hy BackgroundE) (u : Hy U)
    (e₀ e q : Hy Sky) : Prop extends Bench φ a B u where
  reference : Ev (Ex.Reaches φ a e₀)
  near : NearStd 2 e₀ e
  physical : NearStd 2 (send u e₀) q
  link : Ev (send u e = q)

namespace Leg

variable {φ : Hy Farm} {a : Hy Shell} {B : Hy BackgroundE} {u : Hy U}
  {e₀ e q : Hy Sky} (h : Leg φ a B u e₀ e q)

theorem reaches [Ex.API] (h : Leg φ a B u e₀ e q) : Ev (Ex.Reaches φ a e) := by
  refine h.near.ev (by ustd [h.farm, h.shell]) ?_
  filter_upwards [h.reference, h.matched] with _ hr hm using hm.around hr

include h
variable [Early] [Ex.API]

private theorem data [ChangeAPI] [HeaderWorld] [Geo.SightAPI] :
    ∃ A : Hy ℝ, FlightData a q A := by
  have hm : Ev (∃ A ≥ 1, ∀ᶠ v in 𝓝 (send u e₀), Geo.Clear a true v A (Flight.rate S)) := by
    filter_upwards [h.reference, h.matched, h.rate] with _ hr ht he
    rw [← he]
    exact clear ht hr
  have hS : Std 2 S := Early.Sstd.mono (by decide)
  obtain ⟨A, hA, ha⟩ := (Std.ev_exists (k := 2)
    (by ustd [h.cell, h.near.std, h.shell, hS])).mp hm
  refine ⟨A, h.physical.ev (by ustd [h.shell, hA, hS]) (ha.mono fun h => h.2),
    hA.level_bound.mono mac_subp, ?_, ?_⟩
  · have hn : Ev (rad (send u e₀).1 ≠ 0) :=
      .of_forall (rad_pos_iff.mpr (ofF_ne _)).ne'
    ugrow [(h.physical.fst.map_const continuous_rad).order_one hn, mac_subp]
  · have hn : Ev (rad (send u e₀).2 ≠ 0) := by
      filter_upwards [h.reference, h.matched] with _ hr hm
      have ht := hm.transit hr
      exact (rad_pos_iff.mpr
        (((matchedFace hm).chart (deck_of_transit ht)).push_ne ht.ne)).ne'
    ugrow [(h.physical.snd.map_const continuous_rad).order_one hn, mac_subp]

omit [Early] in
private theorem entry {b : ℝ} (hb : b ∈ Icc 0.126 0.14) :
    NearStd 2 (Ex.entry (Ha.met u) e₀ b) (Ex.entry (Ha.met u) e b) := by
  refine h.near.map (f := fun y => Ex.entry (Ha.met u) y b) (by ustd [h.cell]) ?_
  filter_upwards [h.reference, h.matched] with _ hr hm using hm.entry_continuous hr b hb

private theorem timing (i : Fin 4)
    (hr : Ev (Route B (lane u e i r T) (path a q i T) r)) : Timing (lane u e i r T) where
  final_eq := .of_forall rfl
  order := hr.mono Route.order
  lo := (h.entry (b := 0.12625) ⟨by norm_num, by norm_num⟩).bound
  event := (h.near.fst.map_const (continuous_apply 0)).bound
  gap := by
    have h₁ : (0.1265:ℝ) ∈ Icc 0.126 0.14 := ⟨by norm_num, by norm_num⟩
    have h₂ : (0.12675:ℝ) ∈ Icc 0.126 0.14 := ⟨by norm_num, by norm_num⟩
    have hg : Ev (Ex.entry (Ha.met u) e₀ 0.12675 - Ex.entry (Ha.met u) e₀ 0.1265 ≠ 0) := by
      filter_upwards [h.reference, h.matched] with _ hr hm
      exact (sub_pos.mpr (entry_strict (hm.transit hr) h₁ h₂ (by norm_num))).ne'
    have hg' := (((h.entry h₂).prod (h.entry h₁)).map_const
      (continuous_fst.sub continuous_snd)).order_one hg
    exact ⟨hg'.1.mono mac_subp, hg'.2.mono mac_subp⟩

omit h [SiteCore] [Ex.API] in
private theorem wave : Ev (sill r ∈ Icc 0.130 0.14) := by
  have hs : Ev (r ^ (0.1 : ℝ) ≤ 0.01) := by ugrow [Fixed.tick]
  filter_upwards [hs, r_pos] with _ hs hp
  exact ⟨le_add_of_nonneg_right (Real.rpow_nonneg hp.le _),
    le_trans (add_le_add_right hs 0.130) (by norm_num)⟩

theorem track [ChangeAPI] [HeaderWorld] [HeaderFace] [Geo.SightAPI] [Flight.TrailTheory]
    (i : Fin 4) : Sweep.Track a.p a.g B (avoid a) (lane u e i r T) (path a q i T) := by
  obtain ⟨A, hd⟩ := h.data
  have hr : Ev (Route B (lane u e i r T) (path a q i T) r) := by
    filter_upwards [h.matched, h.reaches, h.link, hd.through, h.body, h.toBench.cd_body,
      h.point, wave, T_tick.1] with _ hm he hs ht
    exact route (matchedFace hm) (hm.transit he) hs ht
  have hp := hd.physical i h.toBench
  refine ⟨Route.base hr h.toBench (h.timing i hr) hp, hp,
    Route.chart hr h.toBench (.of_forall rfl), .of_forall rfl,
    hr.mono Route.toProgress, .of_forall ⟨rfl, rfl⟩, .of_forall ?_,
    hd.misses i h.toBench⟩
  rintro _ _ ⟨x, _, rfl⟩
  exact ofI_ne _

end Leg

end

/-!
## Separated copies

To repeat the same strict test arbitrarily many times, use physical
clearance (not a chamber non-crossing assumption). We first map the
reference chord to physical launch data; there use lens freedom to
obtain near-copies, still exact stencils and with clearance through
the archive. Read each back in chamber coordinates.
-/

section

open SmoothBranching.Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Stabilization.Sweep

structure Copy [Zoom] {m : ℕ} (φ : Hy Farm) (a : Hy Shell) (u : Hy U)
    (s : Stencil) (h₀ h : Hy Chord) (c : Hy (Stage m)) (j : Fin m) : Prop where
  eligible : Ev (Ex.Eligible φ a u s h)
  near (i : Fin 4) : NearStd 2 (h₀.sky i) (h.sky i)
  event : Ev (c.event j = h.x)
  lane : Ev (∀ i, c.lane i j = Scan.lane u (h.sky i) i r T)

variable [SiteCore] [ChangeAPI] [Ex.API] [HeaderWorld]

private theorem good [Geo.SightAPI] {φ a u h s}
    (hm : Ex.Matched φ a u) (hh : Ex.Eligible φ a u s h) :
    Scatter.Good (met a.g) s (sendChord u h) (Flight.rate φ.θ.S) := by
  have hd : h.x ∈ deck := deck_of_transit (hm.transit (hh.reaches 0))
  refine ⟨?_, ((matchedFace hm).send_valid hd).mpr hh.valid, ?_⟩
  · exact (ofF_time hd).trans_gt (Real.exp_pos _)
  · intro i
    obtain ⟨A, _, hx⟩ := clear hm (hh.reaches i)
    exact ⟨A, hx.mono fun _ h t => ⟨h.through t, h.bounds t, h.lens t⟩⟩

variable [Zoom] {φ : Hy Farm} {a : Hy Shell} {B : Hy BackgroundE} {u : Hy U}

private theorem read_leg (hb : Bench φ a B u) {e q : Hy Sky}
    (he : Std 2 e) (hr : Ev (Ex.Reaches φ a e)) (hn : NearStd 2 (send u e) q) :
    Leg φ a B u e (read a q) q := by
  have hpair : NearStd 2 (read a (send u e)) (read a q) := by
    refine hn.map (f := read a) (by ustd [hb.shell]) ?_
    filter_upwards [hb.matched, hr] with _ hm hr
    exact (matchedFace hm).read_continuous (deck_of_transit (hm.transit hr)) (hm.transit hr).ne
  have heq : Ev (read a (send u e) = e) := by
    filter_upwards [hb.matched, hr] with _ hm hr
    exact (matchedFace hm).read_send (deck_of_transit (hm.transit hr))
  have near : NearStd 2 e (read a q) :=
    ((NearStd.refl he).congr (heq.mono Eq.symm)).of_close hpair.close
  refine ⟨hb, hr, near, hn, ?_⟩
  have hq : Ev (q.1 ∈ domD) :=
    hn.fst.ev (p := fun x => x ∈ domD) (by ustd []) (.of_forall (isOpen_domD.eventually_mem (ofF_mem _)))
  have hd : Ev ((read a q).1 ∈ deck) := by
    refine near.ev (p := fun x => x.1 ∈ deck) (by ustd []) ?_
    filter_upwards [hb.matched, hr] with _ hm hr using
      (hm.around hr).mono fun _ hr => deck_of_transit (hm.transit hr)
  filter_upwards [hb.matched, hq, hd] with _ hm hq hd using (matchedFace hm).send_read hd hq

variable {s : Stencil} {h₀ : Hy Chord}

private theorem realized (hb : Bench φ a B u) {f g : Hy Chord}
    (hf : Ev (f.Valid s (met a.g)))
    (legs : ∀ i, Leg φ a B u (h₀.sky i) (g.sky i) (f.sky i)) :
    Ev (sendChord u g = f ∧ Ex.Eligible φ a u s g) := by
  have he : Ev (∀ i, send u (g.sky i) = f.sky i) :=
    Filter.eventually_all.mpr fun i => (legs i).link
  have hr : Ev (∀ i, Ex.Reaches φ a (g.sky i)) :=
    Filter.eventually_all.mpr fun i => (legs i).reaches
  filter_upwards [hf, he, hr, hb.matched] with _ hf he hr hm
  have ch : sendChord u g = f := Chord.ext (congrArg Prod.fst (he 0))
    (funext fun i => congrArg Prod.snd (he i))
  have hd : g.x ∈ deck := deck_of_transit (hm.transit (hr 0))
  rw [← ch] at hf
  exact ⟨ch, ((matchedFace hm).send_valid hd).mp hf, hr⟩

omit [SiteCore] [ChangeAPI] [Ex.API] [HeaderWorld] in
private theorem clear_congr {ι : Type} {p : Hy ℕ} {X : Fin 4 → ι → Hy (ℝ → V 4)}
    {e e' : ι → Hy ℝ} (h : Scatter.Clear p X e)
    (he : ∀ j, Ev (e' j = e j)) : Scatter.Clear p X e' := by
  intro i j hn a b k t u ht d hd
  obtain ⟨hab, hk, hs, hu⟩ := h i j hn a b k t u ht hd
  have lift (x : Hy ℝ) (j : ι) (hx : x - e j ≲[subp] d) : x - e' j ≲[subp] d := by
    obtain ⟨C, hok, hp, hb⟩ := hx
    refine ⟨C, hok, hp, ?_⟩
    filter_upwards [he j, hb] with _ he hb
    rwa [he]
  exact ⟨hab, hk, lift t a hs, lift u b hu⟩

variable [Early] [Geo.SightAPI] [HeaderFace] [Flight.TrailTheory]
variable [Render.Gravity.API] [Beam.RawAPI]

theorem Bench.copies (hb : Bench φ a B u) (hstd : Std 2 h₀)
    (hh : Ev (Ex.Eligible φ a u s h₀)) (m : ℕ) :
    ∃ c : Hy (Stage m), Usable a.p a.P a.g B (avoid a) c ∧
      ∀ j, ∃ h, Copy φ a u s h₀ h c j := by
  have hS : Std 2 S := Early.Sstd.mono (by decide)
  have hg : Ev (Scatter.Good (met a.g) s (sendChord u h₀) (Flight.rate S)) := by
    filter_upwards [hb.matched, hh, hb.rate] with _ hm hh he
    rw [← he]
    exact good hm hh
  obtain ⟨f, hc, hf⟩ := Scatter.scatter hb.p_pos (by ustd [hb.shell]) (by ustd [])
    (by ustd [hb.cell, hstd]) (by ustd [hS]) (by ugrow []) hb.gaussian.air hg m
  let g (j : Fin m) : Hy Chord := readChord a (f j)
  have legs (i j) : Leg φ a B u (h₀.sky i) ((g j).sky i) ((f j).sky i) :=
    read_leg hb (by ustd [hstd]) (hh.mono fun h => h.reaches i)
      ((NearStd.iff_dist (by ustd [hb.cell, hstd])).mpr ((hf j).2 i))
  have copy (j) := realized hb (hf j).1 (fun i => legs i j)

  let p : Hy (Plan m) :=
    ⟨a.p, a.g, B, avoid a, fun j => (g j).x,
      fun i j => lane u ((g j).sky i) i r T, fun i j => path a ((f j).sky i) i T⟩
  have hbody : Mild a.P (Ground.curry B.u) :=
    hb.mild.congr (hb.body.mono fun he => by rw [← he, Ground.curry_uncurry])
  have layout : Layout p := by
    refine ⟨hb.p_pos, hb.time, hb.echo, hbody, hb.params,
      fun i j => (legs i j).track i, .of_forall (fun i j => lane_event), ?_⟩
    refine clear_congr hc (fun j => (copy j).mono fun he => ?_)
    exact congrArg (fun q : Chord => q.x 0) he.1
  obtain ⟨c, hl, he, hu⟩ := layout.make
  refine ⟨c, hu, fun j => ⟨g j, (copy j).mono And.right, fun i => (legs i j).near,
    he.mono (fun he => congrFun he j), hl.mono ?_⟩⟩
  exact fun hl i => congrFun (congrFun hl i) j

end

/-!
## Finishing the scan

On the stage supplied by `Bench.copies`, continuity in sky gives the
desired quartet readings up to macro-infinitesimals (also when the
dual reading is cut short). At each crossing the strong scattering
law applies by near-standardness and exact stencil validity;
we prescribe polarizations to tune the complex output. Preparing
the packets with these targets gives the choir.
-/

open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Bichar Stabilization.Sweep

private theorem near_quad {α : Type} [TopologicalSpace α] {x y : Hy (Fin 4 → α)}
    (h : ∀ i, NearStd 2 (x i) (y i)) : NearStd 2 x y := by
  let f (p : (α × α) × (α × α)) := ![p.1.1, p.1.2, p.2.1, p.2.2]
  have hf : Continuous f := by
    refine continuous_pi ?_
    intro i
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd.fst
    · exact continuous_snd.snd
  have he (x : Fin 4 → α) : f ((x 0, x 1), (x 2, x 3)) = x := by
    funext i; fin_cases i <;> rfl
  simpa only [he] using (((h 0).prod (h 1)).prod ((h 2).prod (h 3))).map_const hf

private theorem sum_close {x y : Hy (Fin 4 → ℝ)} (c : ℝ)
    (h : ∀ i, NearStd 2 (c * x i) (y i)) :
    (∑ i, y i) - c * ∑ i, x i ≺₀[mac] 1 := by
  simp only [Finset.mul_sum]
  have h := (near_quad h |>.map_const
    (f := fun x => ∑ i, x i) (by fun_prop)).close
  simp only [Real.dist_eq] at h
  ugrow [h]

section
variable [SiteCore] [Ex.API] [Zoom] {d m : ℕ}
  {φ : Hy Farm} {a : Hy Shell} {B : Hy BackgroundE}
  {u : Hy U} {s : Stencil} {h₀ h : Hy Chord} {j : Fin m}

section readings
variable {v w : Hy (Fin d → U)} (hb : Input φ a B u v w)
  (hh : Ev (Ex.Eligible φ a u s h₀))
  {stage : Hy (Sweep.Stage m)}
  (hc : Copy φ a u s h₀ h stage j)
include hb hh hc

private theorem nearY (p : Fin d) (i : Fin 4) :
    NearStd 2 (Ex.y u (v p) (h₀.sky i)) (Ex.y u (v p) (h.sky i)) := by
  refine (hc.near i).map (by ustd [hb.cell, hb.lin]) ?_
  filter_upwards [hb.matched, hh, hb.lin_cont] with _ hm hh hl
  exact hm.y_continuous (hh.reaches i) (hl p)

variable [Early]

omit [SiteCore] [Ex.API] hb hh in
private theorem stop (i : Fin 4) : Ev ((h.sky i).t ≤ 2 * T) := by
  have hn := (hc.near i).map_const (f := Sky.t) ((continuous_apply 0).comp continuous_fst)
  ugrow [hn.bound, T_tick.1, T_tick.2.1]

private theorem nearZ (p : Fin d) (i : Fin 4) :
    NearStd 2 (Ex.z u (w p) (h₀.sky i)) (Ex.cutZ u (w p) (2*T) (h.sky i)) := by
  have hn : NearStd 2 (Ex.z u (w p) (h₀.sky i)) (Ex.z u (w p) (h.sky i)) := by
    refine (hc.near i).map (by ustd [hb.cell, hb.dual]) ?_
    filter_upwards [hb.matched, hh, hb.dual_cont, hb.dual_period] with _ hm hh hc hp
    exact hm.z_continuous (hh.reaches i) (hc p) (hp p)
  refine hn.of_close ?_
  let F : Hy (ℝ → Sky → Prop) := fun C e => ∀ t, e.t ≤ t →
    |Ex.cutZ u (w p) t e - Ex.z u (w p) e| ≤ C * Real.exp (-t)
  have hF : Std 2 F := by unfold F; ustd [hb.cell, hb.dual]
  have hstd : Std 2 (fun C => ∀ᶠ e in 𝓝 (h₀.sky i), F C e) :=
    by ustd [hF, (hc.near i).std]
  have he : Ev (∃ C, ∀ᶠ e in 𝓝 (h₀.sky i), F C e) := by
    filter_upwards [hb.matched, hh, hb.dual_cont, hb.dual_period] with _ hm hh hc hp
    exact hm.z_tail (hh.reaches i) (hc p) (hp p)
  obtain ⟨C, hC, hc₀⟩ := hstd.ev_exists.mp he
  have hc₁ := (hc.near i).ev (by ustd [hF, hC]) hc₀
  have bound : Ev (dist (Ex.cutZ u (w p) (2*T) (h.sky i)) (Ex.z u (w p) (h.sky i))
      ≤ C * Real.exp (-(2*T))) := by
    filter_upwards [hc₁, stop hc i] with _ hc hs using hc _ hs
  have big : Ev (2*T ≤ Real.exp (2*T)) := .of_forall ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))
  simp only [Real.exp_neg, Real.dist_eq] at bound ⊢
  ugrow [big, bound, (NearStd.refl hC).bound, T_tick.1, T_tick.2.1]

omit [SiteCore] [Ex.API] [Early] hb hh in
private theorem link (i : Fin 4) : Ev (Ex.Link u (h.sky i) (stage.lane i j) (Stencil.sign i)) :=
  hc.lane.mono fun he => by
    rw [he i]
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

omit hc in
private theorem echo (quad : Bool) (c : Hy (Cross.Choir m))
    (copies : ∀ j, ∃ h, Copy φ a u s h₀ h c.stage j)
    (pitch : ∀ j, Ev (c.pitch B j = if quad then Complex.I else 1)) :
    Slots.Echo B c v w (Ex.Y u v h₀) (Ex.Z u w h₀) quad := by
  refine ⟨pitch, fun j => ?_⟩
  obtain ⟨h, hc⟩ := copies j
  refine ⟨1, -(1/2), by ugrow [], by ugrow [], fun p => ?_, fun p => ?_⟩
  · unfold Cross.Choir.Y Ex.Y Chord.sum
    refine sum_close 1 fun i => ?_
    refine ((nearY hb hh hc p i).map_const
      (f := fun x => 1 * (Stencil.sign i * x)) (by fun_prop)).congr ?_
    filter_upwards [hb.matched, hb.body, hc.eligible, link hc i] with _ hm hb he hl
    rw [one_mul]
    exact ((hm.transit (he.reaches i)).radialY hb.symm hl (Stencil.sign_ne_zero i) _).symm
  · unfold Cross.Choir.Z Ex.Z Chord.sum
    refine sum_close (-(1/2)) fun i => ?_
    refine ((nearZ hb hh hc p i).map_const
      (f := fun x => -(1/2) * (Stencil.sign i * x)) (by fun_prop)).congr ?_
    filter_upwards [hb.matched, hb.body, hc.eligible, link hc i, stop hc i] with _ hm hb he hl hs
    rw [(hm.transit (he.reaches i)).radialZ hb.symm hl (Stencil.sign_ne_zero i) _ hs]
    ring

end readings

private def freq (s : Stage m) (j : Fin m) (i : Fin 4) : V 4 :=
  (s.lane i j).ξ (s.lane i j).event

section tuning
variable (hb : Bench φ a B u)
  (hh : Ev (Ex.Eligible φ a u s h₀))
include hb hh

private theorem law (hs : Cross.Success s) :
    Ev (Cross.Law (u.uncurry h₀.x) (h₀.ξ (Ha.met u))) := by
  filter_upwards [hb.matched, hh, hb.point, hb.body] with _ hm hh hp hu
  apply hs _ hh.valid
  have hx : h₀.x ∈ hall := lt_trans (by norm_num) (hm.transit (hh.reaches 0)).high
  rw [hu]
  exact (hp _ hx).good

variable {stage : Hy (Stage m)}
  (hc : Copy φ a u s h₀ h stage j)
include hc

private theorem near_ξ [ChangeAPI] [HeaderWorld] :
    NearStd 2 (h₀.ξ (Ha.met u)) (h.ξ (Ha.met u)) := by
  refine near_quad fun i =>
    (hc.near i).map (f := fun e => Stencil.sign i • e.cov (Ha.met u)) (by ustd [hb.cell]) ?_
  filter_upwards [hb.matched, hh] with _ hm hh
  have ht := hm.transit (hh.reaches i)
  have hr := ((matchedFace hm).chart (deck_of_transit ht)).source
  exact (continuousAt_const (y := Stencil.sign i)).smul
    ((cd_wav (n := 2) hr.sliced ht.ne).comp (f := fun e : Sky => (Ha.met u e.1, e.2))
      (h₀.sky i) ((hr.cd.comp _ contDiffAt_fst).prodMk contDiffAt_snd)).continuousAt

private theorem tune [Early] [ChangeAPI] [HeaderWorld]
    (hs : Cross.Success s) (z : ℂ) :
    Cross.StrongLaw (B.u (stage.event j)) (freq stage j) ∧
      ∃ A : Hy (Fin 4 → Ten ℂ),
        (∀ i, Target B (stage.lane i j) (A i)) ∧
        Ev (Cross.m (B.u (stage.event j)) (freq stage j) A = z) := by
  have he : Ev (u.uncurry h.x = B.u (stage.event j)) := by
    filter_upwards [hb.body, hc.event] with _ hu he
    rw [hu, he]
  have hf : Ev (h.ξ (Ha.met u) = freq stage j) := by
    refine hc.lane.mono fun hl => funext fun i => ?_
    rw [freq, hl i]
    rw [lane_freq]
    rfl
  have hu := (hc.near 0).fst.map (f := u.uncurry) (by ustd [hb.cell])
    (hb.cd_body.mono fun h => h.continuous.continuousAt) |>.congr he
  have hξ := (near_ξ hb hh hc).congr hf
  have ref := law hb hh hs
  have act : Ev (Cross.Law (B.u (stage.event j)) (freq stage j)) := by
    filter_upwards [he, hf, law hb hc.eligible hs] with _ he hf ha
    rwa [← he, ← hf]
  constructor
  · apply Cross.strongLaw hu hξ ref act
    filter_upwards [hf, hc.eligible] with _ hf he
    rw [← hf]
    exact Stencil.IsValid.balance he.valid
  obtain ⟨A, ha, how, hz⟩ := Cross.realize (z := z) hu hξ ref act (by ugrow [])
  refine ⟨A, fun i => ⟨?_, ?_⟩, hz⟩
  · filter_upwards [how, hc.event, hc.lane] with _ how he hl
    have hz : (stage.lane i j).z (stage.lane i j).event = stage.event j := by
      rw [hl i, lane_event, he]
      rfl
    rw [BackgroundE.Lorenz, hz]
    exact how i
  · have hb : Ev (‖A i‖ ≤ ‖A‖) := .of_forall (norm_le_pi_norm A i)
    ugrow [hb, ha, mac_subp]

end tuning

end

public theorem complete [SiteCore]
    [ChangeAPI] [HeaderWorld] [HeaderFace] [Flight.TrailTheory]
    [Geo.SightAPI] [Ex.API]
    [EAlg.GeometryAPI] [EAlg.Reduced.ReducedAPI] [Render.Gravity.API] [Beam.RawAPI] : API := by
  obtain ⟨s, hs⟩ := Cross.successful_stencil
  refine ⟨s, ?_⟩
  intro _ _ d m quad φ a B u v w h₀ hb hstd hh
  obtain ⟨stage, hu, copies⟩ := hb.toBench.copies hstd hh m
  choose h hc using copies
  have ht (j) := tune hb.toBench hh (hc j) hs (if quad then Complex.I else 1)
  choose A target pitch using fun j => (ht j).2
  let k : Hy (McRepair.BeamList m (Ten ℂ)) := fun i j => A j i
  obtain ⟨phase, waves, physical, out⟩ := hu.prepare k (fun i j => target j i)
  let c : Hy (Cross.Choir m) := ⟨stage, k, phase, waves⟩
  exact ⟨c, physical,
    ⟨out.active, fun j => (ht j).1, fun i j => target j i, out.prepared⟩,
    out, echo hb hh quad c (fun j => ⟨_, hc j⟩) pitch⟩

end Stabilization.Scan
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Scan.complete

end

end OAI.MathematicalPhysics.VacuumCollapse

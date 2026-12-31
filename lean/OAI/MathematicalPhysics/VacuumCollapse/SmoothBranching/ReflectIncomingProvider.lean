module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.IncomingStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Aspect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Warp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Sphere
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.DividedCotton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Angular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Incoming flux for the AF reference of visible collapse

Proof companion to ADa2.

* `NP.G.Flux`: mass law in a marked vacuum cap via Cartan curvature
  transport. Also the integration argument (`Story`).
* `ADS.Incoming`: apply with AF compact calibration, evaluating
  endpoints (static rim, tip). Then the wall-stress consequence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix
noncomputable section
open SmoothBranching.Extensions
open scoped TensorLinear

/-!
## Integrated Bondi identity in a marked cap

See Zc6.4. We need this in the proof of incoming radiation (ADa2).
We derive the local mass law by reusing the Cartan system transport
equation `NP.G.Proof.lv_difference`; no new constraint computation.

First we show that the LV component in a genuine solution
(`actualLV`) recovers a scalar charge differentiating to `cDot`.
This component is a curvature, hence at scri reads from divided Weyl
of the cap. Finally we integrate.
-/

section
namespace NP.G.Flux
open scoped TangentTactic
open _root_.Set _root_.Filter News Cartan
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### Actual LV scalar -/

variable {p : V 4} {σ : News} {T : SkyFrame} {A : Conn} {z v : V 4 → V 4}
    {w c : V 4 → ℝ}

/-- Time component. -/
def read (T : SkyFrame) (j : V 4 → Mat 6 6) (p : V 4) :=
  pair (T.Y p) (j p *ᵥ T.N p)

/-- Curvature component type at the surface. -/
structure Slot (T : SkyFrame) (j : V 4 → Mat 6 6) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ j p
  sk : skew (j p)
  ξ : j p *ᵥ T.ξ p = 0
  L : j p *ᵥ T.L p = 0

lemma Slot.cd_read {j} (h : Slot T j p) (ht : SmoothAt T p) : ContDiffAt ℝ ∞ (read T j) p :=
  cd_pair ht.cdY (h.cd.matrix_mulVec ht.cdN)

lemma Slot.sub {j k} (h : Slot T j p) (g : Slot T k p) : Slot T (j - k) p :=
  ⟨h.cd.sub g.cd, h.sk.sub g.sk,
    by simp only [Pi.sub_apply, Matrix.sub_mulVec, h.ξ, g.ξ, sub_self],
    by simp only [Pi.sub_apply, Matrix.sub_mulVec, h.L, g.L, sub_self]⟩

/-- So the full-matrix transport identity will yield a scalar identity. -/
lemma Slot.stationary {j} (h : Slot T j p) (ht : ConfigAt T A z w v σ p)
    (d : pd 0 j p + alongL A z p * j p - j p * alongL A z p = 0) :
    pd 0 (read T j) p = 0 := by
  have sk : skew (alongL A z p) := skew_evalOne _ ht.regular.good.sk _
  unfold read pair bil
  tangent_deriv
  · tensor_linear [d, ht.rows.lY, ht.rows.lN, transpose_tau, sk, h.sk, h.ξ, h.L]
  · exact ht.smooth.cdY.differentiableAt (by decide)
  · exact h.cd.differentiableAt (by decide)
  · exact ht.smooth.cdN.differentiableAt (by decide)

lemma goal_slot (ht : ConfigAt T A z w v σ p) (hs : Proof.Shear σ p)
    (hc : ContDiffAt ℝ ∞ c p) : Slot T (goalLV T σ c) p where
  cd := cd_wedge ht.smooth.cdξ
    ((ContDiffAt.sum (fun i _ =>
      (contDiffAt_pi.mp hs.cd_B i).smul (ht.smooth.cdE i))).add (hc.smul ht.smooth.cdL))
  sk := skew_wedge ..
  ξ := by
    have b := ht.basis
    tensor_linear unfolding [goalLV, wedge, dyad, pair, bil]
      [transpose_tau, b.ξξ, b.ξL, b.ξE]
  L := by
    have b := ht.basis
    tensor_linear unfolding [goalLV, wedge, dyad, pair, bil]
      [transpose_tau, b.ξL, b.LL, b.LE]

lemma read_goal (b : BasisAt T p) :
    read T (goalLV T σ c) p = c p := by
  tensor_linear unfolding [read, goalLV, wedge, dyad, pair, bil]
    [transpose_tau, b.ξY, b.ξN, b.LN, b.NE]

lemma actual_slot (ht : ConfigAt T A z w v σ p) (hk : K A (z p) = 0)
    (hl : ∀ i j, F A (z p) i j *ᵥ T.L p = 0) : Slot T (actualLV A z v) p where
  cd := by
    have hF : ContDiffAt ℝ ∞ (F A ∘ z) p := (cd_F ht.regular.cd).comp _ ht.cdZ
    unfold actualLV evalTwo
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((contDiffAt_pi.mp (ht.cdZ.pd 0 le_rfl) i).mul (contDiffAt_pi.mp ht.cdV j)).smul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hF i) j)
  sk := by
    tensor_linear unfolding [actualLV, evalTwo]
      [(ht.regular.of_le (by decide)).skew_F]
  ξ := by tensor_linear unfolding [actualLV, evalTwo, K] [ht.adapted.ξ, hk]
  L := by tensor_linear unfolding [actualLV, evalTwo] [hl]

lemma c_rate [GeometryAPI] [YMAPI] (hp : p ∈ cyl)
    (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
    (hk : K A (z p) = 0) (hl : ∀ i j, F A (z p) i j *ᵥ T.L p = 0)
    (hy : ym A (z p) = 0) :
    pd 0 (read T (actualLV A z v)) p = cDot σ p := by
  -- Any c with the stipulated derivative here.
  let c (x : V 4) := x 0 * cDot σ p
  have cd : ContDiffAt ℝ ∞ c p := (contDiffAt_pi.mp contDiffAt_id 0).mul contDiffAt_const
  have dc : pd 0 c p = cDot σ p := by unfold c; tangent_deriv; simp
  have t := ht.self_of_nhdsWithin hp
  let J := actualLV A z v - goalLV T σ c
  have d : pd 0 J p + alongL A z p * J p - J p * alongL A z p = 0 :=
    Proof.lv_difference hp ht hk hy cd dc
  have a := actual_slot t hk hl
  have b := goal_slot t ⟨hp, ht.mono fun _ e => e.angular⟩ cd
  have q := (a.sub b).stationary t d
  have e : read T (actualLV A z v) =ᶠ[𝓝[cyl] p] fun y => read T J y + c y := by
    filter_upwards [ht] with y t
    have k : read T (goalLV T σ c) y = c y := read_goal t.basis
    rw [← k]
    simp only [read, J, Pi.sub_apply]
    tensor_linear unfolding [pair, bil]
  have da := (a.cd_read t.smooth).differentiableAt (by decide)
  have dj := ((a.sub b).cd_read t.smooth).differentiableAt (by decide)
  have dc' := cd.differentiableAt (by decide)
  rw [pd0_congr hp e da (dj.add dc'), pd_fun_add dj dc', q, zero_add, dc]

/-! ### Canonical Cartan connection in a vacuum cap -/

def m (a : Cap) (x : V 4) := sliceCoframe (a.g x)
def conn (a : Cap) := canon a.g (m a)
def I (a : Cap) := canonI a.g (m a) a.Ω

structure Vacuum (a : Cap) (x : V 4) : Prop where
  ev : ∀ᶠ y in 𝓝 x, a.Vacuum ∞ y

namespace Vacuum

variable {a : Cap} {x : V 4} (h : Vacuum a x)

lemma omega (a : Cap) : omegaOf (I a) = a.Ω := omegaOf_canonI ..

lemma top (a : Cap) (x : V 4) : pair (I a x) X = a.Ω x :=
  (pair_X_right _).trans (congrFun (omega a) x)

include h

lemma self : a.Vacuum ∞ x := h.ev.self_of_nhds

lemma eventually : ∀ᶠ y in 𝓝 x, Vacuum a y :=
  h.ev.eventually_nhds.mono fun _ v => ⟨v⟩

lemma freq : ∃ᶠ y in 𝓝 x, a.Ω y ≠ 0 ∧ Vacuum a y :=
  (mem_closure_iff_frequently.mp h.self.dense.self_of_nhds).and_eventually h.eventually

lemma approach {s : Set (V 4)} (hs : ∀ y, a.Ω y ≠ 0 → Vacuum a y → y ∈ s) :
    x ∈ closure (interior s) := by
  rw [mem_closure_iff_frequently]
  refine h.freq.mono fun y ⟨ne, v⟩ => mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [v.self.cd_Ω.continuousAt.eventually_ne ne, v.eventually]
    with z n w using hs z n w

lemma framed : Framed a.g (m a) ∞ x := Framed.slice h.self.cd_g h.self.sliced

lemma framed4 : Framed a.g (m a) 4 x := h.framed.of_le (by decide)

lemma metric_eq : metric (conn a x) = a.g x := h.framed.canon_metric

variable [GeometryAPI]

lemma regular : Regular (conn a) ∞ x := regular_canon h.framed
lemma reg1 : Regular (conn a) 1 x := h.regular.of_le (by decide)

lemma cdI : ContDiffAt ℝ ∞ (I a) x := cd_canonI h.framed h.self.cd_Ω
lemma diffI : DifferentiableAt ℝ (I a) x := h.cdI.differentiableAt (by decide)

lemma vac : Vac (conn a) (I a) 0 x :=
  vac_canon h.framed4 (h.self.cd_Ω.of_le (by decide)) (h.approach fun y n v =>
    ⟨n, by rw [mul_zero, zero_smul]; exact v.self.ricci.self_of_nhds n⟩)

lemma k : K (conn a) x = 0 := h.vac.normal.1

lemma FI : ∀ i j, F (conn a) x i j *ᵥ I a x = 0 :=
  (vac_boundary (h.regular.of_le (by decide)) (h.cdI.of_le (by decide))
    (h.approach fun _ _ v => v.vac)).2.2.2.2

lemma ym_zero [YMAPI] : ym (conn a) x = 0 :=
  YMAPI.ym_vanish (I := I a) (h.regular.of_le (by decide)) (h.approach fun y n v =>
    ⟨v.vac.normal, v.cdI.of_le (by decide), v.vac.parallel, by rwa [top]⟩)

lemma rep : Matches (conn a) a.g a.Ω x (I a x) where
  metric_eq := h.metric_eq.symm
  christ_eq := Coord.christ_congr (h.eventually.mono fun _ v => v.metric_eq.symm)
  scale_deriv u := by
    rw [← omega, fderiv_apply_eq_sum_pd]
    tensor_linear unfolding [pair, bil, evalOne]
      [pd_omegaOf h.regular.good.sk h.diffI h.vac.parallel]

lemma decomp : ∃ s : ℝ, I a x = a.Ω x • Y (conn a x) + s • X +
    evalOne (e (conn a x)) (Coord.gradUp a.g a.Ω x) := by
  have r := parallel_decomp h.regular.good h.diffI h.vac.parallel
  rw [omega, Coord.gradUp, toMetric, h.metric_eq] at r
  exact ⟨_, r⟩

lemma wc [Quiet.WeylAPI] : wCurv (conn a) x = a.Ω x • a.d x :=
  (curvature_canon h.framed4).2.trans (Quiet.WeylAPI.divided h.self (by decide))

end Vacuum

/-! ### At scri -/

namespace Vacuum

variable [GeometryAPI] [Quiet.WeylAPI] {a : Cap} {x : V 4} (h : Vacuum a x)
include h

lemma Fe (hx : a.Ω x = 0) (i j k : Fin 4) :
    F (conn a) x i j *ᵥ e (conn a x) k =
      (-∑ l, Coord.gradUp a.g a.Ω x l * a.d x l k i j) • X := by
  have hc := divided_cotton h.reg1 h.self.cd_d.continuousAt
    (h.framed.isMetricAt.gradUp_contDiffAt h.self.cd_Ω).continuousAt ?_ i j k
  swap
  · refine h.freq.mono fun y ⟨n, v⟩ => ⟨v.k, _, n, v.wc, ?_⟩
    obtain ⟨s, hs⟩ := v.decomp
    exact ⟨s, fun i j => hs ▸ v.FI i j⟩
  have b := h.regular.good.basis
  apply b.ext_pair
  · tensor_linear unfolding [pair, bil, K] [transpose_tau, h.reg1.skew_F, h.k, b.null]
  · rw [hc, pair_smul_right, Cartan.pair_comm, b.unit, mul_one]
  · tensor_linear unfolding [pair, bil, wCurv] [h.wc, hx, transpose_tau, b.orth]

lemma simple (hx : a.Ω x = 0) (i j : Fin 4) :
    ∃ u, pair X u = 0 ∧ F (conn a) x i j = wedge X u := by
  have b := h.regular.good.basis
  refine ⟨-(F (conn a) x i j *ᵥ Y (conn a x)), ?_, ?_⟩
  · tensor_linear unfolding [pair, bil, K] [transpose_tau, h.reg1.skew_F, h.k]
  · refine b.skew_ext (h.reg1.skew_F i j) (skew_wedge ..) ?_ ?_
    · rw [wedge_mulVec]
      tensor_linear unfolding [pair, bil, K] [transpose_tau, h.reg1.skew_F, h.k, b.null]
    · intro k
      rw [wedge_mulVec]
      tensor_linear unfolding [pair, bil] [transpose_tau, h.reg1.skew_F,
        b.orth, h.Fe hx, b.unit]

end Vacuum

/-! ### Scalar mass aspect for a marked cap -/

structure Field where
  a : Cap
  z : V 4 → V 4
  w : V 4 → ℝ
  v : V 4 → V 4
  σ : News

namespace Field

def l (f : Field) := pd 0 f.z

def charge (f : Field) (p : V 4) : ℝ :=
  -(f.w p * eval4 (f.a.d (f.z p)) (f.l p) (f.v p) (f.l p) (f.v p))

def mass (f : Field) (p : V 4) : ℝ :=
  (f.charge p - ∑ i, ∑ j, f.σ p i j * pd 0 f.σ p i j) / 2

structure Ink (f : Field) (p : V 4) : Prop where
  vacuum : ∀ᶠ x in 𝓝 (f.z p), f.a.Vacuum ∞ x
  zero : f.a.Ω (f.z p) = 0
  cdZ : ContDiffAt ℝ ∞ f.z p
  grad : Coord.gradUp f.a.g f.a.Ω (f.z p) = f.w p • f.l p
  round : RoundAt f.a.g f.a.Ω f.z f.w f.v p
  shear : ShearAt f.a.g f.z f.w f.v f.σ p

end Field

namespace Field
variable {f : Field}

def A' (f : Field) := conn f.a
def frame (f : Field) := canonical f.A' f.z f.w f.v

lemma Ink.vac (h : f.Ink p) : Vacuum f.a (f.z p) := ⟨h.vacuum⟩

lemma Ink.cd_charge (h : f.Ink p) : ContDiffAt ℝ ∞ f.charge p := by
  have d := h.vac.self.cd_d.comp _ h.cdZ
  simp only [contDiffAt_pi] at d
  have cl : ContDiffAt ℝ ∞ f.l p := h.cdZ.pd 0 (by decide)
  have l := contDiffAt_pi.mp cl
  have r := contDiffAt_pi.mp h.round.cdV
  exact (h.round.cdW.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ContDiffAt.sum fun k _ => ContDiffAt.sum fun a _ =>
      ((((d i j k a).mul (l i)).mul (r j)).mul (l k)).mul (r a))).neg

lemma Ink.cdS (h : f.Ink p) : ContDiffAt ℝ ∞ (pd 0 f.σ) p := h.shear.1.cd.pd 0 (by decide)

lemma Ink.cd_mass (h : f.Ink p) : ContDiffAt ℝ ∞ f.mass p :=
  (h.cd_charge.sub (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (h.shear.1.cd.matrix_elem i j).mul (h.cdS.matrix_elem i j))).div_const _

section
variable [GeometryAPI] [Quiet.WeylAPI]

lemma Ink.mark (h : f.Ink p) :
    MarkAt f.A' f.a.g f.a.Ω (I f.a) f.z f.w f.v p where
  round := h.round
  regular := h.vac.regular
  cdZ := h.cdZ
  cdI := h.vac.cdI
  diffΩ := h.vac.self.cd_Ω.differentiableAt (by decide)
  representative := h.vac.rep
  zero := h.zero
  orth := (Vacuum.top ..).trans h.zero
  parallel := h.vac.vac.parallel
  k := h.vac.k
  simple := h.vac.simple h.zero

/-- Use the formula F e = (divided Weyl component) X at scri.
The normalization of Y by round position gives the scale factor. -/
lemma Ink.read_actual (h : f.Ink p) (ht : ConfigAt f.frame (conn f.a) f.z f.w f.v f.σ p) :
    read f.frame (actualLV (conn f.a) f.z f.v) p = f.charge p := by
  have r := ht.basis.ξY
  rw [ht.adapted.ξ] at r
  obtain ⟨c, e⟩ := ht.adapted.N
  tensor_linear unfolding [read, actualLV, evalTwo, charge, eval4, pair, bil, K, l, evalOne]
    [e, h.vac.k, h.vac.Fe h.zero, h.grad, r, transpose_tau]

lemma charge_rate [YMAPI] [GAPI] (hp : p ∈ cyl)
    (hf : ∀ᶠ y in 𝓝[cyl] p, f.Ink y) :
    pd 0 f.charge p = cDot f.σ p := by
  have e : ∀ᶠ y in 𝓝[cyl] p,
      ConfigAt f.frame f.A' f.z f.w f.v f.σ y ∧ f.frame.L y = I f.a (f.z y) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr hf, self_mem_nhdsWithin]
      with y g m using config_of_shear m (g.mono fun _ h => h.mark) (g.mono fun _ h => h.shear)
  have h := hf.self_of_nhdsWithin hp
  obtain ⟨t, j⟩ := e.self_of_nhdsWithin hp
  have l : ∀ i k, F f.A' (f.z p) i k *ᵥ f.frame.L p = 0 := by rw [j]; exact h.vac.FI
  rw [← c_rate hp (e.mono fun _ h => h.1) h.vac.k l h.vac.ym_zero]
  exact pd0_congr hp ((hf.and e).mono fun _ u => (u.1.read_actual u.2.1).symm)
    (h.cd_charge.differentiableAt (by decide))
    (((actual_slot t h.vac.k l).cd_read t.smooth).differentiableAt (by decide))

def density (f : Field) (p : V 4) : ℝ :=
  (∑ i, ∑ j, pd 0 f.σ p i j ^ 2) / 2

def escape (f : Field) (p : V 4) : ℝ :=
  ∑ i, da i (radB f.σ) p i

lemma mass_rate [YMAPI] [GAPI] (hp : p ∈ cyl)
    (hf : ∀ᶠ y in 𝓝[cyl] p, f.Ink y) :
    pd 0 f.mass p = -f.density p - f.escape p / 2 := by
  have h := hf.self_of_nhdsWithin hp
  unfold mass
  tangent_deriv
  · rw [charge_rate hp hf]
    tensor_linear unfolding [cDot, radA, density, escape]
  · exact h.cd_charge.differentiableAt (by decide)
  · exact h.shear.1.cd.differentiableAt (by decide)
  · exact h.cdS.differentiableAt (by decide)

end

/-! ### Angular mean -/

open MeasureTheory

lemma incl : Continuous (fun x : sph 2 => x.1) := continuous_subtype_val

lemma ci {f : sph 2 → ℝ} (hf : Continuous f) : Integrable f (sph.prob 2) :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-- Divergence integrates to zero: write it as a sum of rotation derivatives
(as in `Man.Sphere.Divergence` for the Euclidean theorem). -/
lemma divergence {B : V 4 → V 3} {t : ℝ}
    (cd : ∀ x, rad x = 1 → ContDiffAt ℝ 1 B (tx t x))
    (tan : ∀ x, rad x = 1 → x ⬝ᵥ B (tx t x) = 0) :
    (∫ x : sph 2, ∑ i, da i B (tx t x.1) i ∂sph.prob 2) = 0 := by
  let R (i j : Fin 3) : V 3 →ₗ[ℝ] V 3 := {
    toFun := fun x => x j • (1 : Mat 3 3) i - x i • (1 : Mat 3 3) j
    map_add' := by intro _ _; tensor_linear
    map_smul' := by intro _ _; rw [RingHom.id_apply]; tensor_linear }
  have re (i j : Fin 3) (x) :
      R i j x = x j • (1 : Mat 3 3) i - x i • (1 : Mat 3 3) j := rfl
  let u (i j : Fin 3) (x : V 3) := x j * B (tx t x) i
  let d (i j : Fin 3) (x : V 3) := fderiv ℝ (u i j) x (R i j x)
  have cdU (i j) x h : ContDiffAt ℝ 1 (u i j) x :=
    (contDiffAt_pi.mp contDiffAt_id j).mul (contDiffAt_pi.mp
      ((cd x h).comp x (contDiffAt_const.tx contDiffAt_id)) i)
  have alg (x : V 3) (h : rad x = 1) : ∑ i, da i B (tx t x) i = ∑ i, ∑ j, d i j x := by
    have eq (i j) : d i j x = (R i j x) j * B (tx t x) i +
        x j * (x j * da i B (tx t x) i - x i * da j B (tx t x) i) := by
      have rr : tx 0 (R i j x) = x j • ea i (tx t x) - x i • ea j (tx t x) := by
        simp only [ea, q, sp_tx, ← tx_smul, mul_zero, ← tx_sub, sub_zero]
        congr 1
        tensor_linear [re i j x]
      unfold d u
      tangent_deriv
      · rw [rr, map_sub, map_smul, map_smul]
        rfl
      · exact (cd x h).differentiableAt one_ne_zero
    have n : x ⬝ᵥ x = 1 := by rw [← rad_sq, h, one_pow]
    have a : ∑ j, x j • da j B (tx t x) = 0 := by
      simpa only [sp_tx] using da_tangent B (tx_mem_cyl (t := t) |>.mpr h)
    tensor_linear [eq, fun i j => re i j x, tan x h, a, n]
  have di i j : Integrable (fun x : sph 2 => d i j x.1) (sph.prob 2) :=
    ci (continuous_iff_continuousAt.mpr fun x =>
      (((cdU i j _ (sph.rad_incl x)).continuousAt_fderiv one_ne_zero).clm_apply
        (R i j).continuous_of_finiteDimensional.continuousAt).comp incl.continuousAt)
  simp_rw [fun x : sph 2 => alg x.1 (sph.rad_incl x)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => di i j))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => di i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : ∫ x, d i j x ∂roundArea 3 = 0 :=
    Round.integral_skew _ (fun x => by tensor_linear [re i j x]) (cdU i j)
  rw [sph.prob, integral_smul_measure]
  change _ • (∫ x, d i j (sph.incl x) ∂sph.area 2) = 0
  rw [sph.mp_incl.integral_comp sph.me_incl, hz, smul_zero]

lemma stamp (t : ℝ) (x : sph 2) : tx t x.1 ∈ cyl :=
  tx_mem_cyl.mpr (sph.rad_incl x)

def mean (m : V 4 → ℝ) (t : ℝ) : ℝ := ∫ x : sph 2, m (tx t x.1) ∂sph.prob 2

local notation "dμ" => (volume.prod (sph.prob 2) : Measure (ℝ × sph 2))

/-- Hypotheses for the integrated law. We take u increasing toward the vertex.
No decay rate for the shear is needed here: instead supply the limit of the
mass aspect. `D` permits extending by zero to earlier times. -/
structure Story (f : Field) (D : ℝ × sph 2 → ℝ) (a : ℝ) : Prop where
  ink : ∀ p ∈ cyl, a ≤ p 0 → f.Ink p
  rim : ∀ x : sph 2, f.mass (tx a x.1) = 1
  late : ∀ x : sph 2, Tendsto (fun p : ℝ × sph 2 => f.mass (tx p.1 p.2.1))
    (atTop ×ˢ 𝓝 x) (𝓝 0)
  cont : Continuous D
  early : ∀ p, p.1 ≤ a → D p = 0
  inside : ∀ p, a < p.1 → D p = f.density (tx p.1 p.2.1)

namespace Story
variable {D : ℝ × sph 2 → ℝ} {a t : ℝ} (h : f.Story D a)
include h

lemma plate (ht : a ≤ t) (x : sph 2) : f.Ink (tx t x.1) := h.ink _ (stamp t x) ht

lemma near {x : V 3} (ht : a < t) : ∀ᶠ p in 𝓝[cyl] (tx t x), f.Ink p := by
  have e : ∀ᶠ p in 𝓝 (tx t x), a < p 0 := (continuous_apply _).continuousAt.eventually
    (lt_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with p hp e
  exact h.ink _ hp e.le

lemma intM (ht : a ≤ t) : Integrable (fun x : sph 2 => f.mass (tx t x.1)) (sph.prob 2) :=
  ci (continuous_iff_continuousAt.mpr fun x => (h.plate ht x).cd_mass.continuousAt.comp
    (f := fun x : sph 2 => tx t x.1) (continuous_const.tx incl).continuousAt)

lemma limit : Tendsto (mean f.mass) atTop (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε he => ?_
  obtain ⟨r, hr, hr'⟩ := exists_between he
  have bd : ∀ᶠ q in atTop ×ˢ 𝓝ˢ (univ : Set (sph 2)), ‖f.mass (tx q.1 q.2.1)‖ ≤ r :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ =>
      (h.late x).norm.eventually (ge_mem_nhds (by simpa))
  filter_upwards [bd.curry] with t b
  calc
    ‖mean f.mass t‖ ≤ r * (sph.prob 2).real univ := norm_integral_le_of_norm_le_const
      (.of_forall fun x => b.self_of_nhdsSet x (mem_univ x))
    _ < ε := by simpa

/-- Integrate the mass decrease two ways: time first (`ray`) or angle first
(`slice`, yielding the identical integral for density). -/
def dec (f : Field) (p : ℝ × sph 2) := -pd 0 f.mass (tx p.1 p.2.1)

lemma contDec (q : ℝ × sph 2) (hq : a ≤ q.1) : ContinuousAt (dec f) q :=
  let m := (h.plate hq q.2).cd_mass.pd (m := ∞) 0 (by decide)
  (m.continuousAt.comp (f := fun q : ℝ × sph 2 => tx q.1 q.2.1)
    (continuous_fst.tx (incl.comp continuous_snd)).continuousAt).neg

lemma ray (ht : a ≤ t) (x : sph 2) :
    (∫ u in Ioc a t, dec f (u, x)) = 1 - f.mass (tx t x.1) := by
  have d : ∀ u ∈ uIcc a t, HasDerivAt (fun u => -(f.mass (tx u x.1))) (dec f (u, x)) u := by
    rw [uIcc_of_le ht]
    exact fun u hu => (hasDerivAt_tx_left
      ((h.plate hu.1 x).cd_mass.differentiableAt (by decide))).neg
  have c : ContinuousOn (fun u => dec f (u, x)) (uIcc a t) := by
    rw [uIcc_of_le ht]
    exact fun u hu => ((h.contDec _ hu.1).comp_of_eq
      (continuousAt_id.prodMk_nhds continuousAt_const) rfl).continuousWithinAt
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable, neg_sub_neg,
    h.rim]

lemma escaped (ht : a < t) : mean f.escape t = 0 := by
  have s (x) (hx : rad x = 1) : Proof.Shear f.σ (tx t x) :=
    ⟨tx_mem_cyl.mpr hx, (h.near ht).mono fun _ i => i.shear.1⟩
  exact divergence (fun x hx => (s x hx).cd_B.of_le (by decide))
    (fun x hx => by simpa only [sp_tx] using (s x hx).B_tan)

omit h in
lemma int_strip {F : ℝ × sph 2 → ℝ} (hF : ∀ p, a ≤ p.1 → ContinuousAt F p) :
    Integrable F ((volume.restrict (Ioc a t)).prod (sph.prob 2)) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  have c : ContinuousOn F (Icc a t ×ˢ univ) :=
    fun p hp => (hF p hp.1.1).continuousWithinAt
  exact (c.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

variable [GeometryAPI] [Quiet.WeylAPI] [YMAPI] [GAPI]

lemma slice (ht : a < t) :
    (∫ x, dec f (t, x) ∂sph.prob 2) = ∫ x, D (t, x) ∂sph.prob 2 := by
  have i : Integrable (fun x => D (t, x)) (sph.prob 2) :=
    ci (h.cont.comp (continuous_const (y := t) |>.prodMk continuous_id))
  have j : Continuous (fun x => dec f (t, x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (h.contDec (t, x) ht.le).comp_of_eq (continuousAt_const.prodMk_nhds continuousAt_id) rfl
  rw [← sub_eq_zero, ← integral_sub (ci j) i]
  have eq (x : sph 2) : dec f (t, x) - D (t, x) = f.escape (tx t x.1) / 2 := by
    rw [h.inside _ ht, dec, mass_rate (stamp t x) (h.near ht)]
    dsimp
    ring
  simp_rw [eq, integral_div]
  change mean f.escape t / 2 = 0
  rw [h.escaped ht, zero_div]

lemma pocket (ht : a ≤ t) :
    (∫ p in Ioc a t ×ˢ univ, D p ∂dμ) = 1 - mean f.mass t := by
  rw [← Measure.restrict_prod_eq_prod_univ,
    integral_prod _ (int_strip (fun _ _ => h.cont.continuousAt)),
    ← setIntegral_congr_fun measurableSet_Ioc (fun u hu => h.slice hu.1),
    ← integral_prod _ (int_strip h.contDec), integral_prod_symm _ (int_strip h.contDec)]
  simp_rw [h.ray ht]
  rw [integral_sub (integrable_const _) (h.intM ht)]
  simp [mean]

theorem flux :
    Integrable D dμ ∧ (∫ p, D p ∂dμ) = 1 := by
  let s (t : ℝ) := Icc (-t) t ×ˢ (univ : Set (sph 2))
  have cover : AECover dμ atTop s := by
    refine ⟨.of_forall fun p => ?_, fun t => measurableSet_Icc.prod .univ⟩
    filter_upwards [eventually_ge_atTop p.1, eventually_ge_atTop (-p.1)]
      with t ht ht' using ⟨⟨neg_le.mp ht', ht⟩, mem_univ _⟩
  have lim : Tendsto (fun t => ∫ p in s t, D p ∂dμ) atTop (𝓝 1) := by
    refine (show Tendsto (fun t => 1 - mean f.mass t) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := 1)).sub h.limit).congr' ?_
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (-a)] with t ht ht'
    symm
    rw [← h.pocket ht]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (cover.measurableSet t)
    · exact prod_mono (fun _ u => ⟨(neg_le.mp ht').trans u.1.le, u.2⟩) Subset.rfl
    · exact fun p hp => h.early p (not_lt.mp fun gt => hp.2 ⟨⟨gt, hp.1.1.2⟩, hp.1.2⟩)
  have n (p) : 0 ≤ D p := by
    rcases le_or_gt p.1 a with w|w
    · exact (h.early _ w).ge
    rw [h.inside _ w]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by norm_num)
  have i := cover.integrable_of_integral_tendsto_of_nonneg_ae 1
    (fun _ => h.cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ))
    (.of_forall n) lim
  exact ⟨i, cover.integral_eq_of_tendsto 1 i lim⟩

end Story
end Field
end NP.G.Flux
end

section
namespace ADS
open _root_.Set _root_.Filter MeasureTheory
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Incoming
open Exit Exit.AF Cartan News NP NP.G NP.G.Flux

/-! ## The compact transverse slot

We need a transverse null normal v, satisfying

  w² g(v, ∂u z) = 1.

To also have boundedness at late times, we make it using the
scaled scri columns w² ∂u z and w ∂angle z.
-/

def assemble (s : Mat 4 4 × V 4 × (Fin 3 → V 4)) : V 4 :=
  lastSlot s.1 s.2.1 s.2.2 (s.1 *ᵥ s.2.1)

variable {g : Mat 4 4} {l : V 4}

lemma trans (hg : Sliced g) (hl : l ≠ 0) : bil g (g *ᵥ l) l ≠ 0 := by
  intro e
  have k : g *ᵥ l = 0 := dotProduct_self_eq_zero.mp e
  apply hl
  rw [← Matrix.one_mulVec l, ← Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg.det_ne),
    ← Matrix.mulVec_mulVec, k, Matrix.mulVec_zero]

lemma cd_assemble (hg : Sliced g) (hl : l ≠ 0) (E : Fin 3 → V 4) :
    ContDiffAt ℝ ∞ assemble (g,l,E) := by
  have a := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (g,l,E))
  have b := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := (g,l,E))
  have e := contDiffAt_pi.mp b.snd
  have f := a.matrix_mulVec b.fst
  have t := ((a.bil f b.fst).inv (trans hg hl)).smul f
  have u := t.sub (ContDiffAt.sum (s := Finset.univ) fun i _ => (a.bil t (e i)).smul (e i))
  exact u.sub (((a.bil u u).div_const _).smul b.fst)

section
variable (m : Model) (c : V 4)

-- Compact expressions evaluated at tick c₀. path=w² ∂u z and
-- air=w ∂angle z; the division by tick in air will be harmless.

def chart := m.f.g (m.line.pos c)
def path := (-(m.line.lam c ^ 2)) • pd 0 m.line.pos c
def air (i : Fin 3) := rise m c • pd i.succ m.line.pos c
def slotV := assemble (chart m c, path m c, air m c)

def w := rise m ∘ dial m
def v := slotV m ∘ dial m

end

variable {m : Model} {c : V 4}

section
variable (h : m.Margin ∞ c)
include h

lemma path_ne : path m c ≠ 0 :=
  smul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h.lam.ne'))
    (fun e => h.past.ne (congrFun e 0))

lemma cd_path : ContDiffAt ℝ ∞ (path m) c :=
  (h.cd_lam.pow 2).neg.smul (h.cd_pos.pd _ (by decide))

lemma cd_chart : ContDiffAt ℝ ∞ (chart m) c := h.field.cd_g.comp _ h.cd_pos

lemma cd_rise (hc : c 0 ≠ 0) : ContDiffAt ℝ ∞ (rise m) c :=
  h.cd_lam.div (contDiffAt_pi.mp contDiffAt_id 0) hc

lemma cd_slotV (hc : c 0 ≠ 0) : ContDiffAt ℝ ∞ (slotV m) c :=
  have e : ContDiffAt ℝ ∞ (air m) c := contDiffAt_pi.mpr
    (fun i => (cd_rise h hc).smul (h.cd_pos.pd i.succ (by decide)))
  ContDiffAt.comp c (g := assemble)
    (cd_assemble h.field.sliced (path_ne h) _) ((cd_chart h).prodMk ((cd_path h).prodMk e))

end

/-! ## Matching the NP.G round cut and shear inputs -/

variable {b : Box} {u : ℝ} {x : V 3}

lemma w_tx : w m (tx u x) = buoy m u x := by rw [w, Function.comp_apply, dial_tx]; rfl
lemma v_tx : v m (tx u x) = slotV m (slot m u x) := by rw [v, Function.comp_apply, dial_tx]

lemma q_tx (hx : rad x = 1) : q (tx u x) = Exit.screen x := by
  rw [NP.q, sp_tx, screen_unit hx]

section
variable (h : Step m ∞ u x)
include h

lemma path_slot : path m (slot m u x) = normal m u x := by
  rw [normal, land, h.margin.grad, smul_smul, slot_time, buoy, path]
  congr 1
  field_simp [h.pos.ne']

lemma normal_track :
    normal m u x = (buoy m u x ^ 2) • pd 0 m.track (tx u x) := by
  rw [h.track_time, smul_smul, sq, mul_inv_cancel_right₀ h.buoy_pos.ne']
  rfl

lemma complete (hx : rad x = 1) :
    G.Screen (tx u x) (chart m (slot m u x)) (path m (slot m u x)) (air m (slot m u x)) := by
  rw [path_slot h]
  have B := h.bank hx
  change G.Screen _ _ _ (fun i => buoy m u x • W m u x i)
  refine ⟨tx_mem_cyl.mpr hx, B.symm, B.null, ?_, ?_, ?_⟩
  · intro i
    rw [bil_smul_right]
    exact mul_eq_zero_of_right _ (B.orth i)
  · intro i j
    rw [bil_smul_left, bil_smul_right, ← mul_assoc, ← sq, q_tx hx]
    exact B.gram i j
  · rw [sp_tx]
    tensor_linear [B.radial]

lemma admitted [GAPI] (hx : rad x = 1) : Admissible m u x (v m (tx u x)) := by
  rw [v_tx]
  have L : LastSlot (m.f.g (land m u x)) _ _ (slotV m (slot m u x)) :=
    GAPI.lastSlot_valid (complete h hx) _ (trans h.sliced (path_ne h.margin))
  rw [path_slot h] at L
  refine ⟨L.vv, fun i => ?_, (bil_comm h.sliced.isSymm ..).trans L.vl⟩
  apply (mul_eq_zero.mp _).resolve_left h.buoy_pos.ne'
  rw [← bil_smul_right]
  exact L.ve i

lemma sum_W (i) : ∑ j, q (tx u x) j i • W m u x j = W m u x i := by
  rw [NP.q, sp_tx]
  tensor_linear [h.radial]

lemma da_track (i) : da i m.track (tx u x) = W m u x i := by
  rw [da_eq_sum]
  simp only [← pd_tx_right (h.track_cd.differentiableAt h.low), track_tx, h.pd_land]
  exact sum_W h i

lemma angular : AngularAt (half m) (tx u x) := by
  have a := h.laws.stfP
  have b' := h.laws.stfQ
  rw [slot_sp] at a b'
  refine ⟨h.cd_half (by decide), ?_, ?_, ?_⟩
  · rw [half, dial_tx, Lace.sigma, Matrix.IsSymm]
    tensor_linear [(match_zero ..).mp a.symm, (match_zero ..).mp b'.symm]
  · rw [half, dial_tx, Lace.sigma, sp_tx]
    tensor_linear [(match_zero ..).mp a.radial, (match_zero ..).mp b'.radial]
  · rw [half, dial_tx, Lace.sigma, Matrix.trace_sub, Matrix.trace_smul,
      (match_zero ..).mp a.trace, (match_zero ..).mp b'.trace, smul_zero, sub_zero]

end

section
variable (h : Patch b m ∞ u x)
include h

lemma da_cut (i) : da i m.track (tx u x) = pd i (b.cut u) x := by
  rw [da_track h.toStep, h.pd_cut]

/-- Angular derivatives in `NP.G` use the projected fields, whereas
the AF model computations use spatial coordinate fields. These first
derivatives of z agree even in a neighborhood (z homogeneous
of degree zero). So for second derivatives we just
project the outer derivative slot. -/
lemma d₂_cut (i j) :
    d₂ b.c.g m.track i j (tx u x) =
      ∑ k, q (tx u x) k i • Coord.acc b.c.g (b.cut u) x k j := by
  have near : ∀ᶠ y in 𝓝 x, Patch b m ∞ u y :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually h.eventually
  have eq : (fun y => da j m.track (tx u y)) =ᶠ[𝓝 x] pd j (b.cut u) :=
    near.mono fun _ a => da_cut a _
  have d := (cd_da (m := 1) h.track_cd (by decide) j).differentiableAt one_ne_zero
  rw [d₂, da_eq_sum]
  simp only [← pd_tx_right d, eq.pd_eq, track_tx, da_track h.toStep, Coord.acc,
    Coord.along, h.pd_cut, h.cut]
  tensor_linear unfolding [Coord.christApply] [sum_W h.toStep]

lemma grad :
    Coord.gradUp b.c.g b.c.Ω (m.track (tx u x)) =
      w m (tx u x) • pd 0 m.track (tx u x) := by
  rw [h.track_time, track_tx, w_tx, smul_smul, mul_inv_cancel₀ h.buoy_pos.ne', one_smul,
    h.grad.self_of_nhds]

variable [GAPI]

lemma round (hx : rad x = 1) : RoundAt b.c.g b.c.Ω m.track (w m) (v m) (tx u x) where
  positive := by rw [w_tx]; exact h.buoy_pos
  cdW := by
    refine ContDiffAt.comp _ (g := rise m) ?_ (h.dial_cd ∞)
    rw [dial_tx]; exact cd_rise h.margin h.pos.ne'
  cdV := by
    refine ContDiffAt.comp _ (g := slotV m) ?_ (h.dial_cd ∞)
    rw [dial_tx]; exact cd_slotV h.margin h.pos.ne'
  cut i j := by
    rw [w_tx, track_tx, da_track h.toStep, da_track h.toStep, ← h.metric.self_of_nhds, q_tx hx]
    exact h.round hx i j
  gradient y := by
    rw [← bil_smul_left, ← grad h, Tide.grad_bil]
    rw [track_tx, ← h.metric.self_of_nhds]
    exact h.sliced
  null := by
    rw [track_tx, ← h.metric.self_of_nhds]
    exact (admitted h.toStep hx).1
  normal i := by
    rw [track_tx, da_track h.toStep, ← h.metric.self_of_nhds]
    exact (admitted h.toStep hx).2.1 i
  transverse := by
    rw [w_tx, track_tx, ← h.metric.self_of_nhds, ← bil_smul_right, ← normal_track h.toStep,
      bil_comm h.sliced.isSymm]
    exact (admitted h.toStep hx).2.2

/-- Identify σ with TF transverse second form, using the compact
frame calculation `Patch.second` and its TF component `Step.lift_eq`.
We can project the first index: σ, q already angular. -/
lemma shear [GeometryAPI] [CEFE.BridgeAPI] (hx : rad x = 1) :
    ShearAt b.c.g m.track (w m) (v m) (half m) (tx u x) := by
  have a := angular h.toStep
  let r := pair (lift m u x (v m (tx u x))) (m.line.N m.f (slot m u x))
  have e (i j) :
      -(w m (tx u x) ^ 2 * Coord.second b.c.g (b.cut u) x (v m (tx u x)) i j)
        + q (tx u x) i j * r =
      -(half m (tx u x) i j) := by
    have k := admitted h.toStep hx
    rw [w_tx, ← h.scale, ← h.second k i j, q_tx hx, half, dial_tx]
    exact h.lift_eq k hx i j
  refine ⟨a, -r, fun i j => ?_⟩
  rw [track_tx, d₂_cut h, ← h.cut]
  have s : sp (tx u x) ⬝ᵥ sp (tx u x) = 1 := by rw [sp_tx, ← rad_sq, hx, one_pow]
  tensor_linear unfolding [Coord.second, bil, NP.q] [e, s, a.symm, a.tangent]

end

/-! ## The tip -/

open Asymptotics in
/-- Limit of f(s,x)/s from strict differentiability. -/
lemma quotient {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} (hf : ContDiffAt ℝ ∞ f (tx 0 x)) {A} {l : Filter A} {C : A → V 4}
    (ct : Tendsto C l (𝓝 (tx 0 x))) (ne : ∀ᶠ p in l, C p 0 ≠ 0)
    (hz : ∀ᶠ y in 𝓝 x, f (tx 0 y) = 0) :
    ∃ v, Tendsto (fun p => (C p 0)⁻¹ • f (C p)) l (𝓝 v) := by
  have spc : Tendsto (fun p => sp (C p)) l (𝓝 x) :=
    sp_tx (0 : ℝ) x ▸ continuous_sp.continuousAt.tendsto.comp ct
  have d : Tendsto (fun p => tx 0 (sp (C p))) l (𝓝 (tx 0 x)) :=
    (continuous_const.tx continuous_id).continuousAt.tendsto.comp spc
  have one : (fun p => (C p 0)⁻¹ • (C p - tx 0 (sp (C p)))) =ᶠ[l] fun _ => tx 1 0 := by
    filter_upwards [ne] with p hp
    have e : C p - tx 0 (sp (C p)) = tx (C p 0) 0 := by
      nth_rw 1 [← tx_sp (C p)]
      rw [← tx_sub, sub_self, sub_zero]
    rw [e, ← tx_smul, inv_mul_cancel₀ hp, smul_zero]
  have o := (hf.hasStrictFDerivAt (by decide)).isLittleO.comp_tendsto (ct.prodMk_nhds d)
  have e := (isBigO_refl (fun p => (C p 0)⁻¹) l).smul_isLittleO o
  have t := e.norm_right.tendsto_zero_of_tendsto (tendsto_const_nhds.congr' one.symm).norm
  refine ⟨fderiv ℝ f (tx 0 x) (tx 1 0), tendsto_sub_nhds_zero_iff.mp (t.congr' ?_)⟩
  filter_upwards [one, spc.eventually hz] with p e z
  dsimp only [Function.comp_apply]
  rw [z, sub_zero, smul_sub, ← map_smul, e]

-- We apply this reasoning both to the air expression (see v_limit)
-- and to the shear itself (see sigma).

structure QuietTip (m : Model) : Prop where
  coast : m.Coast ∞
  quiet : m.quiet = true
  zero_P : ∀ x, x ≠ 0 → m.line.P m.f (tx 0 x) = 0

namespace QuietTip
variable (h : QuietTip m) (hx : x ≠ 0)
include h hx

lemma face : tx 0 x ∈ m.Face :=
  Model.face_tx.mpr ⟨hx, ((h.coast.edge_zero hx).mpr h.quiet).le, zero_le_one⟩

lemma margin : m.Margin ∞ (tx 0 x) :=
  (h.coast.margin (h.face hx)).self_of_nhds

lemma reg : m.line.Regular m.f ∞ (tx 0 x) :=
  (h.margin hx).regular (by rwa [sp_tx]) (by decide)

lemma pd_pos (i : Fin 3) : pd i.succ m.line.pos (tx 0 x) = 0 := by
  rw [← pd_tx_right ((h.margin hx).cd_pos.differentiableAt (by decide))]
  have e : (fun y => m.line.pos (tx 0 y)) =ᶠ[𝓝 x] fun _ => m.v :=
    (eventually_ne_nhds hx).mono fun _ hy => ((h.coast.tip (h.face hy)).mpr rfl).2
  rw [e.pd_eq, pd_const]

variable {A} {l : Filter A} {C : A → V 4} (ct : Tendsto C l (𝓝 (tx 0 x)))
  (ne : ∀ᶠ p in l, C p 0 ≠ 0)
include ct

lemma zero_rise_inv : Tendsto (fun p => (rise m (C p))⁻¹) l (𝓝 0) := by
  simp only [rise, inv_div]
  have t := ((continuous_apply 0).continuousAt.tendsto.comp ct).div
    ((h.margin hx).cd_lam.continuousAt.tendsto.comp ct) (h.margin hx).lam.ne'
  rwa [tx_zero, zero_div] at t

lemma tends_P : Tendsto (m.line.P m.f ∘ C) l (𝓝 0) :=
  h.zero_P x hx ▸ ((h.reg hx).cd_P (j := ∞) (by decide)).continuousAt.tendsto.comp ct

include ne

lemma sigma : ∃ a, Tendsto (m.line.sigma m.f ∘ C) l (𝓝 a) := by
  obtain ⟨_, t⟩ := quotient ((h.reg hx).cd_P (by decide)) ct ne
    ((eventually_ne_nhds hx).mono h.zero_P)
  exact ⟨_, t.sub (((h.reg hx).cd_Q (j := ∞) (by decide)).continuousAt.tendsto.comp ct)⟩

lemma v_limit : ∃ a, Tendsto (slotV m ∘ C) l (𝓝 a) := by
  have r := h.margin hx
  have e (i : Fin 3) : ∃ a, Tendsto (fun p => air m (C p) i) l (𝓝 a) := by
    obtain ⟨_, t⟩ := quotient (r.cd_pos.pd i.succ (by decide)) ct ne
      ((eventually_ne_nhds hx).mono fun _ ny => h.pd_pos ny i)
    refine ⟨_, ((r.cd_lam.continuousAt.tendsto.comp ct).smul t).congr (fun p => ?_)⟩
    rw [smul_smul, air, rise, div_eq_mul_inv]
    rfl
  choose a t using e
  have ta : Tendsto (air m ∘ C) l (𝓝 a) := tendsto_pi_nhds.mpr t
  exact ⟨_, (cd_assemble r.field.sliced (path_ne r) a).continuousAt.tendsto.comp
    (((cd_chart r).continuousAt.tendsto.comp ct).prodMk_nhds
      (((cd_path r).continuousAt.tendsto.comp ct).prodMk_nhds ta))⟩

end QuietTip

def sheet (a : Cap) (m : Model) : G.Flux.Field :=
  ⟨a, m.track, w m, v m, half m⟩

def compactMass (i : ℝ) (D : T4 4) (p r : V 4) (s t : Mat 3 3) : ℝ :=
  (-(i ^ 3 * eval4 D p r p r) - ∑ i, ∑ j, s i j * t i j) / 2

/-- Ready to take the limit of the aspect (i=1/w tends to zero). -/
lemma compact_formula (a : Cap) (h : Step m ∞ u x) :
    (sheet a m).mass (tx u x) =
      let c := slot m u x
      compactMass ((rise m c)⁻¹) (a.d (m.line.pos c)) (path m c) (slotV m c)
        (m.line.sigma m.f c) (m.line.P m.f c) := by
  have alg (D : T4 4) (p r : V 4) (z : ℝ) (hz : z ≠ 0) :
      z * eval4 D p r p r = z⁻¹ ^ 3 * eval4 D (z ^ 2 • p) r (z ^ 2 • p) r := by
    rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ hz)]
    tensor_linear unfolding [eval4]
  simp only [G.Flux.Field.mass, G.Flux.Field.charge, G.Flux.Field.l, sheet]
  rw [compactMass, h.pd_half, v_tx, w_tx, track_tx, signal, half, dial_tx, path_slot h,
    normal_track h, alg _ _ _ _ h.buoy_pos.ne']
  rfl

lemma compact_zero {A} {l : Filter A} {i : A → ℝ} {d : A → T4 4} {p r : A → V 4}
    {s t : A → Mat 3 3} {D P R S}
    (hi : Tendsto i l (𝓝 0)) (hd : Tendsto d l (𝓝 D))
    (hp : Tendsto p l (𝓝 P)) (hr : Tendsto r l (𝓝 R))
    (hs : Tendsto s l (𝓝 S)) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun x => compactMass (i x) (d x) (p x) (r x) (s x) (t x)) l (𝓝 0) := by
  have e : compactMass 0 D P R S 0 = 0 := by simp [compactMass]
  rw [← e]
  simp only [tendsto_pi_nhds] at hd hp hr
  refine Tendsto.div_const (Tendsto.sub (((hi.pow 3).mul ?_).neg) ?_) _
  · exact tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ =>
      tendsto_finsetSum _ (fun c _ => tendsto_finsetSum _ (fun j _ =>
        ((((hd a b c j).mul (hp a)).mul (hr b)).mul (hp c)).mul (hr j)))))
  · exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (hs.matrix_elem a b).mul (ht.matrix_elem a b)

lemma late (h : QuietTip m) (a : Cap) (dc : ∀ z ∈ m.K, ContinuousAt a.d z)
    (hs : ∀ x, x ≠ 0 → ∀ u, m.sl.early ≤ u → Step m ∞ u x)
    (x : sph 2) :
    Tendsto (fun p : ℝ × sph 2 => (sheet a m).mass (tx p.1 p.2.1)) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  have nz (x : sph 2) := ne_of_unit (sph.rad_incl x)
  let C (p : ℝ × sph 2) := slot m p.1 p.2.1
  have ct : Tendsto C (atTop ×ˢ 𝓝 x) (𝓝 (tx 0 x.1)) := by
    have t : Tendsto m.sl.tick atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_id))
    exact (continuous_fst.tx continuous_snd).continuousAt.tendsto.comp
      ((t.comp tendsto_fst).prodMk_nhds
        (continuous_subtype_val.continuousAt.tendsto.comp tendsto_snd))
  have step : ∀ᶠ p in atTop ×ˢ 𝓝 x, Step m ∞ p.1 p.2.1 :=
    (tendsto_fst.eventually (eventually_ge_atTop m.sl.early)).mono fun p => hs _ (nz p.2) _
  have ne : ∀ᶠ p in atTop ×ˢ 𝓝 x, C p 0 ≠ 0 := step.mono fun _ s => s.pos.ne'
  obtain ⟨_, v₁⟩ := h.v_limit (nz x) ct ne
  obtain ⟨_, s₁⟩ := h.sigma (nz x) ct ne
  have g := h.margin (nz x)
  have d₁ := (dc _ (h.coast.mem (h.face (nz x)))).tendsto.comp
    (g.cd_pos.continuousAt.tendsto.comp ct)
  exact (compact_zero (h.zero_rise_inv (nz x) ct) d₁
    ((cd_path g).continuousAt.tendsto.comp ct) v₁ s₁
    (h.tends_P (nz x) ct)).congr' (step.mono fun _ s => (compact_formula a s).symm)

/-! ## The static rim -/

/-- Static value c=2 from just the scale ratio and transverse normalization.
No need to match our transverse vector to a static one. -/
lemma charged [Static.AspectTheory] {f : G.Flux.Field} {p : V 4}
    (h : f.Ink p) {j q} (e : Static.EndAt 1 j q f.a.g f.a.Ω f.a.d (f.z p))
    (r : f.w p = (q (f.z p))⁻¹) : f.charge p = 2 := by
  have s := h.vacuum.self_of_nhds.sliced.self_of_nhds
  have t : fderiv ℝ f.a.Ω (f.z p) (f.v p) = q (f.z p) := by
    apply mul_left_cancel₀ h.round.positive.ne'
    rw [h.round.gradient, bil_comm s.isSymm, ← mul_assoc, ← sq, h.round.transverse,
      r, inv_mul_cancel₀ e.pos.ne']
  have el := e.electric (f.v p)
  rw [h.grad, t, show -2 * 1 / (q (f.z p)) ^ 3 * (q (f.z p)) ^ 2 = f.w p * (-2) by
    rw [r]; field_simp [e.pos.ne']] at el
  apply mul_left_cancel₀ h.round.positive.ne'
  tensor_linear unfolding [G.Flux.Field.charge, eval4] [el]

def tint (b : Box) := Quiet.edgeWeight b.R ∘ Far.y ∘ Static.bend 1 b.R

lemma rim_charge [Static.AspectTheory] [Static.API] [Quiet.EdgeAPI] [Quiet.WeylAPI]
    (h : Portrait b true ∞) (hx : x ≠ 0) :
    let f := sheet b.c (full b true); let p := tx b.early x
    f.Ink p → f.charge p = 2 := by
  intro f p i
  have init := h.init hx
  have j : f.z p = tx 0 (edge b x) := (track_tx ..).trans (congrArg Prod.fst init)
  have r : tint b (f.z p) = b.R := by
    simp only [j, tint, Function.comp_apply, h.large.rim_y hx, Quiet.edgeWeight, mul_zero, zero_sub,
      Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr zero_le_one), zero_mul, add_zero, div_one]
  have z : WarpZone b (f.z p) := j.symm ▸ h.large.rim_zone hx
  have cd : ContDiffAt ℝ ∞ (tint b) (f.z p) :=
    (Quiet.EdgeAPI.contDiff_edgeWeight _).contDiffAt.comp _
      ((Far.contDiffAt_y (Static.Zone.sp_ne z)).comp _ z.bg)
  have v := i.vacuum.self_of_nhds
  have mt : Coord.IsMetricAt 2 f.a.g (f.z p) :=
    ⟨v.cd_g.of_le (by decide), v.sliced.mono (fun _ s => s.isSymm),
      v.sliced.self_of_nhds.det_ne⟩
  refine charged i ⟨z.bg.of_le (by decide), cd.of_le (by decide), mt,
    v.cd_Ω.of_le (by decide), v.cd_d.continuousAt, i.zero, ?_, z, h.large.pos.trans_le r.ge,
    ?_⟩ ?_
  · intro e
    have a := i.round.gradient (f.v p)
    apply zero_ne_one (α := ℝ)
    rw [← i.round.transverse, bil_comm v.sliced.self_of_nhds.isSymm, sq, mul_assoc, ← a, e]
    simp
  · have al := h.aligned (h.large.outer_edge hx) (h.large.rad_edge hx).le
    rw [← j] at al
    filter_upwards [al, i.vacuum] with y a u
    exact fun _ => ⟨a.2, a.1, Quiet.WeylAPI.divided u (by decide)⟩
  · rw [r]
    exact w_tx.trans (congrArg Prod.snd init)

/-! ## The full portrait -/

structure Reference (b : Box) : Prop extends Portrait b true ∞ where
  vacuum : ∀ z ∈ b.K, ∀ᶠ y in 𝓝 z, b.c.Vacuum ∞ y

lemma reference [CEFE.BridgeAPI] [Quiet.EdgeAPI] [Static.API] [Align.WarpAPI] [Align.EndAPI]
    {d} (hb : b.Past d) : Reference b :=
  ⟨(startPast hb).portrait, fun _ hz => hb.1.vacuum hz⟩

def ref (b : Box) := sheet b.c (full b true)

lemma nz (x : sph 2) : x.1 ≠ 0 := ne_of_unit (sph.rad_incl x)

lemma day (hx : x ≠ 0) (hu : b.early ≤ u) : Day (full b true) u x :=
  ⟨hx, hu, fun h => nomatch (show true = false from h)⟩

namespace Reference

variable [CoastAPI] [FrameAPI] (h : Reference b)
include h

lemma quietTip : QuietTip (full b true) :=
  ⟨h.coast, rfl, fun x hx =>
    (match_zero ..).mp (FrameAPI.tip h.model h.floor rfl x hx).P⟩

variable [GeometryAPI] [CEFE.BridgeAPI]

lemma ink [GAPI] (hx : rad x = 1) (hu : b.early ≤ u) : (ref b).Ink (tx u x) := by
  have d := day (ne_of_unit hx) hu
  have a := h.patch d
  refine ⟨?_, ?_, a.track_cd, grad a, round a hx, Incoming.shear a hx⟩
  · apply h.vacuum
    change (full b true).track _ ∈ _
    rw [track_tx]
    exact d.mem h.coast
  · change b.c.Ω ((full b true).track (tx u x)) = 0
    rw [track_tx, ← a.Ω]
    exact a.margin.scri

lemma signal (hx : x ≠ 0) (hu : b.early ≤ u) :
    b.news (tx u x) = (2 : ℝ) • pd 0 (ref b).σ (tx u x) := by
  rw [Box.news, (h.shear (day hx hu)).pd_eq, pd_const_smul]
  rfl

lemma early (hx : x ≠ 0) (hu : u ≤ b.early) : b.news (tx u x) = 0 :=
  (h.news_zero hx hu).eq_of_nhds

lemma angular : Angular b.news := by
  intro p hp
  have ne := ne_of_unit (show rad (sp p) = 1 from hp)
  have a : p 0 < b.early ∨ b.Runs (p 0) (sp p) :=
    (lt_or_ge ..).imp_right fun hu => h.runs (day ne hu)
  obtain ⟨s,t,e⟩ := h.stf ne a
  have cd := (h.regularity (j := ∞) (by decide) ne a).2
  rw [tx_sp] at cd s e t
  exact ⟨cd,s,e,t⟩

lemma continuous : Continuous (incomingDensity b) := by
  have c : Continuous (fun p : ℝ × sph 2 => b.news (tx p.1 p.2.1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (h.angular _ (tx_mem_cyl.mpr (sph.rad_incl p.2))).cd.continuousAt.comp_of_eq
        (continuous_fst.tx (continuous_subtype_val.comp continuous_snd)).continuousAt rfl
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (c.matrix_elem i j).pow 2).div_const _

lemma story [GAPI] [Static.AspectTheory] [Static.API] [Quiet.EdgeAPI] [Quiet.WeylAPI] :
    (ref b).Story (incomingDensity b) b.early where
  ink p hp hu := by
    rw [← tx_sp p]
    exact h.ink hp hu
  rim x := by
    have hx := sph.rad_incl x
    have ch : (ref b).charge (tx b.early x.1) = 2 :=
      rim_charge h.toPortrait (ne_of_unit hx) (h.ink hx le_rfl)
    have z : (ref b).σ (tx b.early x.1) = 0 := (h.initial (ne_of_unit hx)).eq_of_nhds
    simp [G.Flux.Field.mass, ch, z]
  late := late h.quietTip b.c (fun z hz => (h.vacuum z hz).self_of_nhds.cd_d.continuousAt)
    (fun _ hx _ hu => (h.one (day hx hu)).toStep)
  cont := h.continuous
  early p hp := by simp [incomingDensity, h.early (nz p.2) hp]
  inside p hp := by
    rw [G.Flux.Field.density, incomingDensity, h.signal (nz p.2) hp.le]
    tensor_linear

end Reference

/-! ## Radiation is nonzero -/

open ADS.Tangent

/-- The radiation slots detect any angular tensor: factor the radial
projection through the cylinder's forgetful map. -/
lemma angular_zero {t : ℝ} (x : sph 2) {M : Mat 3 3} (s : M.IsSymm) (h : M *ᵥ x.1 = 0)
    (z : pull M (jac cyl (flat 3) (fun q => q.2.1) (t,x)) = 0) : M = 0 := by
  let A (y : V 3) : cyl := (t, sph.toSph y)
  let B (q : cyl) := q.2.1
  have a : CdAt (flat 3) cyl 1 A x.1 := cdAt_const.prodMk (sph.cdAt_toSph (nz x))
  have b : Cd cyl (flat 3) 1 B := (sph.cd_incl 1).comp (cd_snd (sph.reg _ _))
  have eq : A x.1 = (t,x) := Prod.ext rfl (sph.toSph_incl x)
  have ne : B ∘ A =ᶠ[𝓝 x.1] dir := sph.eventually_incl_toSph (nz x)
  have proj : jacmat dir x.1 = 1 - Matrix.vecMulVec x.1 x.1 := by
    have r : rad x.1 = 1 := sph.rad_incl x
    ext i j
    rw [jacmat_apply, pd, fderiv_dir (nz x), dir, r, inv_one, one_smul, one_smul]
    simp [Pi.single_apply, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm]
  calc
    M = pull M (jacmat dir x.1) := by rw [proj]; tensor_linear unfolding [pull] [s, h]
    _ = pull (pull M (jac cyl (flat 3) B (t,x))) (jac (flat 3) cyl A x.1) := by
      rw [jacmat_eq_jac, ← jac_congr ne, jac_comp _ (b _) a, eq, pull_mul]
    _ = 0 := (congrArg (fun P => pull P _) z).trans (zero_pull _)

lemma radiates [GAPI] (ang : Angular b.news)
    (early : ∀ x : sph 2, b.news (tx b.early x.1) = 0)
    (fl : ∫ q, incomingDensity b q ∂(volume.prod (sph.prob 2)) = 1) :
    ∃ q, radiation b.news q ≠ 0 := by
  by_contra! hn
  have z (x : sph 2) (u : ℝ) : b.news (tx u x.1) = 0 := by
    have d (u) : HasDerivAt (fun u => b.news (tx u x.1)) 0 u := by
      have a : tx u x.1 ∈ NP.cyl := tx_mem_cyl.mpr (sph.rad_incl x)
      have g := GAPI.angular_pd0 a (eventually_mem_nhdsWithin.mono ang)
      have t := g.tangent
      rw [sp_tx] at t
      have e := angular_zero (t := u) x g.symm t
        ((smul_eq_zero.mp (hn (u,x))).resolve_left (by norm_num))
      rw [← e]
      exact hasDerivAt_tx_left ((ang _ a).cd.differentiableAt (by decide))
    exact (is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) u b.early).trans (early x)
  simp [incomingDensity, z] at fl

/-! ## At the sampled wall stamp -/

/-- Lower bound by half the limiting norm; clocks put the stamp before T. -/
lemma stressed {s : AFSeed} (hb : s.Quiet b)
    (q : cyl) (hq : radiation b.news q ≠ 0)
    (R : ℕ → Scale) (k : ℕ → ℕ) (O : ℕ → Offset)
    (X : ℕ → Universe) (o : ℕ → Offset)
    (hk : Tendsto k atTop atTop)
    (hg : ∀ᶠ n in atTop, (R n).Good (k n))
    (h : s.experiment.Occurs R O X o) :
    ∀ᶠ n in atTop,
      let y := stamp (R n).m .past (o n .past) q
      y ∈ (X n).dom ∧ y.1 ∈ Ioo 0 (R n).T ∧
        ‖radiation b.news q‖ / 2 / (R n).m ≤ ‖(X n).stress y‖ := by
  let y (n) := stamp (R n).m .past (o n .past) q
  have w : b.wave .past ∈ s.experiment.waves := .inl ⟨_, hb, rfl⟩
  have d : q ∈ (b.wave .past).dom := mem_univ _
  let a : s.experiment.Test :=
    ⟨_, w, {q}, isCompact_singleton, singleton_subset_iff.mpr d⟩
  have f : Tendsto (fun n => ‖(R n).m • (X n).stress (y n)‖) atTop
      (𝓝 ‖radiation b.news q‖) := (h.pointwise w d).norm
  have m : Tendsto (fun n => (R n).m) atTop (𝓝 0) := by
    have u := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1000 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).comp hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (hg.mono fun _ g => g.m_pos.le) ?_
    filter_upwards [hg] with n g
    exact g.tiny.trans (pow_le_pow_left₀ g.positive.le
      (g.smallEnergy.trans (inv_anti₀ (show (0 : ℝ) < 1000 by norm_num)
        (le_add_of_nonneg_left (Nat.cast_nonneg (k n))))) _)
  obtain ⟨j, hj⟩ := exists_tol_lt (show 0 < Real.pi / 4 by positivity)
  have sh := (m.neg.mul_const q.1).eventually (gt_mem_nhds
    (show - (0 : ℝ) * q.1 < Real.pi / 4 by simpa using Real.pi_pos))
  filter_upwards [hg, h.radiation a 0, h.sync j, sh,
    f.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hq)))]
    with n g test sync sm bd
  have ok := (test q rfl).1
  refine ⟨ok.1, ⟨ok.2, ?_⟩, ?_⟩
  · have t := (sync.timing .past).dist_lt q.2
    rw [Real.dist_eq] at t
    change |o n .past q.2 - ((R n).T + -1 * (Real.pi / 2))| < _ at t
    change o n .past q.2 + -1 * (R n).m * q.1 < (R n).T
    linarith only [sm, (abs_lt.mp t).2.trans hj]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos g.m_pos] at bd
    exact (div_le_iff₀' g.m_pos).mpr bd

end Incoming

public theorem makeIncomingTheory
    [CEFE.BridgeAPI] [Cartan.GeometryAPI] [Cartan.YMAPI] [NP.G.GAPI]
    [Quiet.EdgeAPI] [Quiet.WeylAPI] [Static.API] [Static.AspectTheory]
    [Exit.CoastAPI] [Exit.FrameAPI] [Align.WarpAPI] [Align.EndAPI] :
    IncomingTheory where
  flux hb := (Incoming.reference hb).story.flux
  radiates hb :=
    have h := Incoming.reference hb
    Incoming.radiates h.angular (fun x => h.early (Incoming.nz x) le_rfl) h.story.flux.2
  stress hb q hq := ⟨_, half_pos (norm_pos_iff.mpr hq), Incoming.stressed hb q hq⟩

end ADS
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.makeIncomingTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

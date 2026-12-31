module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Local.Shoot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.Ops
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Ray density

Flux conservation and normalization at the face. We use only the ray package
and the core hypotheses, not the particular construction. As in the
microlocal emission rule, the lane density is obtained by following the
ray with a constant weight per label; the Jacobian converts to the spacetime
density. Here we regularize its axis singularity in signed polar coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Local

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set Fleet
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {n : ℕ} {f : Fleet n} {D : Set (V 4)}
  {i : Fin n} {l : Label} {σ : Half} {x : V 4}

/-! ## Current conservation -/

section

variable (G : f.BaseCore D)

lemma pd_jac {F : V 4 → V 4} {z : V 4} (hc : ContDiffAt ℝ ∞ F z) :
    pd 0 (jacmat F) z = jacmat (pd 0 F) z := by
  ext i j
  have hj := (hc.jacmat (r := 1) (by decide)).differentiableAt (by decide)
  have hp := (hc.pd j (by decide : (1 : ℕ∞ω) + 1 ≤ _)).differentiableAt (by decide)
  rw [← pd_matrix_elem hj]
  simp only [jacmat_apply]
  rw [pd_apply hp, pd_comm (hc.of_le (by decide))]

lemma abs_deriv {a : ℝ → ℝ} {u b : ℝ} (ha : a u ≠ 0)
    (hd : HasDerivAt a (a u * b) u) :
    HasDerivAt (fun t => |a t|) (|a u| * b) u := by
  rcases ha.lt_or_gt with hn | hp
  · simpa only [abs_of_neg hn, neg_mul, one_mul] using! ((hasDerivAt_abs_neg hn).comp u hd)
  · simpa only [abs_of_pos hp, one_mul] using! ((hasDerivAt_abs_pos hp).comp u hd)

lemma div_smul {w : V 4 → ℝ} {v : V 4 → V 4}
    (hw : DifferentiableAt ℝ w x) (hv : DifferentiableAt ℝ v x) :
    ∑ i, pd i (fun x => w x • v x) x i =
      fderiv ℝ w x (v x) + w x * (jacmat v x).trace := by
  rw [fderiv_apply_eq_sum_pd, Matrix.trace, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_fun_smul hw hv, smul_eq_mul, mul_comm (v x i)]
  rfl

def jac (f : Fleet n) (i : Fin n) (l : Label) (τ : ℝ) :=
  |(jacmat (f.map i) (l.pack τ)).det|

def wt (f : Fleet n) (i : Fin n) (x : V 4) := f.current i x 0

include G

lemma d_velocity (h : x ∈ f.lanes) (hx : x ∈ D) : DifferentiableAt ℝ f.velocity x :=
  (G.cd_velocity G.smoothD (r := 1) (by decide) h hx).differentiableAt (by decide)

lemma d_wt (h : f.On i σ l x) (hx : x ∈ D) : DifferentiableAt ℝ (wt f i) x :=
  (contDiffAt_pi.mp (G.cd_current G.smoothD (r := 1) (by decide) h hx) 0).differentiableAt (by decide)

lemma pd_velocity (h : f.On i σ l x) (hx : x ∈ D) :
    pd 0 (f.map i) =ᶠ[𝓝 (f.inv x)] f.velocity ∘ (f.map i) := by
  have ht := (G.map_cd G.smoothD h hx).continuousAt.tendsto
  rw [G.map_inv h] at ht
  filter_upwards [ht.eventually (G.near_on h), ht.eventually (G.openD.mem_nhds hx),
    G.germ_inv_map h] with z hz hd he
  exact (congrArg _ he).symm.trans (G.pd_map G.smoothD hz hd)

lemma det_pd (h : f.On i σ l x) (hx : x ∈ D) :
    pd 0 (fun z => (jacmat (f.map i) z).det) (f.inv x) =
      (jacmat (f.map i) (f.inv x)).det * (jacmat f.velocity x).trace := by
  have hc := G.map_cd G.smoothD h hx
  have hn := G.jac_det_ne G.smoothD h hx
  rw [pd_det ((hc.jacmat (r := 1) (by decide)).differentiableAt (by decide)) hn,
    pd_jac hc, (pd_velocity G h hx).jacmat_eq,
    jacmat_comp _ (hc.differentiableAt (by decide)), G.map_inv h, ← mul_assoc _ _ (jacmat _ _),
    Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hn.isUnit, one_mul]
  rw [G.map_inv h]
  exact d_velocity G h.lanes hx

lemma jac_deriv (h : f.On i σ l x) (hx : x ∈ D) :
    HasDerivAt (jac f i l) (jac f i l (x 0) * (jacmat f.velocity x).trace) (x 0) := by
  have hp : HasDerivAt l.pack (Pi.single 0 1) (x 0) := by
    rw [← tx_single_zero]
    exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  have hc := (((G.map_cd G.smoothD h hx).jacmat (r := 1) (by decide)).matrix_det.differentiableAt
    (by decide)).hasFDerivAt
  have hn := G.jac_det_ne G.smoothD h hx
  have he := det_pd G h hx
  rw [G.inv_eq h] at hc hn he
  apply abs_deriv (a := fun τ => (jacmat (f.map i) (l.pack τ)).det) hn
  rw [← he]
  exact hc.comp_hasDerivAt _ hp

lemma wt_vel (hl : x ∈ f.lanes) : f.current i x = wt f i x • f.velocity x := by
  rw [wt, current, velocity, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_assoc _ (f.nullVec x 0), mul_inv_cancel₀ (G.nullVec_pos hl).ne', mul_one]

lemma weight (h : f.On i σ l x) (hx : x ∈ D) :
    wt f i x * jac f i l (x 0) = Real.exp (-2 * f.clock i l.1) := by
  have he : -2 * f.clock i l.1 = -2 * x 0 + 2 * (x 0 - f.clock i (f.phase x)) := by
    rw [phase, G.on_label h]
    ring
  rw [wt, jac, ← G.inv_eq h, current, Pi.smul_apply, smul_eq_mul, he, Real.exp_add, flux]
  conv_rhs =>
    rw [← div_mul_cancel₀ (Real.exp (2 * _)) (G.denom_pos G.smoothD h hx).ne']
  ring

lemma current_div (h : f.On i σ l x) (hx : x ∈ D) : ∑ a, pd a (f.current i) x a = 0 := by
  have hd := G.place_deriv h.toPass
  rw [h.eq] at hd
  have ht := hd.continuousAt.tendsto
  rw [h.eq] at ht
  have he : (fun _ => Real.exp (-2 * f.clock i l.1)) =ᶠ[𝓝 (x 0)]
      fun t => wt f i (f.place i l t) * jac f i l t := by
    have hp : ∀ᶠ t in 𝓝 (x 0), f.Pass i σ l t :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        ((G.pass_open i σ).mem_nhds (show (l, x 0) ∈ _ from h.toPass))
    filter_upwards [hp, ht.eventually (G.openD.mem_nhds hx)] with t hp ht
    exact (weight G hp.on ht).symm
  have hw := d_wt G h hx
  have hw' := hw.hasFDerivAt
  rw [← h.eq] at hw'
  have ht' := (hw'.comp_hasDerivAt (x 0) hd).mul (jac_deriv G h hx)
  have hz := (ht'.congr_of_eventuallyEq he).unique (hasDerivAt_const ..)
  simp only [Function.comp_apply, h.eq] at hz
  have hv : f.current i =ᶠ[𝓝 x] fun x => wt f i x • f.velocity x :=
    (G.near_on h).mono fun _ h => wt_vel G h.lanes
  have hn : jac f i l (x 0) ≠ 0 := by
    rw [jac, ← G.inv_eq h]
    exact abs_ne_zero.mpr (G.jac_det_ne G.smoothD h hx)
  rw [mul_comm (jac f _ _ _), ← mul_assoc, ← add_mul] at hz
  simp_rw [hv.pd_eq]
  rw [div_smul hw (d_velocity G h.lanes hx)]
  exact (mul_eq_zero.mp hz).resolve_right hn

end

/-! ## Flux normalization

Use variables `z = (r,s,a₀,a₁)`. Follow the ray (`pt`, `event`).
This map factors two ways:

* Eulerian `event` = local polar path in Cartesian coordinates (`localPt`)
  followed by the chart.
* Eulerian `event` = `shift` (replace r by Eulerian time) followed by `map`.

Take Jacobian determinants. The local polar path has spatial part
`r × direction`; its Jacobian matrix factors as two final columns
scaled by radius, times smooth matrix. We exhibit this explicitly.
-/

namespace Path

abbrev lab := Label.unpack

def start (z : V 4) := (lab z).pnt (z 0)

variable (f i)

def pt (z : V 4) := (f.cone i).route (start z)
def localPt (z : V 4) := (pt f i z).point
def event (z : V 4) := f.image i (pt f i z)
def time (z : V 4) := event f i z 0
def shift (z : V 4) := (lab z).pack (time f i z)

def factor (z : V 4) := (f.cone i).factor (pt f i z)

/-- Displacement in local coordinates per unit radius. -/
def rayVec (z : V 4) :=
  tx (1 - z 0 * (f.cone i).phaseRem (pt f i z)) (pt f i z).u

def e0 : V 4 := tx 1 0

structure Here (D : Set (V 4)) (z : V 4) : Prop where
  core : f.BaseCore D
  label : lab z ∈ f.labels
  src : start z ∈ f.spokes
  dst : pt f i z ∈ polar f.maxT

variable {f i} {z : V 4}

-- Work under the core hypotheses from now on.

namespace Here

variable (h : Here f i D z)
include h

lemma fan : f.FanOK i := h.core.star i

lemma narrow : rad (lab z).2 < 1 := (h.core.narrow h.label).trans (by norm_num)
lemma unit : rad (start z).u = 1 := rad_skyDir h.narrow.le

lemma cd_start : ContDiffAt ℝ ∞ start z :=
  (Label.cd_pnt (z := (lab z, z 0)) h.narrow).comp
    (f := fun z => (lab z, z 0)) z
    (Label.cd_unpack.contDiffAt.prodMk (contDiffAt_apply ..))

lemma cd_pt : ContDiffAt ℝ ∞ (pt f i) z :=
  (h.fan.route_cd h.src).comp z h.cd_start
lemma cd_local : ContDiffAt ℝ ∞ (localPt f i) z :=
  (Pnt.cd_point h.dst.2).comp z h.cd_pt
lemma cd_event : ContDiffAt ℝ ∞ (event f i) z :=
  (h.core.cd_image i h.dst).comp z h.cd_pt
lemma cd_time : ContDiffAt ℝ ∞ (time f i) z :=
  (contDiffAt_apply ..).comp z h.cd_event
lemma cd_rayVec : ContDiffAt ℝ ∞ (rayVec f i) z :=
  (contDiffAt_const.sub ((contDiffAt_apply ..).mul
    ((h.fan.phaseRem_cd h.dst).comp z h.cd_pt))).tx h.cd_pt.snd.snd

lemma near : ∀ᶠ w in 𝓝 z, Here f i D w := by
  filter_upwards [
    (Label.cd_unpack (m := ∞)).continuous.continuousAt.eventually (f.labels_open.mem_nhds h.label),
    h.cd_start.continuousAt.eventually (f.spokes_open.mem_nhds h.src),
    h.cd_pt.continuousAt.eventually ((polar_open _).mem_nhds h.dst)]
    with w a b c using ⟨h.core, a, b, c⟩

lemma normal : (start z).normal = start z := by rw [Pnt.normal, dir_eq h.unit]
lemma launch : (f.cone i).launch (pt f i z) = start z :=
  (h.fan.launch_route h.src h.dst).trans h.normal
lemma radius : (pt f i z).r = z 0 := h.fan.route_r h.src

lemma local_eq :
    localPt f i z = z 1 • e0 + z 0 • rayVec f i z := by
  have ht := h.fan.phase_expansion h.dst
  rw [h.launch, h.radius, show (start z).t = z 1 from rfl] at ht
  have hu : rad (pt f i z).u = 1 := h.fan.route_u h.src
  rw [localPt, Pnt.point, dir_eq hu, h.radius, e0, rayVec, ← tx_smul, ← tx_smul, ← tx_add,
    mul_one, smul_zero, zero_add, ht]
  congr 1
  ring

lemma dia : localPt f i z ∈ Ray.dia f.maxT := Pnt.point_dia h.dst
lemma diamond : event f i z ∈ f.diamond i f.maxT := f.image_mem i h.dst
lemma field : event f i z ∈ f.field := h.core.diamond_subset i h.diamond
lemma mem : event f i z ∈ D := h.core.diamond i h.diamond

lemma on (hr : z 0 ≠ 0) : ∃ σ, f.On i σ (lab z) (event f i z) := by
  obtain ⟨σ, hs⟩ := exists_half (h.radius.trans_ne hr)
  refine ⟨σ, (h.fan.on_iff h.dst hs h.label).mpr ?_⟩
  rw [h.launch, h.radius]
  rfl

lemma vertex (hr : z 0 = 0) : pt f i z = start z :=
  (h.fan.route_face h.src hr).trans h.normal

omit h in
lemma time_eq : time f i z = f.clock i (pt f i z).t := f.chart_time i (localPt f i z)

lemma shooting :
    f.place i (lab z) (time f i z) = event f i z ∧
    (f.fly i (lab z) (time f i z)).cov f.g = (f.cone i).k (pt f i z) := by
  have he : f.sky i (lab z) = f.aim i ((f.cone i).launch (pt f i z)) := by
    rw [h.launch, aim, dir_eq h.unit]
    rfl
  rw [time_eq, place, fly, he]
  exact (h.fan.shooting h.dst).2

lemma nullVec (hr : z 0 ≠ 0) : f.ℓ i (pt f i z) = f.nullVec (event f i z) := by
  obtain ⟨σ, hx⟩ := h.on hr
  have hk : f.k (event f i z) = (f.cone i).k (pt f i z) := (h.core.k_fly hx).trans h.shooting.2
  rw [Fleet.nullVec, hk]
  rfl

lemma time_pd :
    pd 0 (time f i) z = factor f i z * f.ℓ i (pt f i z) 0 := by
  unfold time
  simp only [pd_apply (h.cd_event.differentiableAt (by decide))]
  have hd : HasDerivAt (lab z).pack (Pi.single 0 1) (z 0) := by
    rw [← tx_single_zero]
    exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  have he := (h.cd_event.differentiableAt (by decide)).hasFDerivAt
  have he' : HasFDerivAt (event f i) (fderiv ℝ (event f i) z) ((lab z).pack (z 0)) := by
    rw [lab, Label.pack_unpack]; exact he
  have hh := he'.comp_hasDerivAt _ hd
  -- The path is exactly the route from the fixed label.
  simp only [Function.comp_def, event, pt, start, lab, Label.unpack_pack, Label.pack_time] at hh
  have hv : pd 0 (event f i) z = factor f i z • f.ℓ i (pt f i z) :=
    hh.unique (h.fan.route_deriv (q := start z) h.src h.dst)
  rw [hv]
  rfl

lemma cd_shift : ContDiffAt ℝ ∞ (shift f i) z :=
  Label.cd_pack.contDiffAt.comp _ (Label.cd_unpack.contDiffAt.prodMk h.cd_time)

lemma det_shift :
    (jacmat (shift f i) z).det = factor f i z * f.ℓ i (pt f i z) 0 := by
  have hd := h.cd_shift.differentiableAt (by decide)
  have he (a : Fin 3) (b : Fin 4) :
      jacmat (shift f i) z a.succ b = if a.succ = b then 1 else 0 := by
    have sp_eq (w : V 4) : shift f i w a.succ = w a.succ := by
      simp [shift, lab, Label.pack, Label.unpack]
      rfl
    rw [jacmat_apply, ← pd_apply hd]
    simp only [sp_eq, pd_proj]
  have hu : (jacmat (shift f i) z).BlockTriangular id := by
    intro a b hb
    change b < a at hb
    cases a using Fin.cases with
    | zero => exact ((Fin.zero_le b).not_gt hb).elim
    | succ a => rw [he, ite_eq_right hb.ne']
  rw [Matrix.det_of_isUpperTriangular hu, Fin.prod_univ_succ]
  simp only [he, ite_true, Finset.prod_const_one, mul_one]
  rw [jacmat_apply, ← pd_apply hd]
  exact h.time_pd

lemma inv_event (hr : z 0 ≠ 0) : f.inv (event f i z) = shift f i z := by
  obtain ⟨_, hx⟩ := h.on hr
  exact h.core.inv_eq hx

lemma map_shift : f.map i (shift f i z) = event f i z := by
  rw [shift, map_pack]
  exact h.shooting.1

lemma det_event (hr : z 0 ≠ 0) :
    (jacmat (event f i) z).det =
      (jacmat (f.map i) (f.inv (event f i z))).det *
        (factor f i z * f.nullVec (event f i z) 0) := by
  obtain ⟨_, hx⟩ := h.on hr
  have he : event f i =ᶠ[𝓝 z] f.map i ∘ shift f i :=
    h.near.mono fun _ h => h.map_shift.symm
  have hc := h.core.map_cd h.core.smoothD hx h.mem
  rw [h.inv_event hr] at hc ⊢
  rw [he.jacmat_eq, jacmat_comp (hc.differentiableAt (by decide))
    (h.cd_shift.differentiableAt (by decide)), Matrix.det_mul, h.det_shift, h.nullVec hr]

end Here

/-! ### Scaled matrix -/

def col (f : Fleet n) (i : Fin n) (z : V 4) (j : Fin 4) : V 4 :=
  if j = 0 then rayVec f i z + z 0 • pd j (rayVec f i) z
  else if j = 1 then e0 + z 0 • pd j (rayVec f i) z
  else pd j (rayVec f i) z

def mat (f : Fleet n) (i : Fin n) (z : V 4) : Mat 4 4 :=
  Matrix.of fun a j => col f i z j a

def scale (z : V 4) (j : Fin 4) := if j = 0 ∨ j = 1 then (1 : ℝ) else z 0

namespace Here

variable (h : Here f i D z)
include h

lemma cd_col (j) : ContDiffAt ℝ ∞ (fun w => col f i w j) z := by
  have hp : ContDiffAt ℝ ∞ (pd j (rayVec f i)) z := h.cd_rayVec.pd j (by simp)
  have hs := (contDiffAt_apply ℝ ℝ 0 z).smul hp
  by_cases h₀ : j = 0
  · simp only [col, ite_eq_left h₀]
    exact h.cd_rayVec.add hs
  by_cases h₁ : j = 1
  · simp only [col, ite_eq_right h₀, ite_eq_left h₁]
    exact contDiffAt_const.add hs
  simp only [col, ite_eq_right h₀, ite_eq_right h₁]
  exact hp

lemma cd_mat : ContDiffAt ℝ ∞ (mat f i) z :=
  contDiffAt_matrix.mpr fun a j => contDiffAt_pi.mp (h.cd_col j) a

lemma pd_local (j) : pd j (localPt f i) z = scale z j • col f i z j := by
  have he : localPt f i =ᶠ[𝓝 z] fun w => w 1 • e0 + w 0 • rayVec f i w :=
    h.near.mono fun _ h => h.local_eq
  have d (a : Fin 4) : DifferentiableAt ℝ (fun w => w a) z := differentiableAt_apply ..
  have dv := h.cd_rayVec.differentiableAt (by decide)
  rw [he.pd_eq, pd_fun_add ((d _).fun_smul (differentiableAt_const e0)) ((d _).fun_smul dv),
      pd_smul_const (d _), pd_fun_smul (d _) dv, pd_proj, pd_proj]
  fin_cases j <;> simp [col, scale]

lemma jac_local :
    jacmat (localPt f i) z = mat f i z * Matrix.diagonal (scale z) := by
  ext a j
  rw [jacmat_apply, h.pd_local, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal, mul_comm]
  rfl

lemma det_local :
    (jacmat (event f i) z).det =
      ((jacmat (f.chart i) (localPt f i z)).det * (mat f i z).det) * z 0 ^ 2 := by
  rw [show event f i = f.chart i ∘ localPt f i from rfl,
    jacmat_comp ((h.core.chart_cd i h.dia).differentiableAt (by decide))
      (h.cd_local.differentiableAt (by decide)), h.jac_local,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← mul_assoc]
  simp [Fin.prod_univ_succ, scale, sq]

/-! ### Value at the face -/

lemma vec_vertex (hr : z 0 = 0) : rayVec f i z = tx 1 (skyDir (lab z).2) := by
  rw [rayVec, hr, zero_mul, sub_zero, h.vertex hr]
  rfl

lemma pd_vertex (hr : z 0 = 0) (a : Fin 2) :
    pd a.succ.succ (rayVec f i) z =
      tx 0 (fderiv ℝ skyDir (lab z).2 (Pi.single a 1)) := by
  let u := (lab z).2
  let k (v : V 2) := Label.pack ((lab z).1, v) (z 0)
  have ku : k u = z := Label.pack_unpack z
  have hk : HasFDerivAt k _ u :=
    (txCLE 3).hasFDerivAt.comp u ((hasFDerivAt_const ..).prodMk
      ((txCLE 2).hasFDerivAt.comp u ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))))
  have he : rayVec f i ∘ k =ᶠ[𝓝 u] fun v => tx 1 (skyDir v) := by
    have ht := hk.continuousAt.tendsto
    rw [ku] at ht
    filter_upwards [ht.eventually h.near] with v hv
    rw [Function.comp_apply, hv.vec_vertex (show k v 0 = 0 from hr)]
    simp only [lab, k, Label.unpack_pack]
  have d₁ := (h.cd_rayVec.differentiableAt (by decide)).hasFDerivAt
  rw [← ku] at d₁
  have d₂ := d₁.comp u hk
  have d₃ := (txCLE 3).hasFDerivAt.comp u ((hasFDerivAt_const (1 : ℝ) u).prodMk
    (((cd_skyDir (n := ∞) h.narrow).differentiableAt (by decide)).hasFDerivAt))
  rw [ku] at d₂
  rw [pd, ← tx_single_succ, ← tx_single_succ]
  exact congrArg (fun A : V 2 →L[ℝ] V 4 => A (Pi.single a 1))
    (d₂.unique (d₃.congr_of_eventuallyEq he))

omit h in
lemma det_cols {d : V 3} (hd : rad d = 1) (hp : 0 < d 2) (A : Mat 4 4)
    (h₀ : ∀ a, A a 0 = tx 1 d a)
    (h₁ : ∀ a, A a 1 = e0 a)
    (h₂ : ∀ a, A a 2 = tx 0 ![1, 0, -d 0 / d 2] a)
    (h₃ : ∀ a, A a 3 = tx 0 ![0, 1, -d 1 / d 2] a) :
    A.det = -(d 2)⁻¹ := by
  rw [Matrix.det_succ_column A 1]
  simp [Fin.sum_univ_succ, h₁, e0]
  have ha : A.submatrix Fin.succ (Fin.succAbove 1) =
      !![d 0, 1, 0; d 1, 0, 1; d 2, -d 0 / d 2, -d 1 / d 2] := by
    ext a j
    fin_cases j
    · exact (h₀ _).trans (by fin_cases a <;> rfl)
    · exact (h₂ _).trans (by fin_cases a <;> rfl)
    · exact (h₃ _).trans (by fin_cases a <;> rfl)
  rw [ha, Matrix.det_fin_three]
  simp
  have hs := rad_sq d
  rw [hd, dotProduct, Fin.sum_univ_three] at hs
  field_simp
  linear_combination -hs

lemma det_mat (hr : z 0 = 0) :
    (mat f i z).det = -(skyDir (lab z).2 2)⁻¹ := by
  have ha (j : Fin 2) :
      pd j.succ.succ (rayVec f i) z =
        tx 0 ![(Pi.single j 1 : V 2) 0, (Pi.single j 1 : V 2) 1, -(lab z).2 j / skyDir (lab z).2 2] := by
    rw [h.pd_vertex hr, fderiv_skyDir h.narrow, dotProduct_single, mul_one]
  apply det_cols (rad_skyDir h.narrow.le) (skyDir_pos h.narrow)
  · intro a; simp [mat, col, hr, h.vec_vertex hr]
  · intro a; simp [mat, col, hr]
  · exact congrFun (ha 0)
  · exact congrFun (ha 1)

lemma local_face (hr : z 0 = 0) : localPt f i z = tx (lab z).1 0 := by
  rw [localPt, Pnt.point, h.radius, hr, zero_smul, h.vertex hr]
  rfl

lemma vol_face (hr : z 0 = 0) :
    f.volume (event f i z) * |(jacmat (f.chart i) (localPt f i z)).det| = 1 := by
  have hu : pull (f.g (event f i z)) (jacmat (f.chart i) (localPt f i z)) = eta 4 := by
    rw [show event f i z = f.chart i (localPt f i z) from rfl, h.local_face hr, chart_center]
    exact h.core.chart_ortho i _ (h.core.label_time h.label)
  have hd : (eta 4).det = -1 := by simp [eta]
  have he := congrArg (fun g : Mat 4 4 => |g.det|) hu
  simp only [pull, Matrix.det_mul, Matrix.det_transpose, abs_mul, hd, abs_neg, abs_one] at he
  apply (sq_eq_sq₀ (mul_nonneg (h.core.volume_pos h.field).le (abs_nonneg _)) zero_le_one).mp
  rw [mul_pow, volume, Real.sq_sqrt (abs_nonneg _), one_pow, sq, ← mul_assoc, mul_comm |(f.g _).det|, he]

end Here

/-! ### Density identity -/

variable (f i)

def regularJac (z : V 4) :=
  (jacmat (f.chart i) (localPt f i z)).det * (mat f i z).det

def target (z : V 4) :=
  Real.exp (2 * (time f i z - f.clock i (lab z).1)) * factor f i z

def density (z : V 4) := f.density i (lab z, z 0)

variable {f i}

namespace Here

variable (h : Here f i D z)
include h

lemma positive : 0 < factor f i z := h.fan.factor_pos h.dst

lemma identity :
    density f i z * (f.volume (event f i z) * |regularJac f i z|) = target f i z := by
  by_cases hr : z 0 = 0
  · have hu := skyDir_pos h.narrow
    have hf : factor f i z = 1 := h.fan.factor_face h.dst (h.radius.trans hr)
    have ht : time f i z = f.clock i (lab z).1 := by rw [time_eq, h.vertex hr]; rfl
    rw [density, regularJac, target, hr, density_zero, abs_mul, h.det_mat hr,
      abs_neg, abs_of_pos (inv_pos_of_pos hu), ← mul_assoc (f.volume _), h.vol_face hr,
      ht, hf, sub_self, mul_zero, Real.exp_zero, one_mul, one_mul, mul_inv_cancel₀ hu.ne']
  · let x := event f i z
    obtain ⟨σ, hx⟩ := h.on hr
    have hm : |regularJac f i z| * z 0 ^ 2 =
        |(jacmat (f.map i) (f.inv x)).det| * (factor f i z * f.nullVec x 0) := by
      have he := congrArg abs (h.det_local.symm.trans (h.det_event hr))
      rw [abs_mul, abs_of_nonneg (sq_nonneg (z 0)), abs_mul (jacmat (f.map i) _).det,
        abs_of_pos (mul_pos h.positive (h.core.nullVec_pos hx.lanes))] at he
      exact he
    have hd : density f i z = z 0 ^ 2 * f.flux i x := by rw [density, Fleet.density, ite_eq_right hr]; rfl
    have hp : f.label x = lab z := h.core.on_label hx
    change _ * (f.volume x * _) = _
    rw [hd, target, time, ← hp]
    have he : Real.exp (2 * (x 0 - f.clock i (f.label x).1)) =
        f.flux i x * (f.volume x * f.nullVec x 0 * |(jacmat (f.map i) (f.inv x)).det|) :=
      (div_mul_cancel₀ _ (h.core.denom_pos h.core.smoothD hx h.mem).ne').symm
    rw [show event f i z = x from rfl, he]
    linear_combination (f.flux i x * f.volume x) * hm

lemma ne : f.volume (event f i z) * |regularJac f i z| ≠ 0 :=
  right_ne_zero_of_mul (h.identity.trans_ne
    (show 0 < target f i z from mul_pos (Real.exp_pos _) h.positive).ne')

lemma cd_density : ContDiffAt ℝ ∞ (density f i) z := by
  have ht : ContDiffAt ℝ ∞ (target f i) z :=
    (contDiffAt_const.mul (h.cd_time.sub
      ((h.core.clock_cd i _ (h.core.label_time h.label)).comp
        (f := fun z => (lab z).1) z Label.cd_unpack.contDiffAt.fst))).exp.mul
      ((h.fan.factor_cd h.dst).comp z h.cd_pt)
  have hj : ContDiffAt ℝ ∞ (regularJac f i) z :=
    (((h.core.chart_cd i h.dia).jacmat (by simp)).comp z h.cd_local).matrix_det.mul
      h.cd_mat.matrix_det
  have hv := (h.core.cd_volume h.core.smoothD le_rfl h.field h.mem).comp z h.cd_event
  refine (ht.div (hv.mul (hj.abs (abs_ne_zero.mp (right_ne_zero_of_mul h.ne))))
    h.ne).congr_of_eventuallyEq ?_
  exact h.near.mono fun _ h => (eq_div_iff h.ne).mpr h.identity

end Here

lemma density_cd (G : f.BaseCore D) {p : Pnt} (hp : p ∈ polar f.maxT)
    (hl : l ∈ f.labels) (he : (f.cone i).launch p = l.pnt p.r) :
    ContDiffAt ℝ ∞ (f.density i) (l, p.r) := by
  have hs : start (l.pack p.r) = (f.cone i).launch p := by
    rw [he, start, lab, Label.unpack_pack, Label.pack_time]
  have h : Here f i D (l.pack p.r) := {
    core := G
    label := by rw [lab, Label.unpack_pack]; exact hl
    src := by rw [hs]; exact (G.star i).launch_mem hp
    dst := by rw [pt, hs, (G.star i).route_launch hp]; exact Pnt.normal_mem hp
  }
  have hc := h.cd_density.comp (f := fun w : Label × ℝ => w.1.pack w.2) (l, p.r)
    Label.cd_pack.contDiffAt
  simpa only [Function.comp_def, density, lab, Label.unpack_pack, Label.pack_time] using hc

end Path

theorem core (G : f.BaseCore D) : f.Core D where
  toBaseCore := G
  current_div := current_div G
  density_cd := Path.density_cd G

public theorem localTheory [Port.Node.Theory] : LocalTheory where
  exists_local := exists_local
  core := core

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Ray.Local.localTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Local

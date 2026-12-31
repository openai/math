module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.RefStation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRFoldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra

/-!
# The middle box construction

The middle piece of [V], Q5 by a graph construction on a fixed box.
Here the geometry of the box itself (metrics defined everywhere,
verified on pre); see `Data` for the rest (tail, margins, data).
In this file:

* p : intermediate point, z = p 0;
* x : box point, λ = x 0;
* p = lift x on the graph, with spatial tails identical;
* chart p : point in the exterior station; dn p : point in the DN end.
* pre means w ≥ 0; the horizon w = 0 itself counts as pre.

We work in stages:

* prolong chart (`Port`);
* design graph (`Canvas`, `Scene`);
* pull metric typically through one of two views (`Scene.metric`).

## Extending the station chart backwards

`chart` blends into the join near (z,w)=(0,0). The prescribed q
has the form w A (w=0 at CH). Blend time and the amplitude A
by convex combinations, preserving a log slope bound in z.
For the angles, unwind using `beta`. The Jacobian has full rank
at w=0 and in the unblended, plain region. By openness it will
have full rank where used: this is arranged by taking the echo
offset large so the chart need only be used very close to CH in
the blending region.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

noncomputable section
open scoped EO Est Price

set_option autoImplicit false
open scoped Accelerate
open SmoothStep
open ContinuousLinearMap renaming
  map_zero → clm_zero, map_smul → clm_smul, map_neg → clm_neg, map_add → clm_add, map_sub → clm_sub

section

open Set Filter Topology Cyl

open scoped Station

variable {p v : X 4} {k : ℕ∞}

/-- Detecting velocities by time, w and angle. -/
lemma detect (hp : 0 < rad p) (ht : v 0 = 0) (hw : fderiv ℝ w p v = 0)
    (hn : fderiv ℝ Opt.dir p v = 0) : v = 0 := by
  have he : (fun p => pt (p 0) (w p + 1) (Opt.dir p)) =ᶠ[𝓝 p] id :=
    Eventually.of_forall fun p => by simp only [w, sub_add_cancel, pt_self, id_eq]
  have h := variation_eq he v
  simpa [ht, hw, hn] using h.symm

lemma det_near {F : X 4 → X 4} (hr : CAt 1 F p) (hd : (jac F p).det ≠ 0) :
    ∀ᶠ y in 𝓝 p, (jac F y).det ≠ 0 :=
  ((smooth 0 _ _).det).continuousAt.eventually_ne hd

namespace Port

variable (P : Port)

def C := 100 + P.c

lemma C_gt : 100 < P.C := by unfold C; price [P.cert.pos]

/-- The plain amplitude. -/
def plain (z : ℝ) := P.d⁻¹ * Real.exp (P.C * (1-z))

/-- Cutoff to a (z,w)-disk, nondecreasing in z through z≤0. -/
def s (p : X 4) := 1 - step ((5*P.d)^2) ((10*P.d)^2) ((p 0)^2 + w p^2)

/-- Argument for reading off angles. Interpolate from the joining
cut with beta-transformed angle to the intermediate point itself. -/
def twist (p : X 4) :=
  pt (P.s p * p 0) (1 + P.s p * w p) (P.beta (P.s p, Opt.dir p))

def T (p : X 4) := P.tCut + p 0 + w p * (P.s p * P.err p)

def A (p : X 4) := (1 - P.s p) * P.plain (p 0) + P.s p * P.coef p

def B (p : X 4) := P.az (P.twist p)

/-- Gap prescription. -/
def Rho (p : X 4) := w p * P.A p

/-- The station chart. -/
def chart (p : X 4) := P.point (P.T p, P.Rho p, P.B p)

/-- Station clock gap before compression. -/
def clock (N : ℝ) (p : X 4) := P.μ (P.T p + N, P.Rho p)

@[scoped est] lemma plain_C (z : ℝ) : CAt k P.plain z := by unfold plain; est

@[scoped est] lemma plain_moves (z v : ℝ) :
    Moves P.plain z v (P.plain z) (v * (-P.C * P.plain z)) := by
  unfold plain
  est
  · rfl
  · price +defeq only

lemma plain_pos (z : ℝ) : 0 < P.plain z :=
  mul_pos (inv_pos.mpr P.pos) (Real.exp_pos _)

lemma plain_large {z : ℝ} (hz : z ≤ 1) : P.d⁻¹ ≤ P.plain z :=
  le_mul_of_one_le_right (inv_nonneg.mpr P.pos.le)
    (Real.one_le_exp (by price [P.C_gt]))

/-! ### Cutoff -/

@[scoped est] lemma s_C (hp : 0 < rad p) : CAt k P.s p := by unfold s; est

lemma s_mem (p : X 4) : P.s p ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (step_le ..), sub_le_self _ (step_nonneg ..)⟩

private lemma ring_lt : (5*P.d)^2 < (10*P.d)^2 :=
  sq_lt_sq' (by price [P.pos]) (by price [P.pos])

lemma s_flat (hp : 0 < rad p) (ht : v 0 = 0) (hw : fderiv ℝ w p v = 0) :
    fderiv ℝ P.s p v = 0 := by
  unfold s
  rw [(variation _ p v).velocity]
  simp [ht, hw]

lemma s_mono (hp : 0 < rad p) (hz : p 0 ≤ 0) : 0 ≤ fderiv ℝ P.s p vert := by
  unfold s
  rw [(variation _ p vert).velocity]
  apply sub_nonneg.mpr
  apply mul_nonpos_of_nonpos_of_nonneg _ (step_deriv P.ring_lt _)
  simpa using mul_nonpos_of_nonneg_of_nonpos zero_le_two hz

def Plain (p : X 4) : Prop := P.s =ᶠ[𝓝 p] fun _ => 0
def Inside (p : X 4) : Prop := P.s =ᶠ[𝓝 p] fun _ => 1

private lemma disk_cont : Continuous (fun p : X 4 => (p 0)^2 + w p^2) :=
  ((continuous_apply _).pow _).add (w_cont.pow _)

lemma cover (p : X 4) :
    P.Plain p ∨ (|p 0| ≤ 10*P.d ∧ |w p| ≤ 10*P.d) := by
  rcases lt_or_ge ((10*P.d)^2) ((p 0)^2 + w p^2) with ho | hi
  · left
    exact (disk_cont.continuousAt.eventually (lt_mem_nhds ho)).mono
      (fun _ h => sub_eq_zero.mpr (step_one P.ring_lt h.le).symm)
  · right
    have hd : 0 ≤ 10*P.d := by price [P.pos]
    exact ⟨abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hi) hd,
      abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hi) hd⟩

lemma cases_plain (p : X 4) : P.Plain p ∨ P.Valid P.d p :=
  (P.cover p).imp_right (fun h => P.valid h.1 h.2)

lemma plain_back (hz : p 0 ≤ -1) : P.Plain p :=
  (P.cover p).resolve_right (by price [P.small])

lemma inside (hz : |p 0| ≤ 4*P.d) (hw : |w p| ≤ P.d) : P.Inside p := by
  have h : (p 0)^2 + w p^2 < (5*P.d)^2 := by
    price only [P.pos, sq_le_sq.mpr (hz.trans (le_abs_self _)),
      sq_le_sq.mpr (hw.trans (le_abs_self _))]
  exact (disk_cont.continuousAt.eventually (gt_mem_nhds h)).mono
    (fun _ h => by rw [s, step_zero P.ring_lt h.le, sub_zero])

/-! ### Time and gap -/

namespace Plain

variable {P} (h : P.Plain p)
include h

lemma s_zero : P.s p = 0 := h.self_of_nhds

lemma time : P.T p = P.tCut + p 0 := by
  rw [T, h.s_zero, zero_mul, mul_zero, add_zero]

lemma amplitude : P.A p = P.plain (p 0) := by
  rw [A, h.s_zero, sub_zero, one_mul, zero_mul, add_zero]

lemma time_near : P.T =ᶠ[𝓝 p] fun y => P.tCut + y 0 :=
  h.eventually_nhds.mono (fun _ h => time h)

lemma amplitude_near : P.A =ᶠ[𝓝 p] fun y => P.plain (y 0) :=
  h.eventually_nhds.mono (fun _ h => amplitude h)

lemma dt (v : X 4) : fderiv ℝ P.T p v = v 0 := by
  rw [h.time_near.fderiv_eq, (variation _ p v).velocity, zero_add]

lemma dA (v : X 4) : fderiv ℝ P.A p v = v 0 * (-P.C * P.A p) := by
  rw [h.amplitude_near.fderiv_eq, (variation _ p v).velocity, h.amplitude]

end Plain

@[scoped est] lemma T_C (p : X 4) : CAt 3999 P.T p := by
  rcases P.cases_plain p with h | h
  · exact (smooth _ _ _).congr_of_eventuallyEq h.time_near
  · unfold T; est [h.err_reg] <;> exact h.pos

@[scoped est] lemma A_C (p : X 4) : CAt 3999 P.A p := by
  rcases P.cases_plain p with h | h
  · exact (smooth _ _ _).congr_of_eventuallyEq h.amplitude_near
  · unfold A; est [h.coef_reg] <;> exact h.pos

lemma A_pos (p : X 4) : 0 < P.A p := by
  rcases P.cases_plain p with h | h
  · rw [h.amplitude]; exact P.plain_pos _
  unfold A
  rcases (P.s_mem p).1.eq_or_lt with e | e <;>
    price +defeq only [P.plain_pos (p 0), h.coef_pos, P.s_mem p, e]

lemma dt (hw : w p = 0) (hd : fderiv ℝ w p v = 0) : fderiv ℝ P.T p v = v 0 := by
  rcases P.cases_plain p with h | h
  · exact h.dt _
  have hp := h.pos
  have he := h.err_reg
  unfold T
  rw [(variation _ p v).velocity, hw, hd]
  simp

/-- Log slope in z. The cutoff derivative is nonnegative here; in the blend
the plain amplitude dominates, so the cutoff term helps. -/
lemma slope (hw : 0 < w p) (hz : p 0 ≤ 0) :
    fderiv ℝ P.A p vert ≤ -(P.c/2) * P.A p := by
  have hc : -P.C * P.plain (p 0) ≤ -(P.c/2) * P.plain (p 0) :=
    mul_le_mul_of_nonneg_right (by unfold C; price [P.cert.pos]) (P.plain_pos _).le
  rcases P.cases_plain p with h | h
  · rwa [h.dA, h.amplitude, vert_head, one_mul]
  have hp := h.pos
  have hr := h.coef_reg
  have hm : P.coef p ≤ P.plain (p 0) := by
    apply le_trans _ (P.plain_large (hz.trans zero_le_one))
    price only [P.pos, h.upper]
  unfold A
  rw [(variation _ p vert).velocity, vert_head]
  price +defeq only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (P.s_mem p).2),
    mul_le_mul_of_nonneg_left (h.slope hw) (P.s_mem p).1,
    mul_le_mul_of_nonneg_left hm (P.s_mono hp hz)]

@[scoped est] lemma rho_C (hp : 0 < rad p) : CAt 3999 P.Rho p := by unfold Rho; est

@[scoped est] lemma clock_C (N : ℝ) (hp : 0 < rad p) : CAt 3999 (P.clock N) p := by
  unfold clock; est

lemma pre_pos (hw : 0 ≤ w p) : 0 < rad p := by unfold w at hw; price

lemma rho_nonneg (hw : 0 ≤ w p) : 0 ≤ P.Rho p := mul_nonneg hw (P.A_pos p).le

lemma dRho (hp : 0 < rad p) (v : X 4) :
    fderiv ℝ P.Rho p v = w p * fderiv ℝ P.A p v + fderiv ℝ w p v * P.A p := by
  unfold Rho; rw [(variation _ p v).velocity]

lemma d_clock (N : ℝ) (hp : 0 < rad p) (v : X 4) :
    fderiv ℝ (P.clock N) p v =
      fderiv ℝ P.μ (P.T p + N, P.Rho p) (fderiv ℝ P.T p v, fderiv ℝ P.Rho p v) := by
  unfold clock
  rw [(variation _ p v).velocity, add_zero]

lemma blend_clock (N : ℝ) (hw : 0 ≤ w p) (hz : p 0 ≤ 0)
    (ht : fderiv ℝ P.T p vert ∈ Ioo 0 2) (hr : P.Rho p ≤ P.a) :
    0 < fderiv ℝ (P.clock N) p vert := by
  have hp := pre_pos hw
  rw [P.d_clock _ hp]
  apply P.μ_blend _ ht hr
  rw [P.dRho hp, (w_vert hp).velocity, zero_mul, add_zero, Rho,
    mul_left_comm _ (w p)]
  rcases hw.eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (P.slope e hz) hw

lemma Plain.speed {P} (h : Plain P p) (N : ℝ) (hp : 0 < rad p) :
    0 < fderiv ℝ (P.clock N) p vert := by
  rw [P.d_clock _ hp, h.dt, P.dRho hp, (w_vert hp).velocity, zero_mul, add_zero,
    h.dA, vert_head, one_mul, mul_left_comm (w p)]
  exact P.μ_plain _ _ (by price [P.C_gt])

/-! ### Angles -/

@[scoped est] lemma twist_C (hp : 0 < rad p) : CAt 4000 P.twist p := by
  have h := P.beta_reg (P.s_mem p) (dir_unit hp)
  unfold twist; est

lemma twist_coords (hp : 0 < rad p) :
    (P.twist p 0, w (P.twist p), Opt.dir (P.twist p)) =
      (P.s p * p 0, P.s p * w p, P.beta (P.s p, Opt.dir p)) := by
  have hr : 0 < 1 + P.s p * w p := by
    unfold w
    rcases (P.s_mem p).1.eq_or_lt with e | e <;> price only [hp, P.s_mem p, e]
  have hu := P.beta_unit (P.s_mem p) (dir_unit hp)
  rw [twist, pt_time, w, rad_pt hr.le hu, dir_pt hr hu, add_sub_cancel_left]

lemma twist_valid (hp : 0 < rad p) : P.Valid P.d (P.twist p) := by
  have h := P.twist_coords hp
  simp only [Prod.mk.injEq] at h
  apply and_imp.mpr P.valid
  rw [h.1, h.2.1]
  rcases P.cover p with h | h
  · rw [h.s_zero]; price [P.pos]
  · price only [h, P.s_mem p]

@[scoped est] lemma B_C (hp : 0 < rad p) : CAt 4000 P.B p := by
  have hm := (P.twist_valid hp).az_reg
  unfold B; est

lemma B_unit (hp : 0 < rad p) : len (P.B p) = 1 := dir_unit (P.twist_valid hp).rad_mem.1

lemma Plain.angle {P} (h : Plain P p) (hp : 0 < rad p) : P.B p = Opt.dir p := by
  have ht := P.twist_coords hp
  simp only [h.s_zero, zero_mul, Prod.mk.injEq] at ht
  rw [B, Passage.az, Passage.bridge, Function.comp_apply,
    Passage.dn_cut ht.2.1 ht.1, ht.2.2, P.beta_zero (dir_unit hp)]

/-- On the horizon and in plain territory, an angular variation
leaving B unchanged vanishes: use angular injectivity of the join, then
of beta. -/
lemma angle_rank (hp : 0 < rad p) (hw : P.s p * w p = 0)
    (ht : v 0 = 0) (hd : fderiv ℝ w p v = 0) (hv : fderiv ℝ P.B p v = 0) : v = 0 := by
  have hn := dir_unit hp
  have hb := P.beta_reg (P.s_mem p) hn
  have h := P.twist_valid hp
  have hp' := h.pos
  have e := variation_eq ((continuous_rad.continuousAt.eventually (lt_mem_nhds hp)).mono
    (fun _ h => P.twist_coords h)) v
  simp only [P.s_flat hp ht hd, ht, hd, mul_zero, zero_mul, add_zero, Prod.mk.injEq] at e
  have hzero : fderiv ℝ P.twist p v = 0 := by
    have hw' : w (P.twist p) = 0 :=
      (congrArg (fun x => x.2.1) (P.twist_coords hp)).trans hw
    apply h.az_rank hw' e.1 e.2.1
    have hr := h.az_reg
    unfold B at hv
    rwa [(variation _ p v).velocity] at hv
  apply detect hp ht hd
  apply P.beta_rank (P.s_mem p) hn _ (Opt.tangent_dir (ret_neg hp) v)
  rw [(variation _ (Opt.dir p) _).velocity, ← e.2.2, hzero, clm_zero]

/-! ### Properties of the station chart -/

@[scoped est] lemma chart_C (hw : 0 ≤ w p) : CAt 3999 P.chart p := by
  have hp : 0 < rad p := pre_pos hw
  have hh := P.point_C (P.T p) (P.rho_nonneg hw) (P.B_unit hp)
  unfold chart; est

lemma chart_near (hw : 0 ≤ w p) :
    ∀ᶠ y in 𝓝 p, (P.chart y 0, P.q (P.chart y), Opt.dir (P.chart y)) =
      (P.T y, P.Rho y, P.B y) := by
  have hp := pre_pos hw
  filter_upwards [(near (fun y => (P.T y, P.Rho y, P.B y)) p).eventually
    (P.coords_near _ (P.rho_nonneg hw) (P.B_unit hp)),
    continuous_rad.continuousAt.eventually (lt_mem_nhds hp)] with y hy h
  exact hy (P.B_unit h)

lemma chart_q (hw : 0 ≤ w p) : P.q (P.chart p) = P.Rho p :=
  congrArg (fun x => x.2.1) (P.chart_near hw).self_of_nhds

lemma chart_velocity (hw : 0 ≤ w p) (v : X 4) :
    fderiv ℝ P.T p v = fderiv ℝ P.chart p v 0 ∧
    fderiv ℝ P.Rho p v = fderiv ℝ P.q (P.chart p) (fderiv ℝ P.chart p v) ∧
    fderiv ℝ P.B p v = fderiv ℝ Opt.dir (P.chart p) (fderiv ℝ P.chart p v) := by
  have hp := pre_pos hw
  have hc := P.rad_pos ((P.chart_q hw).symm ▸ P.rho_nonneg hw)
  have e := variation_eq (P.chart_near hw) v
  simpa only [Prod.mk.injEq] using e.symm

lemma chart_safe {N : ℝ} (hw : 0 ≤ w p) (hc : -0.001 ≤ P.clock N p) :
    rad (P.chart p) ≤ 1.05 :=
  P.rad_le (by price) (by rw [P.chart_q hw]; exact (P.q_safe hc).trans (by price))

lemma clock_speed (N : ℝ) (hw : 0 ≤ w p) (hr : rad (P.chart p) ≤ 1.05)
    (hv : Future (P.G (P.chart p)) dtCov (fderiv ℝ P.chart p v))
    (hn : fderiv ℝ P.chart p v ≠ 0) :
    0 < fderiv ℝ (P.clock N) p v := by
  obtain ⟨dt, dq, -⟩ := P.chart_velocity hw v
  rw [P.d_clock _ (pre_pos hw), dt, dq, ← P.chart_q hw]
  exact P.μ_time hr hv hn _

/-- Triangular Jacobian at w=0. In plain territory triangular even
off w=0, in a different order. -/
lemma det (hw : 0 ≤ w p) (h : w p = 0 ∨ P.Plain p) : (jac P.chart p).det ≠ 0 := by
  have hp := pre_pos hw
  apply det_of_kernel
  intro v hv
  have e := P.chart_velocity hw v
  rw [hv, Pi.zero_apply, clm_zero, clm_zero, P.dRho hp] at e
  obtain ⟨dt, dr, db⟩ := e
  rcases h with hz | hu
  · rw [hz, zero_mul, zero_add] at dr
    have hd := (mul_eq_zero.mp dr).resolve_right (P.A_pos p).ne'
    rw [P.dt hz hd] at dt
    exact P.angle_rank hp (by rw [hz, mul_zero]) dt hd db
  · rw [hu.dt] at dt
    rw [hu.dA, dt, zero_mul, mul_zero, zero_add] at dr
    exact P.angle_rank hp (by rw [hu.s_zero, zero_mul]) dt
      ((mul_eq_zero.mp dr).resolve_right (P.A_pos p).ne') db

namespace Inside

variable {P} (h : P.Inside p)
include h

lemma valid : P.Valid P.d p :=
  (P.cases_plain p).resolve_left (fun h' => one_ne_zero
    (h.self_of_nhds.symm.trans h'.s_zero))

lemma exact_join (hw : 0 ≤ w p) : P.chart =ᶠ[𝓝 p] P.bridge := by
  have a := h.valid
  filter_upwards [a.reg.continuousAt.eventually (P.point_near (a.pre hw)),
    a.t_near, a.q_near, h, continuous_rad.continuousAt.eventually (lt_mem_nhds a.pos)]
    with y hy et eq hs hp
  have ej : P.twist y = y := by
    rw [twist, hs, one_mul, one_mul, P.beta_one (dir_unit hp), w, add_sub_cancel, pt_self]
  rw [chart, T, Rho, A, B, ej, hs, one_mul, sub_self, zero_mul, one_mul, zero_add,
    ← et, ← eq]
  exact hy

lemma agree (hw : 0 ≤ w p) :
    pullMetric dn P.g p = pullMetric P.chart P.G p := by
  have e := h.exact_join hw
  rw [h.valid.agree (h.valid.pre hw)]
  exact pullMetric_congr e.symm rfl

lemma future (hw : 0 ≤ w p) (v : X 4) :
    Future (P.g (dn p)) (Opt.τ (dn p)) (fderiv ℝ dn p v) ↔
      Future (P.G (P.chart p)) dtCov (fderiv ℝ P.chart p v) := by
  have e := h.exact_join hw
  rw [e.self_of_nhds, e.fderiv_eq]
  exact h.valid.future (h.valid.pre hw) h.valid.dt_pos v

end Inside

/-! ### Where the station chart is used -/

structure Viable (N : ℝ) (p : X 4) : Prop where
  thin : w p < P.d
  det : (jac P.chart p).det ≠ 0
  speed : p 0 ≤ 0 → 0 < fderiv ℝ (P.clock N) p vert

/-- When active (through z≤1), we are in a thin region along the horizon;
also have rank, and through z≤0 the clock is increasing. -/
def FarBack (N : ℝ) (p : X 4) : Prop :=
  0 ≤ w p → p 0 ≤ 1 → -0.001 ≤ P.clock N p → P.Viable N p

lemma Plain.good {P} (h : Plain P p) (N : ℝ) : P.FarBack N p := by
  intro hw hz hc
  refine ⟨?_, P.det hw (Or.inr h), fun _ => h.speed N (pre_pos hw)⟩
  rw [← div_lt_one P.pos, div_eq_mul_inv]
  have hb := P.q_safe hc
  rw [Rho, h.amplitude] at hb
  exact ((mul_le_mul_of_nonneg_left (P.plain_large hz) hw).trans hb).trans_lt (by price)

private lemma viable_near (hw : w p = 0) :
    ∀ᶠ y in 𝓝 p, 0 ≤ w y → ∀ N, P.Viable N y := by
  have hw' := hw.ge
  have hp := pre_pos hw'
  have hT : fderiv ℝ P.T p vert ∈ Ioo 0 2 := by
    rw [P.dt hw (w_vert hp).velocity, vert_head]; price
  have ha : P.Rho p < P.a := by rw [Rho, hw, zero_mul]; price [P.cuts]
  filter_upwards [det_near (by est) (P.det hw' (Or.inl hw)),
    (near (fun y => fderiv ℝ P.T y vert) p).eventually (isOpen_Ioo.eventually_mem hT),
    (near P.Rho p).eventually (gt_mem_nhds ha),
    w_cont.continuousAt.eventually (gt_mem_nhds (hw.trans_lt P.pos))]
    with y hd ht hr thin h N
  exact ⟨thin, hd, fun hz => P.blend_clock N h hz ht hr.le⟩

private lemma local_farBack (hw : 0 ≤ w p) :
    ∀ᶠ x in atTop ×ˢ 𝓝 p, P.FarBack x.1 x.2 := by
  rcases hw.eq_or_lt with e | e
  · exact (tendsto_snd.eventually (P.viable_near e.symm)).mono (fun _ h hw _ _ => h hw _)
  -- Off the horizon the clock becomes inactive.
  have hp := pre_pos hw
  have hr : 0 < P.Rho p := mul_pos e (P.A_pos p)
  have hm := ((near (fun y => P.T y - P.Z (P.Rho y)) p).comp tendsto_snd).add_atTop tendsto_fst
  filter_upwards [hm.eventually (eventually_gt_atTop 1),
    tendsto_snd.eventually ((near P.Rho p).eventually (lt_mem_nhds hr))]
    with x hx hx' _ _ hc
  have h := hc.trans (P.μ_inner _ hx')
  exfalso
  rw [Function.comp_apply] at hx
  price +defeq only [hx, h]

/-- Take the echo offset large to get these properties uniformly. -/
lemma farBack : ∀ᶠ N in atTop, ∀ p, P.FarBack N p := by
  let K := {p : X 4 | p 0 ∈ Icc (-1) 1 ∧ w p ∈ Icc 0 1}
  have hk : IsCompact K := compact_rect isCompact_Icc isCompact_Icc
  have ev : ∀ᶠ x in atTop ×ˢ 𝓝ˢ K, P.FarBack x.1 x.2 :=
    hk.mem_prod_nhdsSet_of_forall (fun p hp => P.local_farBack hp.2.1)
  filter_upwards [ev.curry] with N h p
  rcases P.cover p with hu | hs
  · exact hu.good N
  intro hw
  have : p ∈ K := ⟨by price [P.small], by price [P.small]⟩
  exact h.self_of_nhdsSet p this hw

end Port
end

/-!
## The glued graph

The pure DN slices y=v(λ,R), R=1+w, between initial data and gate.
Strictly decreasing in both arguments. Combine with station
clock slices by taking a smooth max of defining functions H.
Solve H=0 for z, giving a graph over the box. This simultaneously joins regions and rounds corners.
-/

section

open Set Filter Topology Cyl

open scoped Station Port

/-- Initial tail height with gate correction. -/
def corrected (e : Exterior) (Y R : ℝ) := e.V R - 2*Y/R

/-- Numerical tail asymptotics needed to draw the slices and marking. -/
structure Adjusted (e : Exterior) (Y R : ℝ) : Prop where
  reg : CAt 3000 (corrected e Y) R
  bounds : R * corrected e Y R ∈ Icc 1 3
  slope : deriv (corrected e Y) R ≤ 0
  T_reg : CAt 3000 e.T R
  T_bound : R/2 ≤ e.T R
  T_deriv : 0 < deriv e.T R

/-- Fix a gate `Y` and a tail threshold `L`. -/
structure Canvas extends Port where
  Y : ℝ
  gate : Y ∈ Ioo 0 (d/10)
  L : ℝ
  big : 100 < L
  room : 3*e.start/L < d
  tail {R} : L ≤ R → Adjusted e Y R

namespace Canvas

variable (P : Canvas) {R l : ℝ}

lemma L_pos : 0 < P.L := by price [P.big]

/-! ### Loft and base profile

We reuse the loft for the marking in `Data`.
-/

/-- Evaluate large-R functions here. Push the argument past L
while maintaining strictly positive slope; identity far out. -/
def loft (R : ℝ) := R + 0.5 * Fold.ramp (3*P.L - R)

@[scoped est] lemma loft_C {k : ℕ∞} (R : ℝ) : CAt k P.loft R := by unfold loft; est

lemma loft_large (h : -2 ≤ R) : P.L ≤ P.loft R := by
  unfold loft
  price +defeq only [Fold.le_ramp (3*P.L - R), P.big, h]

lemma loft_ge (R : ℝ) : R ≤ P.loft R :=
  le_add_of_nonneg_right (mul_nonneg (by price) (Fold.ramp_nonneg _))

lemma loft_far (h : 4*P.L ≤ R) : P.loft R = R := by
  rw [loft, Fold.ramp_eq_zero.mpr (by rw [Fold.width]; price [P.big]), mul_zero, add_zero]

lemma loft_deriv (R : ℝ) : 0 < deriv P.loft R := by
  unfold loft
  rw [(variation _ R 1).to_deriv.deriv]
  price +defeq only [Fold.deriv_ramp_mem (3*P.L - R)]

lemma corr_nonneg (h : P.L ≤ R) : 0 ≤ corrected P.e P.Y R :=
  (pos_of_mul_pos_right (zero_lt_one.trans_le (P.tail h).bounds.1) (P.L_pos.trans_le h).le).le

lemma corr_le (h : P.L ≤ R) : corrected P.e P.Y R ≤ 3/P.L :=
  (le_div_iff₀' P.L_pos).mpr
    ((mul_le_mul_of_nonneg_right h (P.corr_nonneg h)).trans (P.tail h).bounds.2)

lemma corr_small (h : P.L ≤ R) : corrected P.e P.Y R ≤ 1 :=
  (P.corr_le h).trans (by price [P.big])

/-- Base profile. Drop from 1 within the collar; stay small to fit
the narrow strip; settle to the corrected profile in the full tail. -/
def base (R : ℝ) := 1 - step (1+P.d) (1+2*P.d) R * (1 - corrected P.e P.Y (P.loft R))

@[scoped est] lemma base_C (h : 0 < R) : CAt 3000 P.base R := by
  unfold base; est [(P.tail (P.loft_large (R := R) (by price))).reg]

lemma base_mem (h : 0 < R) : P.base R ∈ Icc 0 1 := by
  have hl := P.loft_large (R := R) (by price)
  have hu := sub_nonneg.mpr (P.corr_small hl)
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hu (step_le ..)).trans (sub_le_self _ (P.corr_nonneg hl))),
    sub_le_self _ (mul_nonneg (step_nonneg ..) hu)⟩

lemma base_one (h : R ≤ 1+P.d) : P.base R = 1 := by
  rw [base, step_zero (by price [P.pos]) h, zero_mul, sub_zero]

lemma base_high (h : 1+2*P.d ≤ R) : P.base R = corrected P.e P.Y (P.loft R) := by
  rw [base, step_one (by price [P.pos]) h, one_mul, sub_sub_cancel]

lemma base_deriv (h : 0 < R) : deriv P.base R ≤ 0 := by
  have hl := P.loft_large (R := R) (by price)
  have hc := (P.tail hl).reg
  unfold base
  rw [(variation _ R 1).to_deriv.deriv, sub_nonpos, one_mul]
  refine add_nonneg (mul_nonneg (step_nonneg ..) (sub_nonneg.mpr ?_))
    (mul_nonneg (step_deriv (by price [P.pos]) _) (sub_nonneg.mpr (P.corr_small hl)))
  rw [fderiv_eq_smul_deriv, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (P.loft_deriv R).le (P.tail hl).slope

/-! ### Drawing slices -/

def ζ (l : ℝ) := 1 - step 0.5 0.75 l

@[scoped est] lemma ζ_C {k : ℕ∞} (l : ℝ) : CAt k ζ l := by unfold ζ; est

lemma ζ_mem (l : ℝ) : ζ l ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (step_le ..), sub_le_self _ (step_nonneg ..)⟩

lemma ζ_one (hl : l ≤ 0.5) : ζ l = 1 := by rw [ζ, step_zero (by price) hl, sub_zero]
lemma ζ_zero (hl : 0.75 ≤ l) : ζ l = 0 := by rw [ζ, step_one (by price) hl, sub_self]

lemma ζ_deriv (l : ℝ) : deriv ζ l ≤ 0 := by
  unfold ζ
  rw [(variation _ l 1).to_deriv.deriv, one_mul, sub_nonpos]
  exact step_deriv (by price) _

/-- DN slice profile v(λ,R). -/
def V (p : ℝ × ℝ) := ζ p.1 * P.base p.2 + P.Y * (2-p.1) / p.2

@[scoped est] lemma V_C {p : ℝ × ℝ} (h : 0 < p.2) : CAt 3000 P.V p := by
  unfold V; est; exact h.ne'

lemma V_time (l : ℝ) (h : 0 < R) : fderiv ℝ P.V (l, R) (1, 0) < 0 := by
  unfold V
  rw [(variation _ (l, R) (1, 0) (by est; exact h.ne')).velocity]
  simp only [clm_zero, mul_zero, zero_add, zero_mul, add_zero, sub_zero, zero_sub, mul_neg, mul_one]
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonpos_of_nonneg (ζ_deriv l) (P.base_mem h).1)
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos P.gate.1) h)
      (sq_pos_of_pos h))

lemma V_rad (hl : l < 2) (h : 0 < R) : fderiv ℝ P.V (l, R) (0, 1) < 0 := by
  unfold V
  rw [(variation _ (l, R) (0, 1) (by est; exact h.ne')).velocity]
  simp only [clm_zero, mul_zero, zero_mul, add_zero, sub_zero, zero_sub, mul_one]
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (ζ_mem l).1 (P.base_deriv h))
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos P.gate.1 (sub_pos.mpr hl)))
      (sq_pos_of_pos h))

lemma V_pos (hl : l < 2) (h : 0 < R) : 0 < P.V (l, R) :=
  add_pos_of_nonneg_of_pos (mul_nonneg (ζ_mem l).1 (P.base_mem h).1)
    (div_pos (mul_pos P.gate.1 (sub_pos.mpr hl)) h)

private lemma V_up (hl : -1 ≤ l) (h : 0 < R) : P.V (l, R) ≤ P.base R + (P.d/2) / R :=
  add_le_add (mul_le_of_le_one_left (P.base_mem h).1 (ζ_mem l).2)
    (div_le_div_of_nonneg_right (by dsimp only; price only [hl, P.gate]) h.le)

lemma V_le (hl : -1 ≤ l) (h : 0.5 ≤ R) : P.V (l, R) ≤ 1 + P.d := by
  have hp : 0 < R := by price
  exact (P.V_up hl hp).trans (add_le_add (P.base_mem hp).2
    ((div_le_iff₀ hp).mpr (by price [P.pos])))

lemma V_start (hl : l ≤ 0.5) (h : 0 < R) (ha : R ≤ 1 + P.d) : 1 < P.V (l, R) := by
  simp only [V, ζ_one hl, P.base_one ha, one_mul]
  exact lt_add_of_pos_right _ (div_pos (mul_pos P.gate.1 (by price)) h)

lemma V_tail (l : ℝ) (h : 4*P.L ≤ R) :
    P.V (l, R) = ζ l * corrected P.e P.Y R + P.Y*(2-l)/R := by
  simp only [V, P.base_high (show 1+2*P.d ≤ R by price [P.big, P.small]), P.loft_far h]

lemma V_slice (h : 4*P.L ≤ R) : P.V (0, R) = P.e.V R := by
  rw [P.V_tail _ h, ζ_one (by price), one_mul, corrected, sub_zero,
    mul_comm P.Y, sub_add_cancel]

lemma V_gate (hl : 0.75 ≤ l) (R : ℝ) : P.V (l, R) = P.Y * (2-l)/R := by
  simp only [V, ζ_zero hl, zero_mul, zero_add]

lemma V_shape (hl : l ∈ Ico (-1) 2) (h : 1 ≤ R) :
    (-R, P.V (l, R)) ∈ P.e.shape := by
  have hp := zero_lt_one.trans_le h
  have hv := P.V_pos hl.2 hp
  have hw := P.width
  have hd := P.pos
  rcases le_total R (1+2*P.d) with hr | hr
  · exact Or.inl (Or.inl (show -R ∈ Icc (-1-P.e.width) (-1+P.e.width)
      ∧ P.V (l, R) ∈ Icc 0 (1+P.e.width) from by price [P.V_le hl.1 (le_trans (by price) h)]))
  have hm : - -R * P.V (l, R) ≤ R * P.base R + P.d/2 := by
    have u := mul_le_mul_of_nonneg_left (P.V_up hl.1 hp) hp.le
    rwa [neg_neg, ← mul_div_cancel₀ (P.d/2) hp.ne', ← mul_add]
  have h0 := mul_nonneg (neg_neg R ▸ hp.le) hv.le
  rw [P.base_high hr] at hm
  have hm' := P.loft_large (R := R) (by price)
  rcases le_total P.e.start R with hb | hb
  · have h3 := (mul_le_mul_of_nonneg_right (P.loft_ge R) (P.corr_nonneg hm')).trans
      (P.tail hm').bounds.2
    have h6 : - -R * P.V (l, R) ≤ 6 :=
      hm.trans (by price only [h3, P.small])
    exact Or.inr ⟨neg_le_neg hb, h0, h6⟩
  have hq := mul_le_mul hb (P.corr_le hm') (P.corr_nonneg hm') (hp.le.trans hb)
  rw [← mul_div_assoc, mul_comm P.e.start] at hq
  have he : - -R * P.V (l, R) ≤ P.e.width :=
    hm.trans (by price only [hq, P.room, hw, hd])
  exact Or.inl (Or.inr ⟨show -R ≤ -1 + P.e.width from by price, h0, he⟩)

/-- DN slice gap, y decreasing with λ, evaluated at intermediate point. -/
def D (x : ℝ × X 4) := P.V (x.1, rad x.2) - (1 - x.2 0)

variable {p : X 4}

@[scoped est] lemma D_C (l : ℝ) (hp : 0 < rad p) : CAt 3000 P.D (l, p) := by
  unfold D; est

lemma D_vert (l : ℝ) (hp : 0 < rad p) : fderiv ℝ P.D (l, p) (0, vert) = 1 := by
  unfold D
  rw [(variation _ (l, p) (0, vert)).velocity]
  simp [Prod.mk_zero_zero]

lemma D_time (l : ℝ) (hp : 0 < rad p) : fderiv ℝ P.D (l, p) (1, 0) < 0 := by
  unfold D
  rw [(variation _ (l, p) (1, 0)).velocity]
  simpa using P.V_time l hp

lemma D_future (hl : l < 2) (hp : 0 < rad p)
    (hg : Opt.Form (dn p) (P.g (dn p))) {v : X 4}
    (hv : Future (P.g (dn p)) (Opt.τ (dn p)) (fderiv ℝ dn p v))
    (hn : v ≠ 0) :
    0 < fderiv ℝ P.D (l, p) (0, v) := by
  have eu : (fun y => ret (dn y)) =ᶠ[𝓝 p] (fun y => -rad y) :=
    Eventually.of_forall (fun _ => rfl)
  have ey : (fun y => uncY (dn y)) =ᶠ[𝓝 p] (fun y => 1 - y 0) :=
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hp)).mono (fun _ => uncY_dn)
  have hr := hg.ret_neg
  have eu' := variation_eq eu v
  have ey' := variation_eq ey v
  have hd := hg.oriented.isTime_iff.mp
    (hg.isTime (neg_pos.mpr (P.V_rad hl hp)) (neg_neg_of_pos zero_lt_one)) _ hv
    (fun h => hn (kernel_of_det (dn_det hp) h))
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, eu', ey', smul_eq_mul,
    smul_eq_mul, neg_one_mul, neg_mul_neg, ← sub_eq_add_neg] at hd
  unfold D
  rw [(variation _ (l, p) (0, v)).velocity]
  have hs (a : ℝ) :
      fderiv ℝ P.V (l, rad p) (0, a) = fderiv ℝ P.V (l, rad p) (0, 1) * a := by
    rw [mul_comm, ← smul_eq_mul, ← clm_smul]
    simp
  dsimp only
  rwa [hs]

end Canvas

/-! ### Gluing by a smooth max -/

/-- All pieces and offset N fixed. -/
structure Scene extends Canvas where
  N : ℝ
  early : 10 < tCut + N
  farBack (p : X 4) : toPort.FarBack N p

open scoped Canvas

variable {k : ℕ∞} {x p : X 4} {l a : ℝ}

/-- Cap the range of the station clock. -/
def squeeze (t : ℝ) := 0.1 * (1 - Real.exp (-t))

@[scoped est] lemma squeeze_C (t : ℝ) : CAt k squeeze t := by
  unfold squeeze; est

lemma squeeze_deriv (t : ℝ) : 0 < deriv squeeze t := by
  unfold squeeze
  rw [(variation _ t 1).to_deriv.deriv]
  price

lemma squeeze_zero : squeeze 0 = 0 := by simp [squeeze]

lemma squeeze_hi (t : ℝ) : squeeze t < 0.1 := by unfold squeeze; price

lemma squeeze_lo (h : a ≤ -0.001) : squeeze a < -0.00001 := by
  unfold squeeze
  price +defeq only [h, Real.add_one_le_exp (-a)]

@[scoped est] lemma squeeze_moves (t v : ℝ) :
    Moves squeeze t v (squeeze t) (v * deriv squeeze t) :=
  Moves.of_has (squeeze_C t).diff1.hasDerivAt.hasFDerivAt

namespace Scene

variable (P : Scene)

def ε := P.d/1000
def window : Set ℝ := Icc (-P.ε) (1+P.ε)

lemma ε_bounds : 0 < P.ε ∧ P.ε < 0.000001 ∧ P.ε < P.d := by
  unfold ε; price [P.pos, P.small]

lemma window_bounds (h : l ∈ P.window) : l ∈ Ioo (-1) 2 := by
  unfold window at h; price [P.ε_bounds]

/-- Station gap; compare the DN gap D. -/
def S (x : ℝ × X 4) := squeeze (P.clock P.N x.2) - x.1

/-- Merged gap. H = 0 will define the graph. -/
def H (x : ℝ × X 4) := Fillet.blend P.ε (P.S x) (P.D x)

@[scoped est] lemma S_C (l : ℝ) (hp : 0 < rad p) : CAt 3000 P.S (l, p) := by
  unfold S; est

@[scoped est] lemma H_C (l : ℝ) (hp : 0 < rad p) : CAt 3000 P.H (l, p) :=
  Fillet.blend_smooth _ (P.S_C _ hp) (P.D_C _ hp)

lemma D_low (hl : l ∈ P.window) (hr : 0.5 ≤ rad p) (hz : p 0 ≤ -2*P.d) :
    P.D (l, p) < -P.ε := by
  change P.V (l, rad p) - (1-p 0) < _
  price +defeq only [P.V_le (P.window_bounds hl).1.le hr, hz, P.ε_bounds]

/-- A root over the pre-box (λ in the closed window, w ≥ 0). -/
structure Root (l : ℝ) (p : X 4) : Prop where
  win : l ∈ P.window
  pre : 0 ≤ w p
  zero : P.H (l, p) = 0

lemma D_zero (hz : P.H (l, p) = 0) (hs : P.S (l, p) < -P.ε) : P.D (l, p) = 0 := by
  rw [H, Fillet.blend_comm] at hz
  have he := Fillet.blend_cases P.ε_bounds.1 (P.D (l, p)) (P.S (l, p))
  rw [hz] at he
  exact (he.resolve_right (lt_neg_iff_add_neg.mp hs).not_ge).symm

namespace Root

variable {P} (h : P.Root l p)
include h

lemma rad_ge : 1 ≤ rad p := sub_nonneg.mp h.pre
lemma pos : 0 < rad p := zero_lt_one.trans_le h.rad_ge

lemma cap : P.V (l, rad p) ≤ 1 - p 0 :=
  sub_nonpos.mp ((Fillet.right_le_blend P.ε_bounds.1 _ _).trans_eq h.zero)

lemma D_active (hd : -P.ε ≤ P.D (l, p)) : -2*P.d < p 0 :=
  lt_of_not_ge (fun hz => hd.not_gt (P.D_low h.win (le_trans (by price) h.rad_ge) hz))

lemma pure_z (hs : P.S (l, p) < -P.ε) : -2*P.d < p 0 := by
  apply h.D_active
  rw [P.D_zero h.zero hs]
  exact neg_nonpos.mpr P.ε_bounds.1.le

lemma station_active (hz : p 0 ≤ -2*P.d) : -P.ε ≤ P.S (l, p) :=
  le_of_not_gt (fun hs => hz.not_gt (h.pure_z hs))

/-! Station gap active: the choice of N puts us in a thin region;
here v starts above 1, forcing z ≤ 0. Use station speed and (from
z = −4d up) the exact join. -/

section Station
variable (hs : -P.ε ≤ P.S (l, p))
include hs

lemma clock : -0.001 ≤ P.clock P.N p := by
  by_contra! hc
  have hl : -P.ε ≤ l := h.win.1
  change -P.ε ≤ squeeze (P.clock P.N p) - l at hs
  price only [hs, squeeze_lo hc.le, P.ε_bounds, hl]

omit h in
lemma early : l ≤ 0.5 := by
  change -P.ε ≤ squeeze (P.clock P.N p) - l at hs
  price only [hs, squeeze_hi (P.clock P.N p), P.ε_bounds]

lemma viable : P.Viable P.N p := by
  have hv := P.V_pos (P.window_bounds h.win).2 h.pos
  exact P.farBack p h.pre (by price +defeq only [hv, h.cap]) (h.clock hs)

lemma low : p 0 ≤ 0 := by
  have hw := (h.viable hs).thin
  unfold w at hw
  have hv := P.V_start (early hs) h.pos (by price only [hw])
  price +defeq only [hv, h.cap]

lemma inside (hz : -4*P.d ≤ p 0) : P.Inside p :=
  P.inside (by price +defeq only [hz, h.low hs])
    (by price +defeq only [h.pre, (h.viable hs).thin])

lemma safe : rad (P.chart p) ≤ 1.05 := P.chart_safe h.pre (h.clock hs)

lemma vert_speed : 0 < fderiv ℝ (P.clock P.N) p vert :=
  (h.viable hs).speed (h.low hs)

end Station

/-- From −4d up, DN metric available. -/
lemma onEnd (hz : -4*P.d ≤ p 0) : P.OnEnd p := by
  rcases lt_or_ge (P.S (l, p)) (-P.ε) with hs | hs
  · have hl := P.window_bounds h.win
    have hy : 1 - p 0 = P.V (l, rad p) := (sub_eq_zero.mp (P.D_zero h.zero hs)).symm
    constructor
    · rw [uncY_dn h.pos, hy]; exact P.V_pos hl.2 h.pos
    · rw [uncY_dn h.pos, hy]
      exact P.V_shape ⟨hl.1.le, hl.2⟩ h.rad_ge
  · exact (h.inside hs hz).valid.toOnEnd

/-- H increases along a variation if both gaps do where active:
its differential is a convex combination. -/
lemma increase (v : ℝ × X 4)
    (hS : -P.ε ≤ P.S (l, p) → 0 < fderiv ℝ P.S (l, p) v)
    (hD : -P.ε ≤ P.D (l, p) → 0 < fderiv ℝ P.D (l, p) v) :
    0 < fderiv ℝ P.H (l, p) v := by
  have hp : 0 < rad p := h.pos
  have hb : P.H (l, p) - P.ε = -P.ε := by rw [h.zero, zero_sub]
  have hs : DifferentiableAt ℝ P.S (l, p) := by est
  have hd : DifferentiableAt ℝ P.D (l, p) := by est
  rcases Fillet.blend_oracle P.ε_bounds.1 hs hd v with hs | hd
  · exact (hS (hb.ge.trans hs.1)).trans_le hs.2
  · exact (hD (hb.ge.trans hd.1)).trans_le hd.2

lemma H_time : fderiv ℝ P.H (l, p) (1, 0) < 0 := by
  rw [← neg_pos, ← clm_neg]
  apply h.increase
  · intro _
    have hp := h.pos
    unfold S
    rw [clm_neg, (variation _ (l, p) (1, 0)).velocity]
    simp
  · intro _; rw [clm_neg]; exact neg_pos.mpr (P.D_time l h.pos)

/-- At fixed λ, station clock increase needed if S active;
DN gap increase only needed above −2d. -/
lemma horizontal (v : X 4)
    (hst : -P.ε ≤ P.S (l, p) → 0 < fderiv ℝ (P.clock P.N) p v)
    (hdn : -2*P.d < p 0 → 0 < fderiv ℝ P.D (l, p) (0, v)) :
    0 < fderiv ℝ P.H (l, p) (0, v) := by
  have hp := h.pos
  refine h.increase _ (fun hs => ?_) (fun hd => hdn (h.D_active hd))
  unfold S
  rw [(variation _ (l, p) (0, v)).velocity]
  dsimp only
  rw [sub_zero]
  exact mul_pos (hst hs) (squeeze_deriv _)

lemma H_vert : 0 < fderiv ℝ P.H (l, p) (0, vert) :=
  h.horizontal vert h.vert_speed (fun _ => by rw [P.D_vert _ h.pos]; exact zero_lt_one)

end Root

/-! ### The graph -/

def start := -20 - (P.tCut + P.N)

lemma start_bound : P.start < -30 := by unfold start; price [P.early]

def F (y : X 4 × ℝ) := P.H (y.1 0, X.cons y.2 (X.tail y.1))

def solve (x : X 4) := firstZero P.start (fun z => P.F (x, z))

/-- Lift a box point onto the graph. -/
def lift (x : X 4) := X.cons (P.solve x) (X.tail x)

private lemma H_lo {l : ℝ} (hl : l ∈ P.window) (hw : 0 ≤ w p)
    (hz : p 0 = P.start) : P.H (l, p) < 0 := by
  have hc : P.clock P.N p ≤ -0.001 := by
    apply (P.μ_le _ _).trans
    have hb := P.plain_back (p := p) (by price [P.start_bound])
    rw [hb.time, hz, start]; price +defeq only
  have hs : P.S (l, p) < 0 := by
    change squeeze (P.clock P.N p) - l < 0
    price only [squeeze_lo hc, (show -P.ε ≤ l from hl.1), P.ε_bounds]
  have hr : 0.5 ≤ rad p := le_trans (by price) (sub_nonneg.mp hw)
  have hd := P.D_low hl hr (by price +defeq only [hz, P.start_bound, P.small])
  unfold H
  rcases Fillet.blend_cases P.ε_bounds.1 (P.S (l, p)) (P.D (l, p)) with he | he
  · exact he.trans_lt hs
  · exact he.trans_lt (lt_neg_iff_add_neg.mp hd)

private lemma H_hi (hl : l ∈ P.window) (hw : 0 ≤ w p)
    (hz : p 0 = 1) : 0 < P.H (l, p) := by
  refine lt_of_lt_of_le ?_ (Fillet.right_le_blend P.ε_bounds.1 _ _)
  change 0 < P.V (l, rad p) - (1 - p 0)
  rw [hz, sub_self, sub_zero]
  exact P.V_pos (P.window_bounds hl).2 (Port.pre_pos hw)

private lemma F_reg (hp : 0 < rad x) (z : ℝ) :
    CAt 3000 P.F (x, z) := by
  have hp : 0 < rad (X.cons z (X.tail x)) := hp
  unfold F; est

private lemma F_speed (hp : 0 < rad x) (z : ℝ) :
    fderiv ℝ P.F (x, z) (0, 1) =
      fderiv ℝ P.H (x 0, X.cons z (X.tail x)) (0, vert) := by
  unfold F
  have hp : 0 < rad (X.cons z (X.tail x)) := hp
  rw [(variation _ (x, z) (0, 1)).velocity]
  rfl

/-- Pre-box, including time margins. -/
structure Pre (x : X 4) : Prop where
  win : x 0 ∈ P.window
  pre : 0 ≤ w x

namespace Pre

variable {P} (h : P.Pre x)
include h

/-- First root above the lower cutoff; uniqueness and regularity. -/
lemma solved : Finds 3000 P.F P.start P.solve x := by
  have hp := Port.pre_pos h.pre
  apply finds_firstZero (b := 1) (by enat_omega) (by price [P.start_bound])
  · exact P.H_lo h.win h.pre rfl
  · exact le_of_lt (P.H_hi h.win h.pre rfl)
  · exact P.F_reg hp
  intro z _ hz
  rw [P.F_speed hp z]
  exact (show P.Root (x 0) (X.cons z (X.tail x)) from ⟨h.win, h.pre, hz⟩).H_vert

lemma lift_reg : CAt 3000 P.lift x := by
  unfold lift; est [h.solved.reg]

lemma lift_near :
    (fun y => P.H (y 0, P.lift y)) =ᶠ[𝓝 x] fun _ => 0 :=
  h.solved.solves.mono (fun _ => And.right)

lemma root : P.Root (x 0) (P.lift x) :=
  ⟨h.win, h.pre, h.lift_near.self_of_nhds⟩

/-- Linearized graph equation. -/
lemma lift_d (v : X 4) :
    fderiv ℝ P.H (x 0, P.lift x) (0, fderiv ℝ P.lift x v) =
      -(v 0) * fderiv ℝ P.H (x 0, P.lift x) (1, 0) := by
  have hp := h.root.pos
  have hl := h.lift_reg
  have he := variation_eq h.lift_near v
  rw [neg_mul, eq_neg_iff_add_eq_zero, ← smul_eq_mul, ← clm_smul, ← clm_add]
  simpa using he

lemma lift_det : (jac P.lift x).det ≠ 0 := by
  apply det_of_kernel
  intro v hv
  have e := h.lift_d v
  rw [hv, show ((0:ℝ), (0:X 4)) = 0 from rfl, clm_zero] at e
  have ht := (mul_eq_zero.mp e.symm).resolve_right h.root.H_time.ne
  have hd : (fun y => X.tail (P.lift y)) =ᶠ[𝓝 x] X.tail := Eventually.of_forall fun _ => rfl
  have hl := h.lift_reg
  have ed := variation_eq hd v
  rw [hv] at ed
  exact X.ext_tail (neg_eq_zero.mp ht) ed.symm

lemma lift_time {v : X 4}
    (hd : 0 < fderiv ℝ P.H (x 0, P.lift x) (0, fderiv ℝ P.lift x v)) :
    0 < v 0 := by
  rw [h.lift_d] at hd
  price only [hd, h.root.H_time]

end Pre

end Scene
end

/-!
## The box metric

Pull the station or DN metric back to the box through the graph;
blend in the joining overlap (this only affects post).
On the pre-box, prove temporality by linearizing the graph.
Both visible metrics come with a compatible orientation, so the
horizontal differential of H is positive on images of future vectors
under graph tangent maps with that orientation. This means that
the λ coefficient of each such vector is positive.
-/

open Set Filter Topology Cyl

open scoped Station Port Canvas Scene

variable {x : X 4}

/-- Looking into a temporal metric by a nonsingular map. Transfer
of the time orientation to τ is certified by testing on causal
vectors. Used with τ = dt on either view of the box, and also in
`Data` for the fold comparisons. -/
structure View (k : ℕ∞) (F : X 4 → X 4) (g : GField) (τ x : X 4) : Prop where
  reg : CAt (k+2+1) F x
  rank : (jac F x).det ≠ 0
  target : TemporalAt (k+2) g (F x)
  time {v} : Future (g (F x)) dtCov (fderiv ℝ F x v) → fderiv ℝ F x v ≠ 0 → 0 < τ ⬝ᵥ v

namespace View

variable {F : X 4 → X 4} {g : GField} {τ : X 4} {k : ℕ∞}

lemma pull_oriented (h : View k F g τ x) :
    Oriented (pullMetric F g x) ((jac F x).tp.mv dtCov) :=
  h.target.temporal.pull h.rank

lemma isTime (h : View k F g τ x) :
    IsTime (pullMetric F g x) ((jac F x).tp.mv dtCov) τ := by
  apply h.pull_oriented.isTime_iff.mpr
  intro v hv hn
  exact h.time (by rw [← jac_mv]; exact future_pull.mp hv)
    (fun e => hn (kernel_of_det h.rank e))

lemma good (h : View k F g dtCov x) : TemporalAt (k+2) (pullMetric F g) x :=
  let hm := h.target.metricAt.pull h.reg h.rank
  TemporalAt.of_symm hm.reg (h.pull_oriented.oriented h.isTime) hm.symm

lemma vac (h : View k F g τ x) (hv : ric g (F x) = 0) : ric (pullMetric F g) x = 0 :=
  vac_pull (h.target.of_le (by enat_omega)).metricAt (by est [h.reg]) h.rank hv

end View

namespace Scene

variable (P : Scene)

def st := P.chart ∘ P.lift
def far := dn ∘ P.lift

def sh (x : X 4) := step (-3.5*P.d) (-2.5*P.d) (P.lift x 0)

/-- Physical metric of the middle box. -/
def metric (x : X 4) : Mat 4 :=
  (1 - P.sh x) • pullMetric P.st P.G x + P.sh x • pullMetric P.far P.g x

lemma overlap : -4*P.d ≤ -2*P.d := by price only [P.pos]

namespace Pre

variable {P} (h : P.Pre x)
include h

/-- Up to z = −2d, use the station view; here λ is temporal
from the station calculation alone. -/
lemma st_view (hz : P.lift x 0 ≤ -2*P.d) : View 1998 P.st P.G dtCov x := by
  have hs := h.root.station_active hz
  have hw : 0 ≤ w (P.lift x) := h.root.pre
  have hl := h.lift_reg
  have hi := P.high
  have hm := (P.G_good (h.root.safe hs)).of_le (show 2000 ≤ _ by enat_omega)
  refine ⟨?_, ?_, hm, ?_⟩
  · unfold st; est
  · rw [st, jac_comp (by est) (by est), Mat.det_mm]
    exact mul_ne_zero ((h.root.viable hs).det) h.lift_det
  · intro v hv hn
    rw [dtCov_dot]
    apply h.lift_time
    apply h.root.horizontal
    · intro _
      rw [st, fderiv_comp _ (by est) (by est)] at hv hn
      exact P.clock_speed _ hw (h.root.safe hs) hv hn
    · exact fun hh => (hz.not_gt hh).elim

/-- From z = −4d up, use the DN view. When station clock
increase is needed, exploit the overlap (same future cone). -/
lemma far_view (hz : -4*P.d ≤ P.lift x 0) :
    View 1998 P.far P.g dtCov x := by
  have hp : 0 < rad (P.lift x) := h.root.pos
  have hl := h.lift_reg
  have hg := h.root.onEnd hz
  have hf := hg.form
  constructor
  · unfold far; est
  · rw [far, jac_comp (by est) (by est), Mat.det_mm]
    exact mul_ne_zero (dn_det hp) h.lift_det
  · exact TemporalAt.of_symm (hg.metric.reg.lower (by enat_omega))
      (hf.temporal hg.off) hg.metric.symm
  · intro v hx hn
    rw [far, fderiv_comp _ (by est) (by est), ContinuousLinearMap.comp_apply] at hx hn
    have hv := (hf.oriented.future_iff (hf.dt_isTime hg.off)).mpr hx
    have hn' : fderiv ℝ P.lift x v ≠ 0 := fun e => hn (by rw [e, clm_zero])
    rw [dtCov_dot]
    apply h.lift_time
    apply h.root.horizontal
    · intro hs
      have hv' := ((h.root.inside hs hz).future h.root.pre _).mp hv
      exact P.clock_speed _ h.root.pre (h.root.safe hs) hv'
        (fun e => hn' (kernel_of_det ((h.root.viable hs).det) e))
    · exact fun _ => P.D_future (P.window_bounds h.win).2 hp hf hv hn'

lemma left (hz : P.lift x 0 ≤ -4*P.d) : P.metric =ᶠ[𝓝 x] pullMetric P.st P.G := by
  have hl := h.lift_reg
  have hm : P.lift x 0 < -3.5*P.d := by price only [P.pos, hz]
  filter_upwards [(near (fun y => P.lift y 0) x).eventually (gt_mem_nhds hm)] with y hy
  rw [metric, sh, step_zero (by price [P.pos]) hy.le, sub_zero, one_smul, zero_smul, add_zero]

lemma right (hz : -2*P.d ≤ P.lift x 0) : P.metric =ᶠ[𝓝 x] pullMetric P.far P.g := by
  have hl := h.lift_reg
  have hm : -2.5*P.d < P.lift x 0 := by price only [P.pos, hz]
  filter_upwards [(near (fun y => P.lift y 0) x).eventually (lt_mem_nhds hm)] with y hy
  rw [metric, sh, step_one (by price [P.pos]) hy.le, sub_self, zero_smul, one_smul, zero_add]

/-- In the overlap, exact agreement holds even locally (within w ≥ 0). -/
lemma near_far (hz : -4*P.d ≤ P.lift x 0) :
    ∀ᶠ y in 𝓝 x, 0 ≤ w y → P.metric y = pullMetric P.far P.g y := by
  rcases le_total (-2*P.d) (P.lift x 0) with hr | hs
  · exact (h.right hr).mono (fun _ h _ => h)
  have hi := h.root.inside (h.root.station_active hs) hz
  filter_upwards [h.lift_reg.eventually (by simp),
    h.lift_reg.continuousAt.eventually hi.eventually_nhds] with y hl hi hw
  have hw' : 0 ≤ w (P.lift y) := hw
  have hp := Port.pre_pos hw'
  have e : pullMetric P.far P.g y = pullMetric P.st P.G y := by
    have hd := hl.differentiableAt (by decide)
    rw [far, st, pullMetric_comp _ (by est) hd, pullMetric_comp _ (by est) hd]
    exact pullMetric_congr .rfl (Port.Inside.agree hi hw')
  rw [metric, e, ← add_smul, sub_add_cancel, one_smul]

lemma far_metric (hz : -4*P.d ≤ P.lift x 0) :
    P.metric x = pullMetric P.far P.g x :=
  (h.near_far hz).self_of_nhds h.pre

lemma good : TemporalAt 2000 P.metric x := by
  have hl := h.lift_reg
  rcases le_total (P.lift x 0) (-4*P.d) with hz | hf
  · exact (h.st_view (hz.trans P.overlap)).good.congr (h.left hz)
  have hg := (h.far_view hf).good
  rcases le_total (-2*P.d) (P.lift x 0) with hz | hs
  · exact hg.congr (h.right hz)
  have hj := (h.st_view hs).good
  apply TemporalAt.of_symm
  · unfold metric sh
    est [hg.smooth, hj.smooth]
  · rw [h.far_metric hf]; exact hg.temporal
  · filter_upwards [hj.metricAt.symm, hg.metricAt.symm] with _ hj hg
    exact (hj.smul _).add (hg.smul _)

private lemma vac_open (hw : 0 < w x) : ric P.metric x = 0 := by
  rcases le_total (P.lift x 0) (-4*P.d) with hz | hf
  · have hs := hz.trans P.overlap
    apply vac_congr (h.left hz)
    apply (h.st_view hs).vac
    refine P.G_vac (h.root.safe (h.root.station_active hs)) (P.q_ge.mp ?_)
    rw [st, Function.comp_apply, P.chart_q h.root.pre]
    exact P.rho_nonneg h.root.pre
  refine vac_congr ?_ ((h.far_view hf).vac (h.root.onEnd hf).vac)
  filter_upwards [h.near_far hf, w_cont.continuousAt.eventually (lt_mem_nhds hw)]
    with _ e h using e h.le

/-- Vacuum up to and including the null side. -/
lemma vac : ric P.metric x = 0 := by
  have hg := (h.good.of_le (show 2 ≤ _ by enat_omega)).metricAt
  have hc := (ric_reg (k := 0) hg.reg hg.det).continuousAt
  have hw := h.pre
  have hp := Port.pre_pos hw
  have hm := near (fun t => pt (x 0) t (Opt.dir x)) (rad x)
  rw [pt_self] at hm
  refine tendsto_nhds_unique ((hc.tendsto.comp hm).mono_left
    (nhdsWithin_le_nhds (s := Ioi (rad x)))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  let y := pt (x 0) r (Opt.dir x)
  have hry : 0 < w y := by
    rw [w, rad_pt (hp.trans hr).le (dir_unit hp)]
    exact sub_pos.mpr ((sub_nonneg.mp hw).trans_lt hr)
  exact (vac_open (show P.Pre y from ⟨h.win, hry.le⟩) hry).symm

end Pre

end Scene

/-! ### Null cylinder -/

/-- Transfer the null side through a view, given a null conormal
pulling back to dr (r the box radius), up to positive scale. -/
lemma View.null {F : X 4 → X 4} {g : GField} {k : ℕ∞} {n : X 4}
    (h : View k F g dtCov x) {a : ℝ} (ha : 0 < a)
    (hn : Lightlike (g (F x)) dtCov ((g (F x)).inv.mv n))
    (he : ∀ v, n ⬝ᵥ fderiv ℝ F x v = a * fderiv ℝ rad x v) :
    Lightlike (pullMetric F g x) dtCov ((pullMetric F g x).inv.mv (gradCov rad x)) := by
  have hc : (jac F x).tp.mv n = a • gradCov rad x := by
    apply dotProduct_eq; intro v
    rw [dotProduct_comm, Mat.dot_tp_mv, jac_mv, he, smul_dotProduct, gradCov_dot, smul_eq_mul]
  apply (h.pull_oriented.lightlike_iff h.isTime).mp
  unfold pullMetric
  rw [lightlike_pull, ← inv_smul_smul₀ ha.ne' (gradCov rad x), ← hc, Mat.mv_smul, Mat.mv_smul,
    Mat.mv_inv_pull_mv _ h.rank]
  exact hn.smul (inv_pos.mpr ha)

namespace Station

variable (S : Station)

@[scoped est] lemma gap_C (hp : 0 < rad x) : CAt 200500 (gap S.m.H) x :=
  (rad_cAt hp).sub (S.null.reg _ trivial hp)

private lemma q_project (hp : 0 < rad x) : S.q (x - gap S.m.H x • radial x) = 0 := by
  have hh : 0 < S.m.H x := by price [S.H_bounds x]
  have hn := dir_unit hp
  have ep : pt (x 0) (S.m.H x) (Opt.dir x) + gap S.m.H x • radial x = x := by
    change _ + _ • X.cons 0 (Opt.dir x) = _
    rw [pt, ← X.cons_smul, ← X.cons_add, mul_zero, add_zero, ← add_smul,
      gap, add_sub_cancel, rad_dir, X.cons_tail]
  rw [← eq_sub_iff_add_eq.mpr ep, S.q_zero, gap, rad_pt hh.le hn, sub_eq_zero]
  calc
    _ = S.m.H (X.cons (x 0) (Opt.dir x)) := S.null.radial _
    _ = _ := by
      rw [S.null.radial (pt (x 0) (S.m.H x) (Opt.dir x))]
      rw [pt_time, tail_pt, ang_smul hh, ang_of_mem hn]

lemma q_null (hq : S.q x = 0) :
    Lightlike (S.G x) dtCov ((S.G x).inv.mv (gradCov S.q x)) := by
  have hg := S.q_zero.mp hq
  have hp := S.rad_pos hq.ge
  have e : gradCov S.q x = fderiv ℝ S.q x (radial x) • gradCov (gap S.m.H) x := by
    have he : (fun y => S.q (y - gap S.m.H y • radial y)) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (continuous_rad.continuousAt.eventually (lt_mem_nhds hp)).mono (fun _ h => S.q_project h)
    apply dotProduct_eq; intro v
    have hd := variation_eq he v
    rw [hg, zero_smul, sub_zero, zero_smul, zero_add, clm_sub, clm_smul, smul_eq_mul] at hd
    rw [smul_dotProduct, gradCov_dot, gradCov_dot, smul_eq_mul, mul_comm]
    exact sub_eq_zero.mp hd
  have hn := S.null.null x trivial hg
  rw [normal, Side.sign, one_smul] at hn
  rw [S.G_outer (S.rad_le (by price) (by price)), e, Mat.mv_smul]
  apply Lightlike.smul _ (S.q_slope hq.ge)
  unfold Model.phys Cyl.phys
  rw [lightlike_smul (Real.exp_pos _), Mat.inv_smul, Mat.smul_mv]
  exact hn.smul (inv_pos.mpr (Real.exp_pos _))

end Station

namespace Scene.Pre

variable {P : Scene} (h : P.Pre x)
include h

lemma d_w (v : X 4) :
    fderiv ℝ w (P.lift x) (fderiv ℝ P.lift x v) = fderiv ℝ rad x v := by
  have hl := h.lift_reg
  have hp := h.root.pos
  have hp' := Port.pre_pos h.pre
  have he : (fun y => w (P.lift y)) =ᶠ[𝓝 x] w := Eventually.of_forall (fun _ => rfl)
  have e := variation_eq he v
  rw [e]
  unfold w
  rw [fderiv_sub_const]

lemma null (hx : rad x = 1) :
    Lightlike (P.metric x) dtCov ((P.metric x).inv.mv (gradCov rad x)) := by
  have hl := h.lift_reg
  have hp := h.root.pos
  have hw := h.root.pre
  rcases le_total (P.lift x 0) (-4*P.d) with hz | hf
  · rw [(h.left hz).self_of_nhds]
    have hs := hz.trans P.overlap
    have hz : w (P.lift x) = 0 := sub_eq_zero.mpr hx
    have hq : P.q (P.st x) = 0 := by
      rw [Scene.st, Function.comp_apply, P.chart_q hw, Port.Rho, hz, zero_mul]
    apply (h.st_view hs).null (P.A_pos _) (P.q_null hq)
    intro v
    rw [gradCov_dot, Scene.st, fderiv_comp _ (by est) (by est), Function.comp_apply,
      ContinuousLinearMap.comp_apply, ← (P.chart_velocity hw _).2.1, P.dRho hp,
      hz, zero_mul, zero_add, h.d_w, mul_comm]
  · rw [h.far_metric hf]
    apply (h.far_view hf).null (n := -Opt.du (P.far x)) zero_lt_one
    · have hg : Opt.Form (P.far x) (P.g (P.far x)) := (h.root.onEnd hf).form
      rw [Mat.mv_neg, hg.raise_du, neg_smul, neg_neg]
      apply (hg.oriented.lightlike_iff (hg.dt_isTime (h.root.onEnd hf).off)).mp
      exact hg.lightlike_L.smul (inv_pos.mpr hg.f_pos)
    · intro v
      rw [neg_dotProduct, Scene.far, fderiv_comp _ (by est) (by est), Function.comp_apply,
        ContinuousLinearMap.comp_apply, w_velocity hp, neg_neg, h.d_w, one_mul]

end Scene.Pre

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

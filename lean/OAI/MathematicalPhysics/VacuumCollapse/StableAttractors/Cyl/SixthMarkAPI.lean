module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthDecay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Rolle -- internal
import Mathlib.LinearAlgebra.Eigenspace.Basic -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus

-- internal

/-!
# Marked ray: Floquet theory, repulsion, uniqueness

In a `MarkDomain` (regular periodic working cylinder) the scaled
Hamiltonian variational equation along a mark has simple real spectrum:
0, two slow exponents, and their three mirrors (b ↦ κ−b). Consequently
we get **uniform repulsion** for the corresponding dynamics on the
bundle of directions. No horizon needed. This is also key to varying
marks.

* Elementary projection and regularity; for the ODE defining a mark see
  `Mark`.
* `Scaled`, `jump`: use exact Hamiltonian flow identities to work in
  the full 6-dimensional phase space (spatial position and momentum),
  retaining the radial direction. `IsMark.orbit` gives the corresponding
  periodic ray.
* Spectrum calculation: the period map has three prescribed eigenvectors
  (radial direction and the marked slow modes). Conformal symplecticity
  supplies mirror eigen-**co**vectors, hence a whole `eigenbasis`.
  See also `IsMark.taut_slow`, `omega_slow` for isotropy.
* Two-sided exponential estimates for the projectivized flow differential:
  use all modes except radial, then `Decay`. See `IsMark.backward`, `forward`.
  Shared proof with `Course` (nearby orbit estimates).
* Uniqueness at a given periodic ray (`IsMark.unique`).
* The sink can't be a repeller, so in station geometry the mark is globally
  unique (`StationOpt.mark_unique`).

The private lemmas here are used as well, e.g. in

* `VariationAPI` (including: simplicity and hence **linear** uniqueness,
  giving the Fredholm obstruction and solvability needed for variation),
* `PoleTransfer`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Set Filter Topology Real

variable {g : GField} {m n : Mark} {L : ℝ}

public theorem Rates.ext {v w : Rates} (h : v.κ = w.κ) (b : v.b = w.b) (s : v.ω = w.ω) :
    v = w := /-impl-/ by
  funext i
  fin_cases i
  · exact h
  · exact congrFun b 0
  · exact congrFun b 1
  · exact s

public theorem Mark.ext (h : m.v = n.v) (z : m.z = n.z) (s : m.slow = n.slow)
    (a : m.angle = n.angle) : m = n := /-impl-/ by
  have ha : m.a = n.a := funext fun t =>
    Prod.ext (congrFun z t)
      (Prod.ext (funext fun i => congrFun (congrFun s i) t) (congrFun a t))
  cases m; cases n
  exact Mark.mk.injEq .. |>.mpr ⟨h, ha⟩

public theorem focus_rad {x : X 4} (hx : ‖X.tail x - focus‖ < 0.01) :
    rad x ∈ Ioo 0.2 0.3 := /-impl-/ by
  obtain ⟨lo, hi⟩ := abs_le.mp (rad_sub_focus x)
  constructor <;> linarith only [lo, hi, hx]

-- begin internal

theorem field_congr {f : GField} {t : ℝ} {a : Squad}
    (he : g =ᶠ[𝓝 (event t a.1)] f) (v : Rates) :
    Squad.field g v t a = Squad.field f v t a := by
  have hc : ContinuousAt (event t) a.1 :=
    (event_reg t a.1).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have HH : H g 0 t =ᶠ[𝓝 a.1] H f 0 t := by
    filter_upwards [hc.eventually he] with z hz
    rw [H, H, hz]
  have hr : rhs g 0 t =ᶠ[𝓝 a.1] rhs f 0 t := by
    filter_upwards [HH.eventuallyEq_nhds] with z hz
    simp only [rhs, hamil, pd, hz.fderiv_eq]
  have hd : drive g v.κ t =ᶠ[𝓝 a.1] drive f v.κ t := by
    filter_upwards [hr] with z hz
    rw [drive, drive, hz]
  have hs : spin g t a.1 = spin f t a.1 := by
    have U : christ g (event t a.1) = christ f (event t a.1) := by
      funext i j k
      simp only [christ, pd, he.fderiv_eq, he.self_of_nhds]
    simp only [spin, hr.self_of_nhds, U, he.self_of_nhds]
  rw [Squad.field, Squad.field, hd.self_of_nhds, hd.fderiv_eq, hs]

theorem sol_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {f : ℝ → E} (F : ℝ × E → E)
    (h : ∀ t, HasDerivAt f (F (t, f t)) t)
    (reg : ∀ t, CAt k F (t, f t)) :
    ContDiff ℝ ↑(k+1) f := by
  have hd : Differentiable ℝ f := fun t => (h t).differentiableAt
  rw [contDiff_iff_forall_nat_le]
  intro m le
  induction m with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact hd.continuous
  | succ m ih =>
    have le' : (m : ℕ∞) ≤ k := by
      rwa [Nat.cast_succ, ENat.add_le_add_iff_right (by decide)] at le
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hd, fun he => ((WithTop.coe_ne_top) he).elim, ?_⟩
    have eq : deriv f = fun t => F (t, f t) := funext fun t => (h t).deriv
    rw [eq, contDiff_iff_contDiffAt]
    have hf := ih ((Nat.cast_le.mpr (Nat.le_succ m)).trans le)
    exact fun t => ((reg t).lower le').comp t (contDiffAt_id.prodMk hf.contDiffAt)

-- end internal

namespace IsMark
open Extensions

variable (h : IsMark g L m)
include h

public theorem periodic_z : Function.Periodic m.z L := /-impl-/
  fun t => congrArg Prod.fst (h.periodic t)

public theorem periodic_slow (i : Fin 2) : Function.Periodic (m.slow i) L := /-impl-/
  fun t => congrArg (fun v : Squad => v.2.1 i) (h.periodic t)

public theorem periodic_angle : Function.Periodic m.angle L := /-impl-/
  fun t => congrArg (fun v : Squad => v.2.2) (h.periodic t)

public theorem deriv_z (t : ℝ) :
    HasDerivAt m.z (drive g m.v.κ t (m.z t)) t := /-impl-/
  (h.deriv t).fst_val

public theorem deriv_slow (i : Fin 2) (t : ℝ) :
    HasDerivAt (m.slow i)
      (fderiv ℝ (drive g m.v.κ t) (m.z t) (m.slow i t) -
        m.v.b i • m.slow i t) t := /-impl-/ by
  have hi := hasDerivAt_pi.mp (h.deriv t).snd_val.fst_val i
  exact hi

public theorem deriv_angle (t : ℝ) :
    HasDerivAt m.angle (spin g t (m.z t) - m.v.ω) t := /-impl-/ by
  have e := (h.deriv t).snd_val.snd_val
  exact e

public theorem continuous : Continuous m.a := /-impl-/
  continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt

public theorem ne (t : ℝ) : (m.z t).2 ≠ 0 := /-impl-/
  fun e => (h.neg t).ne (congrFun e 0)

public theorem slow_pos (i : Fin 2) (t : ℝ) : 0 < (m.slow i t).1 i.succ := /-impl-/ by
  obtain ⟨j, hj⟩ := exists_ne i
  have p := lt_of_le_of_lt (abs_nonneg _) (h.slope i j hj t)
  exact pos_of_mul_pos_right p (by norm_num)

public theorem clearance (t : ℝ) : rad (m.x t) ∈ Ioo 0.2 0.3 := /-impl-/
  focus_rad (h.focused t)

public theorem mem (t : ℝ) : m.x t ∈ tube 0.3 := /-impl-/
  (h.clearance t).2.le

public theorem congr {f : GField} (he : EqOn g f (tube 0.3)) : IsMark f L m := /-impl-/ by
  refine { h with deriv := fun t => ?_ }
  have eq : g =ᶠ[𝓝 (m.x t)] f := by
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds (h.clearance t).2)] with x hx using he (show rad x ≤ _ from hx.le)
  rw [← field_congr eq]
  exact h.deriv t

/-- ODE regularity (the RHS uses two derivatives). -/
public theorem smooth {k : ℕ∞}
    (good : ∀ t, TemporalAt (k+2) g (m.x t)) :
    ContDiff ℝ ((k+1 : ℕ∞) : WithTop ℕ∞) m.a := /-impl-/ by
  apply sol_smooth (Function.uncurry (Squad.field g m.v)) h.deriv
  intro t
  have hc : CAt k (fun p : ℝ × Squad => (p.1, m.v, p.2)) (t, m.a t) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact (Squad.field_cAt (a := m.a t) (good t).smooth
    (good t).temporal (h.neg t).ne m.v).chain
      (x := (t, m.a t)) (f := fun p : ℝ × Squad => (p.1, m.v, p.2)) hc

public theorem smooth_z {k : ℕ∞}
    (good : ∀ t, TemporalAt (k+1) g (m.x t)) :
    ContDiff ℝ ((k+1 : ℕ∞) : WithTop ℕ∞) m.z := /-impl-/
  sol_smooth _ h.deriv_z fun t =>
    drive_cAt (good t).smooth (good t).temporal (h.ne t) _

end IsMark

-- begin internal

/-! ### The scaled variational equation -/

/-- Regular periodic integral curve of `drive` (not yet assuming a mark). -/
structure Scaled (g : GField) (L κ : ℝ) (z : ℝ → Phase 3) : Prop where
  good : ∀ t, Ray.Good g 0 t (z t)
  deriv : ∀ t, HasDerivAt z (drive g κ t (z t)) t
  periodic : Function.Periodic z L

theorem dil_rhs_der {v : ℝ → Phase 3} {t : ℝ}
    (dv : HasDerivAt v (rhs g 0 t (v t)) t) {b : ℝ → ℝ} {κ : ℝ}
    (db : HasDerivAt b (κ * b t) t) (bp : 0 < b t) :
    HasDerivAt (fun s => dil (b s) (v s))
      (drive g κ t (dil (b t) (v t))) t := by
  rw [drive_dil _ _ _ _ bp, drive_eq_rhs]
  exact deriv_dil_path dv db

theorem exponent_der (κ a t : ℝ) :
    HasDerivAt (fun s => exp (κ*(s-a))) (κ * exp (κ*(t-a))) t := by
  simpa only [mul_one, mul_comm _ κ] using
    (((hasDerivAt_id' t).sub_const a).const_mul κ).exp

theorem exponent_scale_der (c κ a t : ℝ) :
    HasDerivAt (fun s => c * exp (κ*(s-a))) (κ * (c * exp (κ*(t-a)))) t := by
  rw [mul_left_comm]
  exact (exponent_der κ a t).const_mul c

/-- Linear evolution: Hamiltonian flow differential followed by
an exponential dilation. -/
def jump (g : GField) (κ : ℝ) (z : ℝ → Phase 3) (a t : ℝ) :
    Phase 3 →L[ℝ] Phase 3 :=
  (dilMap (exp (κ*(t-a)))).comp (fderiv ℝ (flow g 0 a t) (z a))

theorem jump_self (g : GField) (κ : ℝ) (z : ℝ → Phase 3) (a : ℝ) (w : Phase 3) :
    jump g κ z a a w = w := by
  rw [jump, sub_self, mul_zero, exp_zero, show flow g 0 a a = id from funext fun _ => flow_self,
    fderiv_id, ContinuousLinearMap.comp_id, dilMap_eq, dil_one]

theorem drive_diff_eq (κ : ℝ) {t : ℝ} {x : Phase 3} (h : Ray.Good g 0 t x)
    (w : Phase 3) :
    fderiv ℝ (drive g κ t) x w =
      fderiv ℝ (rhs g 0 t) x w + κ • radialMap w := by
  have eq : drive g κ t = fun v => rhs g 0 t v + (κ • radialMap) v :=
    funext (drive_eq_rhs g κ t)
  have d : DifferentiableAt ℝ (rhs g 0 t) x := h.reg_rhs.right.diff1
  rw [eq, (d.hasFDerivAt.fun_add (κ • radialMap).hasFDerivAt).fderiv]
  rfl

namespace Scaled

variable {κ : ℝ} {z : ℝ → Phase 3} (S : Scaled g L κ z)
include S

theorem sol (a : ℝ) :
    Sol g 0 (fun t => dil (exp (-κ*(t-a))) (z t)) univ := by
  refine ⟨fun t _ => (S.good t).to_dil (exp_pos _), ?_⟩
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  have h := deriv_dil_path (S.deriv t) (exponent_der (-κ) a t)
  rw [drive_eq_rhs, neg_smul, add_neg_cancel_right] at h
  rw [rhs_dil _ (exp_pos _)]
  exact h

theorem flows (a t) : Flows g 0 a t (z a) := by
  have h := ((S.sol a).mono (subset_univ (uIcc a t))).flows
  rwa [sub_self, mul_zero, exp_zero, dil_one] at h

theorem arrived (a t) : dil (exp (κ*(t-a))) (flow g 0 a t (z a)) = z t := by
  have h := ((S.sol a).mono (subset_univ (uIcc a t))).flow_eq
  rw [sub_self, mul_zero, exp_zero, dil_one] at h
  rw [h, ← dil_mul, ← exp_add, neg_mul, add_neg_cancel, exp_zero, dil_one]

theorem ne (t) : (z t).2 ≠ 0 :=
  (good_null.mp (S.good t)).2

/-- This gives precisely the linearized ODE of `drive`. -/
theorem jump_deriv (a t) (w : Phase 3) :
    HasDerivAt (fun u => jump g κ z a u w)
      (fderiv ℝ (drive g κ t) (z t) (jump g κ z a t w)) t := by
  have f := S.flows a t
  conv => arg 2; rw [← S.arrived a t, jump, ContinuousLinearMap.comp_apply,
    dilMap_eq, fderiv_drive_dil (exp_pos _), drive_diff_eq _ f.good]
  exact deriv_dil_path (f.deriv_fderiv_apply w) (exponent_der κ a t)

theorem continuous : Continuous z :=
  continuous_iff_continuousAt.mpr fun t => (S.deriv t).continuousAt

theorem jump_sol {v : ℝ → Phase 3}
    (hv : ∀ t, HasDerivAt v (fderiv ℝ (drive g κ t) (z t) (v t)) t)
    (a t) : jump g κ z a t (v a) = v t := by
  let A t := fderiv ℝ (drive g κ t) (z t)
  have hc : Ode.Coeff A a t := by
    intro u _
    obtain ⟨ht, hp⟩ := good_null.mp (S.good u)
    exact (drive_cAt (k := 1) ht.smooth ht.temporal hp κ).fderiv
      (contDiff_zero.mpr S.continuous).contDiffAt (by rw [zero_add]; exact le_rfl)
  calc
    _ = Ode.prop A a t (jump g κ z a a (v a)) :=
      hc.eq_prop_apply (f := fun u => jump g κ z a u (v a)) fun u _ =>
        (S.jump_deriv a u _).hasDerivWithinAt
    _ = v t := by
      rw [jump_self]
      exact (hc.eq_prop_apply fun u _ => (hv u).hasDerivWithinAt).symm

theorem jump_trans (a b t) (w) :
    jump g κ z b t (jump g κ z a b w) = jump g κ z a t w :=
  S.jump_sol (v := fun u => jump g κ z a u w) (fun u => S.jump_deriv a u w) b t

theorem jump_periodic (p : Periodic g L) (a t) :
    jump g κ z (a+L) (t+L) = jump g κ z a t := by
  rw [jump, jump, p.flow, S.periodic a, add_sub_add_right_eq_sub]

theorem jump_radial (a t) :
    jump g κ z a t (radialMap (z a)) = radialMap (z t) := by
  rw [jump, ContinuousLinearMap.comp_apply, radialMap_eq, (S.flows a t).radial,
    ← S.arrived a t]
  rfl

/-- Identify a solution after removing an exponential. -/
theorem jump_floquet {v : ℝ → Phase 3} {b : ℝ}
    (hv : ∀ t, HasDerivAt v (fderiv ℝ (drive g κ t) (z t) (v t) - b • v t) t)
    (a t) : jump g κ z a t (v a) = exp (b*(t-a)) • v t := by
  let f s := exp (b*(s-a)) • v s
  have eq : v a = f a := by simp only [f, sub_self, mul_zero, exp_zero, one_smul]
  rw [eq]
  apply S.jump_sol
  intro s
  dsimp only [f]
  rw [map_smul]
  simpa only [smul_sub, smul_smul, mul_comm b (exp _), sub_add_cancel] using!
    (exponent_der b a s).smul (hv s)

/-- The corresponding construction from an eigenvector. -/
theorem reduced (p : Periodic g L) {a b : ℝ} {w}
    (he : jump g κ z a (a+L) w = exp (b*L) • w) (c : ℝ) :
    let y t := (c * exp (-b*(t-a))) • jump g κ z a t w
    Function.Periodic y L ∧
      ∀ t, HasDerivAt y (fderiv ℝ (drive g κ t) (z t) (y t) - b • y t) t := by
  dsimp only
  constructor
  · intro t
    dsimp only
    rw [← S.jump_trans a (a+L), he, S.jump_periodic p, map_smul,
      smul_smul, mul_assoc, ← exp_add, add_sub_right_comm, mul_add, neg_mul b L,
      neg_add_cancel_right]
  · intro t
    have d := (exponent_scale_der c (-b) a t).smul (S.jump_deriv a t w)
    rw [map_smul, sub_eq_add_neg, ← neg_smul, smul_smul]
    exact d

theorem jump_omega (a t) (v w) :
    omega (jump g κ z a t v) (jump g κ z a t w) = exp (κ*(t-a)) * omega v w := by
  rw [jump, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    dilMap_eq, omega_dil, (S.flows a t).symplectic v w]

/-- Project `jump` to direction dynamics. -/
theorem ddflow (a t) (w) :
    fderiv ℝ (Ray.dflow g a t) (z a) w =
      fderiv ℝ dir (z t) (jump g κ z a t w) := by
  rw [(S.flows a t).ddflow, ← S.arrived a t, jump,
    ContinuousLinearMap.comp_apply, dilMap_eq, fderiv_dir_dil (exp_pos _)]

theorem ddflow_dir (a t) :
    fderiv ℝ (Ray.dflow g a t) (dir (z a)) =
      (fderiv ℝ (Ray.dflow g a t) (z a)).comp (dilMap (freq (z a))) := by
  refine ContinuousLinearMap.ext fun w => ?_
  have F := S.flows a t
  have j := fderiv_dir_dil F.freq_start (dir (z a)) w
  rw [dil_dir] at j
  rw [ContinuousLinearMap.comp_apply, dilMap_eq, ← F.ddflow_dir, j]
  simpa only [dir_dir] using (F.to_dir.ddflow_dir w).symm

end Scaled

/-! ### Spectrum of the period map -/

/-- Low eigenvector labels: radial (`none`) and slow modes (`some i`). -/
abbrev Low := Option (Fin 2)
abbrev Label := Low ⊕ Low

def Rates.low (v : Rates) : Low → ℝ
  | none => 0
  | some i => v.b i

def Rates.power (v : Rates) : Label → ℝ
  | .inl i => v.low i
  | .inr i => v.κ - v.low i

def Mark.front (m : Mark) (t : ℝ) : Low → Phase 3
  | none => radialMap (m.z t)
  | some i => m.slow i t

theorem rate_inj {a b x : ℝ} (pos : 0 < L) (ne : x ≠ 0)
    (h : exp (a*L) * x = exp (b*L) * x) : a = b :=
  mul_right_cancel₀ pos.ne' (exp_injective (mul_right_cancel₀ ne h))

namespace Rates.Ordered

variable {v : Rates} (h : v.Ordered)
include h

theorem range (i : Fin 2) : v.b 0 ≤ v.b i ∧ v.b i < v.κ / 2 := by
  fin_cases i
  · exact ⟨le_rfl, h.lt.trans h.half⟩
  · exact ⟨h.lt.le, h.half⟩

theorem bottom (i : Fin 2) : 0 < v.b i :=
  h.pos.trans_le (h.range i).1

theorem b_strict : StrictMono v.b := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  exact h.lt

theorem low_range : ∀ i, 0 ≤ v.low i ∧ v.low i < v.κ / 2
  | none => ⟨le_rfl, h.pos.trans (h.range 0).2⟩
  | some i => ⟨(h.bottom i).le, (h.range i).2⟩

theorem low_inj : Function.Injective v.low := by
  rintro (_ | i) (_ | j) e
  · rfl
  · exact ((h.bottom j).ne e).elim
  · exact ((h.bottom i).ne e.symm).elim
  · exact congrArg some (h.b_strict.injective e)

theorem mirror_high (i) : v.κ/2 < v.power (.inr i) := by
  rw [Rates.power, lt_sub_comm, sub_half]
  exact (h.low_range i).2

theorem gap (i j) : v.power (.inl i) < v.power (.inr j) :=
  (h.low_range i).2.trans (h.mirror_high j)

theorem power_inj : Function.Injective v.power := by
  rintro (i | i) (j | j) e
  · exact congrArg _ (h.low_inj e)
  · exact ((h.gap _ _).ne e).elim
  · exact ((h.gap _ _).ne e.symm).elim
  · exact congrArg _ (h.low_inj (sub_right_inj.mp e))

theorem power_lo : ∀ i, i ≠ .inl none → v.b 0 ≤ v.power i
  | .inl none, ne => (ne rfl).elim
  | .inl (some i), _ => (h.range i).1
  | .inr i, _ => (h.gap (some 0) i).le

theorem power_hi (i) : v.power i ≤ v.κ := by
  rcases i with i | i
  · have hi := h.gap i none
    rw [Rates.power, Rates.power, Rates.low, sub_zero] at hi
    exact hi.le
  · exact sub_le_self _ (h.low_range _).1

end Rates.Ordered

-- end internal

namespace IsMark

variable (h : IsMark g L m) (dom : MarkDomain g L)
include h dom

-- begin internal

theorem scaled : Scaled g L m.v.κ m.z :=
  ⟨fun t => good_null.mpr
    ⟨(dom.good _ (h.mem t)).of_le (by decide), h.ne t⟩,
    h.deriv_z, h.periodic_z⟩

-- end internal

/-- Unscale to get a periodic ray of exponent κ. -/
public theorem orbit : IsOrbit g L m.orbit := /-impl-/ by
  constructor
  · have s := (h.scaled dom).sol 0
    simp only [sub_zero] at s
    exact s
  · intro t
    dsimp only [Mark.orbit, Mark.ray]
    rw [h.periodic_z t, ← dil_mul, ← exp_add, mul_add,
      add_comm (-m.v.κ * L)]

-- begin internal

omit dom in
theorem front_ne (t) : ∀ i, m.front t i ≠ 0
  | none => fun e => h.ne t (congrArg Prod.snd e)
  | some i => fun e => (h.slow_pos i t).ne' (congrFun (congrArg Prod.fst e) i.succ)

theorem move_slow (a t) (i) :
    jump g m.v.κ m.z a t (m.slow i a) = exp (m.v.b i * (t-a)) • m.slow i t :=
  (h.scaled dom).jump_floquet (h.deriv_slow i) a t

theorem jump_front (t) (i) :
    jump g m.v.κ m.z t (t+L) (m.front t i) =
      exp (m.v.low i * L) • m.front t i := by
  rcases i with _ | i
  · rw [Mark.front, Rates.low, zero_mul, exp_zero, one_smul,
      (h.scaled dom).jump_radial, h.periodic_z t]
  · rw [Mark.front, Rates.low, h.move_slow dom, h.periodic_slow i t, add_sub_cancel_left]

/-- Front vectors also define nonzero eigen-*covectors* with mirror
exponents. -/
theorem mirror_omega (t) (i) (w) :
    omega (jump g m.v.κ m.z t (t+L) w) (m.front t i) =
      exp (m.v.power (.inr i) * L) * omega w (m.front t i) := by
  apply mul_left_cancel₀ (exp_pos (m.v.low i * L)).ne'
  rw [← omega_smul_R, ← h.jump_front dom, (h.scaled dom).jump_omega,
    ← mul_assoc, ← exp_add, ← add_mul, Rates.power, add_sub_cancel, add_sub_cancel_left]

theorem isotropic (t) (i j) : omega (m.front t i) (m.front t j) = 0 := by
  by_contra hn
  have e := h.mirror_omega dom t j (m.front t i)
  rw [h.jump_front dom, omega_smul_L] at e
  exact (h.ordered.gap i j).ne (rate_inj dom.pos hn e)

-- end internal

/-- Propagation of slow modes along a marked orbit. -/
public theorem slow_arrive (t u : ℝ) :
    let d := exp (m.v.κ * (u-t))
    Flows g 0 t u (m.z t) ∧
    dil d (flow g 0 t u (m.z t)) = m.z u ∧
    ∀ i, dil d (fderiv ℝ (flow g 0 t u) (m.z t) (m.slow i t)) =
      exp (m.v.b i * (u-t)) • m.slow i u := /-impl-/
  ⟨(h.scaled dom).flows _ _, (h.scaled dom).arrived _ _, h.move_slow dom t u⟩

public theorem taut_slow (t : ℝ) (i : Fin 2) :
    taut (m.z t) (m.slow i t) = 0 := /-impl-/ by
  rw [← omega_radial]
  exact h.isotropic dom t none (some i)

public theorem omega_slow (t : ℝ) (i j : Fin 2) :
    omega (m.slow i t) (m.slow j t) = 0 := /-impl-/
  h.isotropic dom t (some i) (some j)

-- begin internal

/-- The mirror multiplier occurs: jump minus this multiplier times Id
is annihilated by the corresponding mirror covector. -/
theorem mirror_vector (t) (i) :
    ∃ w, w ≠ 0 ∧ jump g m.v.κ m.z t (t+L) w =
      exp (m.v.power (.inr i) * L) • w := by
  by_contra! hf
  let f := (jump g m.v.κ m.z t (t+L)).toLinearMap -
    exp (m.v.power (.inr i) * L) • LinearMap.id
  have surj : Function.Surjective f := by
    apply LinearMap.injective_iff_surjective.mp
    refine (injective_iff_map_eq_zero f).mpr ?_
    exact fun w hw => by_contra fun hn => hf w hn (sub_eq_zero.mp hw)
  apply h.front_ne t i
  refine omega_ext fun x => ?_
  rw [omega_zero_R]
  obtain ⟨w, rfl⟩ := surj x
  dsimp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe]
  rw [omega_sub_L, h.mirror_omega dom, omega_smul_L, sub_self]

/-- The low and mirror multipliers are all distinct, giving a basis. -/
theorem eigenbasis (t) :
    ∃ b : Module.Basis Label ℝ (Phase 3),
      (∀ i, jump g m.v.κ m.z t (t+L) (b i) =
        exp (m.v.power i * L) • b i) ∧
      (∀ i, b (.inl i) = m.front t i) := by
  choose W hn hW using h.mirror_vector dom t
  let v : Label → Phase 3 := Sum.elim (m.front t) W
  let μ i := exp (m.v.power i * L)
  have hμ : Function.Injective μ :=
    fun _ _ he => h.ordered.power_inj (mul_right_cancel₀ dom.pos.ne' (exp_injective he))
  have ne : ∀ i, v i ≠ 0
    | .inl i => h.front_ne t i
    | .inr i => hn i
  have eq : ∀ i, jump g m.v.κ m.z t (t+L) (v i) = μ i • v i
    | .inl i => h.jump_front dom t i
    | .inr i => hW i
  have hi := Module.End.eigenvectors_linearIndependent'
    (jump g m.v.κ m.z t (t+L)).toLinearMap μ hμ v fun i =>
      ⟨Module.End.mem_eigenspace_iff.mpr (eq i), ne i⟩
  have hc : Fintype.card Label = Module.finrank ℝ (Phase 3) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    decide
  refine ⟨Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank hc).ge,
    fun i => ?_, fun i => ?_⟩
  · rw [Module.Basis.mk_apply]; exact eq i
  · rw [Module.Basis.mk_apply]; rfl

omit h dom in
theorem diagonal_coord (B : Module.Basis Label ℝ (Phase 3))
    {T : Phase 3 →L[ℝ] Phase 3} {μ : Label → ℝ}
    (he : ∀ i, T (B i) = μ i • B i) (w : Phase 3) (i : Label) :
    B.coord i (T w) = μ i * B.coord i w := by
  have h : (B.coord i).comp T.toLinearMap = μ i • B.coord i := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, he, map_smul,
      LinearMap.smul_apply, B.coord_apply, B.repr_self_apply]
    split
    · subst j; rfl
    · rw [smul_zero, smul_zero]
  exact LinearMap.congr_fun h w

/-- Simplicity, including absence of generalized eigenvectors. -/
theorem simple {t c : ℝ} {w : Phase 3} (i)
    (he : jump g m.v.κ m.z t (t+L) w =
      exp (m.v.low i * L) • w + c • m.front t i) :
    c = 0 ∧ ∃ r : ℝ, w = r • m.front t i := by
  obtain ⟨B, eig, front⟩ := h.eigenbasis dom t
  have van : c = 0 := by
    have e := diagonal_coord B eig w (.inl i)
    rw [he, ← front, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Rates.power, add_eq_left, B.coord_apply, B.repr_self_apply, ite_eq_left rfl, mul_one] at e
    exact e
  rw [van, zero_smul, add_zero] at he
  rw [← front]
  refine ⟨van, B.coord (.inl i) w, B.ext_elem (fun j => ?_)⟩
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, B.repr_self_apply]
  split
  · subst j; rw [mul_one, B.coord_apply]
  · rename_i ne
    rw [mul_zero, ← B.coord_apply]
    by_contra hn
    have e := diagonal_coord B eig w j
    rw [he, map_smul, smul_eq_mul] at e
    exact ne (h.ordered.power_inj (rate_inj dom.pos hn e))

theorem spectrum {t b : ℝ} {w : Phase 3} (hw : w ≠ 0)
    (he : jump g m.v.κ m.z t (t+L) w = exp (b * L) • w) :
    ∃ i, b = m.v.power i := by
  obtain ⟨B, eig, _⟩ := h.eigenbasis dom t
  obtain ⟨i, hi⟩ : ∃ i, B.coord i w ≠ 0 := by
    by_contra! hn
    exact hw (B.ext_elem fun i => by rw [map_zero]; exact hn i)
  have e := diagonal_coord B eig w i
  rw [he, map_smul, smul_eq_mul] at e
  exact ⟨i, rate_inj dom.pos hi e⟩

-- end internal

end IsMark

/-! ### Uniform derivative estimates -/

-- begin internal

theorem flow_jac_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E → E) {a b : ℝ} {x : E}
    (h : CAt 1 (fun p : ℝ × ℝ × E => f p.1 p.2.1 p.2.2) (a, b, x)) :
    ContinuousAt (fun p : ℝ × ℝ × E =>
      fderiv ℝ (f p.1 p.2.1) p.2.2) (a, b, x) := by
  refine (ContDiffAt.fderiv (m := 0) (n := 1) ?_ (contDiffAt_snd.snd) (by decide)).continuousAt
  exact h.comp ((a, b, x), x)
    (f := fun p : (ℝ × ℝ × E) × E => (p.1.1, p.1.2.1, p.2))
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))

/-- Norm of the direction-flow differential along a periodic ray. -/
def expansion (g : GField) (P : Orbit) (a b : ℝ) :=
  ‖fderiv ℝ (dflow g a b) (dir (P.p a))‖

/-- Comparison on fixed windows about arbitrary echoes. -/
def TracksExpansion (g : GField) (L : ℝ) (P : Orbit) (G : ℋ GField) (N : ℋ Orbit) : Prop :=
  ∀ {a b : ℋ ℝ} {k : ℋ ℤ} {x y}, Cv (a-k*L) x → Cv (b-k*L) y →
    Cv (expansion G N a b) (expansion g P x y)

theorem IsOrbit.tracks_self {P : Orbit} (o : IsOrbit g L P) (per : Periodic g L) :
    TracksExpansion g L P g P := by
  have periodic t u : expansion g P (t+L) (u+L) = expansion g P t u := by
    unfold expansion
    have h : dir (P.p (t+L)) = dir (P.p t) := o.periodic t
    rw [h, per.dflow]
  intro a b k x y hx hy
  have dirCv : Cv (dir (P.p (a-k*L))) (dir (P.p x)) :=
    (hx.post (continuousOn_univ.mp o.sol.continuousOn).continuousAt).post
      (diff_dir (Ray.freq_pos.mp (o.freq_pos x))).continuousAt
  have xyz : Cv ((a-k*L), (b-k*L), dir (P.p (a-k*L))) (x, y, dir (P.p x)) :=
    hx.prodMk_nhds (hy.prodMk_nhds dirCv)
  have cv : Cv (expansion g P (a-k*L) (b-k*L)) (expansion g P x y) :=
    xyz.post (flow_jac_continuous (Ray.dflow g) (o.flows x y).to_dir.dreg).norm
  exact cv.congr_ev (.all (periodic_sub_z periodic a b k))

theorem expansion_subtests {P : Orbit} (o : IsOrbit g L P) (σ : ℝ) :
    Subtests σ (fun _ _ (_ : Unit) => True) (fun _ _ => id) (fun a b _ => expansion g P a b) := by
  refine ⟨fun _ => rfl, fun _ _ _ => ⟨trivial, rfl⟩,
    fun _ _ _ _ _ => norm_nonneg _, fun a b c _ _ _ _ => ?_⟩
  let j a b := fderiv ℝ (dflow g a b)
  have q : j a c (dir (P.p a)) =
      (j b c (dir (P.p b))).comp (j a b (dir (P.p a))) := by
    rw [← o.dflow a b]
    exact ContinuousLinearMap.ext (fun x =>
      ((o.flows a b).to_dir.ddflow_trans (by rw [o.dflow]; exact (o.flows b c).to_dir) x).symm)
  change ‖j a c _‖ ≤ _ * _
  rw [q, mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le ..

-- end internal

namespace IsMark

variable (h : IsMark g L m) (dom : MarkDomain g L)
include h dom

-- begin internal

omit h dom in
theorem on_basis {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (B : Module.Basis I ℝ E) {T : ℕ → E →L[ℝ] F}
    (h : ∀ i, Tendsto (fun n => T n (B i)) atTop (𝓝 0)) :
    Tendsto T atTop (𝓝 0) := by
  let e : (E →L[ℝ] F) ≃ₗ[ℝ] (I → F) :=
    ((B.constr ℝ).trans LinearMap.toContinuousLinearMap).symm
  exact e.toContinuousLinearEquiv.toHomeomorph.isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr h)

theorem jump_many {t b : ℝ} {w}
    (he : jump g m.v.κ m.z t (t+L) w = exp (b*L) • w)
    {d : ℝ} (hd : ∃ k : ℤ, d = k • L) :
    jump g m.v.κ m.z t (t+d) w = exp (b*d) • w := by
  have mode := (h.scaled dom).reduced dom.periodic he 1
  obtain ⟨k, rfl⟩ := hd
  have e := mode.1.zsmul k t
  rw [one_mul, one_mul, sub_self, mul_zero, add_sub_cancel_left, jump_self, exp_zero, one_smul,
    neg_mul, exp_neg, inv_smul_eq_iff₀ (exp_ne_zero _)] at e
  exact e

omit h dom in
theorem step_multiple (s : Side) (L : ℝ) (n : ℕ) :
    ∃ k : ℤ, s.sign * (n*L) = k • L := by
  cases s
  · exact ⟨-n, by rw [neg_smul, zsmul_eq_mul, Int.cast_natCast, Side.sign, neg_one_mul]⟩
  · exact ⟨n, by rw [zsmul_eq_mul, Int.cast_natCast, Side.sign, one_mul]⟩

/-- On multiples of the period, after dividing out a strict upper
exponential rate, the direction-flow differential tends to zero:
check on an eigenbasis, where it kills the radial direction. -/
theorem contract_iterates (s : Side) {u : ℝ}
    (hu : ∀ i, i ≠ .inl none → m.v.power i * s.sign < u) (t : ℝ) :
    Tendsto (fun n : ℕ => exp (-u*(n*L)) •
      fderiv ℝ (dflow g t (t + s.sign*(n*L))) (m.z t)) atTop (𝓝 0) := by
  have S := h.scaled dom
  obtain ⟨B, eig, fr⟩ := h.eigenbasis dom t
  apply on_basis B
  intro i
  simp only [smul_apply]
  by_cases he : i = .inl none
  · subst i
    simp only [fr, Mark.front, radialMap_eq, (S.flows _ _).dradial, smul_zero]
    exact tendsto_const_nhds

  have lim : Tendsto (fun n : ℕ =>
      exp ((m.v.power i * s.sign - u)*(n*L)) • fderiv ℝ dir (m.z t) (B i)) atTop (𝓝 0) := by
    rw [← zero_smul ℝ (fderiv ℝ dir (m.z t) (B i))]
    exact ((decay_exp (sub_neg.mpr (hu i he))).comp (tendsto_multiples dom.pos)).smul_const _
  apply lim.congr
  intro n
  have mult := step_multiple s L n
  have p : m.z (t+s.sign*(n*L)) = m.z t := by
    obtain ⟨k, hk⟩ := mult
    rw [hk, h.periodic_z.zsmul k t]
  rw [S.ddflow, p, h.jump_many dom (eig i) mult]
  rw [map_smul, smul_smul, ← exp_add, ← mul_assoc _ s.sign, ← add_mul,
    add_comm (-u), sub_eq_add_neg]

/-- Find an improving step (now also normalizing the input phase). -/
theorem contract_step (s : Side) {u : ℝ}
    (hu : ∀ i, i ≠ .inl none → m.v.power i * s.sign < u) (t : ℝ) :
    ∃ x, 0 < s.sign*x ∧ expansion g m.orbit t (t+x) < exp (u * (s.sign*x)) := by
  let D := dilMap (freq (m.z t))
  have lim := (h.contract_iterates dom s hu t).norm.mul_const ‖D‖
  rw [norm_zero, zero_mul] at lim
  obtain ⟨n, hn, ht⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨s.sign * (n*L), ?_⟩
  rw [Side.sign_cancel]
  refine ⟨mul_pos (Nat.cast_pos.mpr hn) dom.pos, ?_⟩
  dsimp only [expansion, Mark.orbit, Mark.ray]
  rw [dir_dil (exp_pos _), ← div_lt_one (exp_pos _), div_eq_mul_inv, ← exp_neg, ← neg_mul]
  apply lt_of_le_of_lt _ ht
  rw [(h.scaled dom).ddflow_dir, norm_smul, Real.norm_of_nonneg (exp_pos _).le,
    mul_assoc, mul_comm _ (exp _)]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (exp_pos _).le

/-- Uniform expansion estimates for orbits modeled on the mark. -/
theorem growth {G : ℋ GField} {L' : ℋ ℝ} {N : ℋ Orbit} (orb : Ev (IsOrbit G L' N))
    (tr : TracksExpansion g L m.orbit G N) :
    (∀ {u}, -m.v.b 0 < u → ∃ B, Ev (∀ a b, a ≤ b → expansion G N b a ≤ B * exp (u*(b-a)))) ∧
    (∀ {u}, m.v.κ < u → ∃ B, Ev (∀ a b, a ≤ b → expansion G N a b ≤ B * exp (u*(b-a)))) := by
  have estimate (s : Side) (u : ℝ) (hu : ∀ i, i ≠ .inl none → m.v.power i * s.sign < u) :
      ∃ B, Ev (∀ a b, 0 ≤ s.sign*(b-a) → expansion G N a b ≤ B * exp (u*(s.sign*(b-a)))) := by
    obtain ⟨v, lt, B, hB, bd⟩ := test_rate s _ _ _
      (orb.mono fun o => expansion_subtests o _)
      (by
        intro t w _ _ _ x hx
        obtain ⟨k, a, ht⟩ := exists_cv_mod t dom.pos
        exact ⟨_, tr ht (cv_slide ht hx)⟩)
      u (by
        intro t _ _
        obtain ⟨k, a, ht⟩ := exists_cv_mod t dom.pos
        obtain ⟨x, hx, lt⟩ := h.contract_step dom s hu a
        refine ⟨x, hx, _, lt, tr ht ?_⟩
        simp only [add_sub_right_comm _ x]
        exact ht.add_const _)
    refine ⟨B, bd.mono fun bd a b hab => ?_⟩
    rw [Side.sign_mul_of_nonneg hab]
    exact (bd a b () hab trivial).trans (by gcongr)
  constructor
  · intro u hu
    obtain ⟨B, bd⟩ := estimate .inner u (by
      intro i hi
      rw [Side.sign, mul_neg_one]
      exact (neg_le_neg (h.ordered.power_lo i hi)).trans_lt hu)
    simp only [Side.sign, neg_one_mul, neg_sub, sub_nonneg] at bd
    exact ⟨B, bd.mono fun bd a b => bd b a⟩
  · intro u hu
    simpa only [Side.sign, one_mul, sub_nonneg] using estimate .outer u (by
      intro i _
      rw [Side.sign, mul_one]
      exact (h.ordered.power_hi i).trans_lt hu)

-- end internal

/-- Uniform backward rate above minus the lowest slow exponent. -/
public theorem backward {u : ℝ} (hu : -m.v.b 0 < u) :
    ∃ B : ℝ, ∀ a b : ℝ, a ≤ b →
      ‖fderiv ℝ (dflow g b a) (dir (m.ray b))‖ ≤ B * Real.exp (u * (b-a)) := /-impl-/ by
  have o := h.orbit dom
  simpa only [Ev.const_iff] using!
    (h.growth dom (.all o) (o.tracks_self dom.periodic)).1 hu

/-- Uniform forward rate above the highest exponent κ. -/
public theorem forward {u : ℝ} (hu : m.v.κ < u) :
    ∃ B : ℝ, ∀ a b : ℝ, a ≤ b →
      ‖fderiv ℝ (dflow g a b) (dir (m.ray a))‖ ≤ B * Real.exp (u * (b-a)) := /-impl-/ by
  have o := h.orbit dom
  simpa only [Ev.const_iff] using!
    (h.growth dom (.all o) (o.tracks_self dom.periodic)).2 hu

/-! ### Uniqueness at a given periodic ray -/

-- begin internal

/-- Common ray gives common κ and base profile. -/
theorem unique_z (hn : IsMark g L n) (e : dir (m.z 0) = dir (n.z 0)) :
    m.v.κ = n.v.κ ∧ m.z = n.z := by
  have e0 : m.z 0 = n.z 0 := by
    have ef := congrArg (fun v : Phase 3 => v.2 0) e
    simp only [dir, dil, Pi.smul_apply, smul_eq_mul, h.norm_z, hn.norm_z,
      mul_neg_one, neg_inj, inv_inj] at ef
    exact (dil_dir _).symm.trans (by rw [e, ef, dil_dir])
  have S := h.scaled dom
  have S' := hn.scaled dom
  have ek : m.v.κ = n.v.κ := by
    have p := S.arrived 0 L
    have p' := S'.arrived 0 L
    rw [h.periodic_z.eq, e0, sub_zero] at p
    rw [hn.periodic_z.eq, sub_zero] at p'
    have ef := congrArg freq (p.trans p'.symm)
    rw [freq_dil (exp_pos _).le, freq_dil (exp_pos _).le] at ef
    exact rate_inj dom.pos (S'.flows 0 L).freq_pos.ne' ef
  refine ⟨ek, funext fun t => ?_⟩
  rw [← S.arrived 0 t, e0, ek, S'.arrived]

/-- Then the two markings have the same period map:
each slow exponent on one side has to occur also on the other. -/
theorem b_in_other (hn : IsMark g L n)
    (ek : m.v.κ = n.v.κ) (ez : m.z = n.z) :
    range m.v.b ⊆ range n.v.b := by
  rintro _ ⟨j, rfl⟩
  have he := h.jump_front dom 0 (some j)
  rw [ek, ez, Rates.low] at he
  obtain ⟨(_ | i) | i, hi⟩ := hn.spectrum dom (h.front_ne _ _) he
  · exact ((h.ordered.bottom j).ne hi.symm).elim
  · exact ⟨i, hi.symm⟩
  · have bound := (h.ordered.range j).2
    rw [hi, ek] at bound
    exact ((hn.ordered.mirror_high i).not_gt bound).elim

/-- Thus equal normalized slow modes by simplicity. -/
theorem unique_slow (hn : IsMark g L n)
    (ek : m.v.κ = n.v.κ) (ez : m.z = n.z) (eb : m.v.b = n.v.b) :
    m.slow = n.slow := by
  funext i
  have eq := h.jump_front dom 0 (some i)
  rw [ek, ez, Rates.low, eb, Mark.front] at eq
  obtain ⟨_, c, hc⟩ := hn.simple dom (t := 0) (w := m.slow i 0) (c := 0) (some i)
    (by rw [zero_smul, add_zero]; exact eq)
  rw [Mark.front] at hc
  have e := congrArg (fun v : Phase 3 => v.1 i.succ) hc
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, h.norm_slow, hn.norm_slow, mul_one] at e
  rw [← e, one_smul] at hc
  funext t
  have p := h.move_slow dom 0 t i
  rw [ek, ez, hc, eb, hn.move_slow dom] at p
  exact smul_right_injective _ (exp_ne_zero _) p.symm

omit h dom in
theorem scalar_const {f : ℝ → ℝ} {c : ℝ} (hp : 0 < L)
    (he : f L = f 0) (hd : ∀ t, HasDerivAt f c t) :
    c = 0 ∧ ∀ t, f t = f 0 := by
  have diff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨t, _, e⟩ := exists_deriv_eq_zero hp diff.continuous.continuousOn he.symm
  have z := (hd t).deriv.symm.trans e
  exact ⟨z, fun t => is_const_of_deriv_eq_zero diff (fun t => (hd t).deriv.trans z) t 0⟩

-- end internal

/-- Another mark at the same periodic ray agrees (including lifted slow
modes and all normalization). -/
public theorem unique (hn : IsMark g L n) (e : dir (m.z 0) = dir (n.z 0)) :
    m = n := /-impl-/ by
  obtain ⟨ek, ez⟩ := h.unique_z dom hn e
  have eb := (h.ordered.b_strict.range_inj_of_wellFoundedLT hn.ordered.b_strict).mp
    ((h.b_in_other dom hn ek ez).antisymm (hn.b_in_other dom h ek.symm ez.symm))
  obtain ⟨ew, ea⟩ := scalar_const (f := fun t => n.angle t - m.angle t)
    (c := m.v.ω - n.v.ω) dom.pos
    (congrArg₂ (· - ·) hn.periodic_angle.eq h.periodic_angle.eq)
    (fun t => by
      have hd := (hn.deriv_angle t).sub (h.deriv_angle t)
      rwa [ez, sub_sub_sub_cancel_left] at hd)
  apply Mark.ext (Rates.ext ek eb (sub_eq_zero.mp ew)) ez (h.unique_slow dom hn ek ez eb)
  exact funext fun t => (sub_eq_zero.mp (by rw [ea t, hn.norm_angle, h.norm_angle, sub_self])).symm

end IsMark

/-! ### Periodic generators -/

section Generators
variable {s : Side} {h : Horizon} {P N S : Orbit}

public theorem IsOrbit.hor (o : IsOrbit g L P) (on : P.On s h) (a t) :
    horFlow s g h a t (P.ang a) = P.ang t := /-impl-/ by
  rw [horFlow, ← (on a).2, o.dflow]
  rfl

public theorem IsOrbit.ang_periodic (o : IsOrbit g L P) :
    Function.Periodic P.ang L := /-impl-/ by
  intro a
  rw [Orbit.ang, o.shift]; rfl

-- begin internal

theorem IsOrbit.segment_of_stays (o : IsOrbit g L P) {D : Set (X 4)}
    (stays : ∀ t, P.x t ∈ D) (a b) : Segment g a b (P.p a) D := by
  refine ⟨o.flows a b, fun t _ => ?_⟩
  rw [o.flow]; exact stays t

theorem IsOrbit.on_horizon (o : IsOrbit g L P) (stays : ∀ t, P.x t ∈ tube 1)
    (attr : Attracts s g h) (hor : IsHorizon 2 s g univ h) :
    P.On s h := by
  intro t
  obtain ⟨θ, hθ, eq⟩ := attr.mem_of_trapped hor fun b _ => o.segment_of_stays stays t b
  change dir (P.p t) = horLift s h t θ at eq
  have e : P.ang t = θ := by
    change ang (dir (P.p t)).1 = _
    rw [eq, hor.ang_lift (mem_univ _) (ne_zero_of_mem_shell hθ), ang_of_mem hθ]
  rw [e]
  exact ⟨hθ, eq⟩

theorem IsOrbit.ang_add_period (o : IsOrbit g L P) (a) (n : ℕ) :
    P.ang (a+n*L) = P.ang a := by
  simpa only [nsmul_eq_mul] using o.ang_periodic.nsmul n a

-- end internal

/-- Convergence to sink angle for the whole-period iterates. -/
public theorem NorthSouth.late (ns : NorthSouth g L h N S) (pos : 0 < L)
    {a θ} (mem : θ ∈ shell 3) (ne : θ ≠ N.ang a) :
    Tendsto (fun n : ℕ => horFlow .inner g h a (a+n*L) θ) atTop (𝓝 (S.ang a)) := /-impl-/ by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, ns.south.ang_add_period] using
    (ns.arrive a θ mem ne).comp (tendsto_atTop_add_const_left _ a (tendsto_multiples pos))

-- begin internal

theorem tangent_vector {x : X 3} (hx : x ∈ shell 3) :
    ∃ v, v ≠ 0 ∧ x ⬝ᵥ v = 0 := by
  rw [← unstereo_stereo (d := 2) (stereoBest_mem hx)]
  obtain ⟨w, hw⟩ := exists_ne (0 : X 2)
  refine ⟨_, fun he => hw ?_, fderiv_unstereo_tan _ _ w⟩
  exact (fderiv_stereo_unstereo (stereoBest x) (stereo (stereoBest x) x) w).symm.trans
    (by rw [he, map_zero])

/-- A repelling periodic generator has to be the source.
Otherwise by north-south dynamics and periodicity it's the sink.
But then in whole periods, the ray differential D contracts backward
while the generator differential A contracts forward; impossible as
D M A = M on angular tangent vectors (M the injective lift). -/
theorem NorthSouth.is_north (ns : NorthSouth g L h N S) (pos : 0 < L)
    (o : IsOrbit g L P) (on : P.On .inner h)
    (good : GoodSide 2 .inner g) (hor : IsHorizon 2 .inner g univ h)
    (per : Periodic h L)
    {B u : ℝ} (hu : u < 0) (back : ∀ a b, a ≤ b →
      ‖fderiv ℝ (dflow g b a) (dir (P.p b))‖ ≤ B * exp (u * (b-a))) :
    P.ang 0 = N.ang 0 := by
  by_contra ne
  let D (n : ℕ) := fderiv ℝ (dflow g (n*L) 0) (dir (P.p (n*L)))
  let A (n : ℕ) := fderiv ℝ (horFlow .inner g h 0 (n*L)) (P.ang 0)
  let M := fderiv ℝ (horLift .inner h 0) (P.ang 0)
  have hx := (on 0).1
  have contract := ns.late pos hx ne
  simp only [o.hor on, o.ang_add_period] at contract
  have es := tendsto_nhds_unique tendsto_const_nhds contract
  have hn := ne_zero_of_mem_shell hx
  obtain ⟨v, hv, htv⟩ := tangent_vector hx
  have hfv : fderiv ℝ ang (P.ang 0) v = v := by
    rw [fderiv_ang_of_mem hx, tanPart_of_dot htv]
  have eq (n) : D n (M (A n v)) = M v := by
    have hp : P.ang (n*L) = P.ang 0 := by
      simpa only [zero_add] using o.ang_add_period 0 n
    have hm : horLift .inner h (n*L) = horLift .inner h 0 := by
      simpa only [zero_add] using (per.nat_mul n).lift .inner 0
    have sym := hor.diff_flow_symm good 0 (n*L) hn v
    rw [o.hor on, hfv] at sym
    have d := hor.diff_dflow_lift good (n*L) 0
      (ne_zero_of_mem_shell (on (n*L)).1) (A n v)
    rw [o.hor on, sym, ← (on _).2, hp, hm] at d
    exact d
  have len (n : ℕ) : 0 ≤ n*L := mul_nonneg (Nat.cast_nonneg n) pos.le
  have hd : Tendsto (fun n : ℕ => n * L - 0) atTop atTop := by
    simp only [sub_zero]
    exact tendsto_multiples pos
  obtain ⟨b, hb, C, hC⟩ := ns.hyperS
  have limD : Tendsto D atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => back 0 _ (len n)) ((decay_mul_exp hu B).comp hd)
  have limA : Tendsto A atTop (𝓝 0) := by
    unfold A
    rw [es]
    exact squeeze_zero_norm (fun n => hC 0 _ (len n)) ((decay_mul_exp hb C).comp hd)
  have cont : Continuous (fun p :
      (Phase 3 →L[ℝ] Phase 3) × (X 3 →L[ℝ] X 3) => p.1 (M (p.2 v))) :=
    continuous_fst.clm_apply (M.continuous.comp (continuous_snd.clm_apply continuous_const))
  have lim := (cont.tendsto (0, 0)).comp (limD.prodMk_nhds limA)
  simp only [Function.comp_def, eq, zero_apply] at lim
  have van : fderiv ℝ (horLift .inner h 0) (P.ang 0) v = 0 :=
    tendsto_nhds_unique tendsto_const_nhds lim
  have d := hor.diff_ang_lift le_rfl (mem_univ 0) hn v
  rw [hfv, van, Prod.fst_zero, map_zero] at d
  exact hv d.symm

/-- Any independently constructed marker must be that same north ray. -/
theorem NorthSouth.mark (ns : NorthSouth g L h N S) (hn : IsMark g L n)
    (dom : MarkDomain g L)
    (good : GoodSide 2 .inner g) (hor : IsHorizon 2 .inner g univ h)
    (per : Periodic h L) (attr : Attracts .inner g h) (t : ℝ) :
    dir (n.orbit.p t) = dir (N.p t) := by
  have o := hn.orbit dom
  have on := o.on_horizon (fun t => (tube_mem.mp (hn.mem t)).trans (by norm_num)) attr hor
  obtain ⟨_, lo, hi⟩ := exists_between (neg_lt_zero.mpr hn.ordered.pos)
  obtain ⟨_, hb⟩ := hn.backward dom lo
  have e := ns.is_north dom.pos o on good hor per hi hb
  rw [(on t).2, (ns.liftN t).2, ← o.hor on 0 t, e, ns.north.hor ns.liftN]

-- end internal

end Generators

namespace StationOpt

variable {M : ℕ} {α : ℝ} {G : Pair} {H : Side → Horizon}
  (st : StationOpt M α L G H m) (hM : 100 ≤ M)
include st hM

public theorem markDomain : MarkDomain (G .inner) L := /-impl-/ by
  refine ⟨st.pos, st.periodic _, fun x hx => ?_⟩
  have hx' : x ∈ tube 1 := (tube_mem.mp hx).trans (by norm_num)
  exact (st.good.good _ _ hx').of_le (by exact_mod_cast (show 3 ≤ 4*M by omega))

/-- Global uniqueness. The sink cannot have repelling ray differential. -/
public theorem mark_unique (hn : IsMark (G .inner) L n) : m = n := /-impl-/ by
  have dom := st.markDomain hM
  apply st.mark.unique dom hn
  obtain ⟨S, ns, _⟩ := st.ns
  have hor := (st.horizon .inner).of_le (j := 2)
    (by exact_mod_cast (show 2 ≤ M by omega))
  have good := (st.good.side .inner).of_le (show 2 ≤ _ by
    exact_mod_cast (show 2 ≤ 4*M by omega))
  have e := ns.mark hn dom good hor (st.horPeriodic _) (st.attracts _) 0
  simpa only [Mark.ray, Mark.orbit, dir_dil (exp_pos _)] using e.symm

end StationOpt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

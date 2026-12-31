module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemory
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemoryAPI -- internal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym -- internal
import Mathlib.Analysis.Calculus.BumpFunction.Normed -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Generating geometric frame jumps (EResolver.2)

Driving the geometric component of any prescribed frame jump sequence
by prescribing the `Source.Frame.error` variation. Indeed, that error serves
as a drive in the frame equation itself, with the other inhomogeneous term
being just the sampled metric variation.

No smoothness issue in creating these drives: taper with an ordinary smooth
bump over a short standard time at the end of each epoch, solving a linear system.
See `TaperKit` and `taper`. Uses internal lemmas of `MemoryAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic

open Source ER

@[expose] public section

variable [Epoch]

/-- Frame recorded from motion (in the low projection). -/
def travel [Cur] (dz : ℝ → Frame cfg) (i : ℤ) : Low cfg :=
  let t := earlyTime i
  project ((uframe t).action (dz t))

/-- A parameter family `(g,z)` of geometries (metric and frame fields) realizing the
error drive `d` as the variation in matching error. At parameter zero the frame is
the given host frame and even metric tapes agree on the axis. -/
structure MeshPath [Cur] (d : ℝ → Frame cfg) (g : ℝ → TenF) (z : ℝ → ℝ → Frame cfg)
    (F : ℤ → FVec) : Prop where
  g_reg (t : ℝ) : CAt (cfg.N + 4) (Function.uncurry g) (0, axle t)
  z_reg (t : ℝ) : CAt 2 (Function.uncurry z) (0, t)
  center : z 0 = uframe
  axis (t : ℝ) : tape (cfg.N+2) (g 0) (axle t) = tape (cfg.N+2) gHost (axle t)
  record (i : ℤ) : (F i).low = travel (fun t => deriv (fun s => z s t) 0) i
  error (t : ℝ) : HasDerivAt
    (fun s => (z s t).error (deriv (z s) t) (tensor (g s)) rates t) (d t) 0

/-- An error drive for jump requests `J`: all-orders estimates, and the `advance`
property. Any `MeshPath` realizing the drive will also realize the requests (on the
low geometric component); up to a given error budget `w` in reading off the metric tapes. -/
structure TaperKit (J : ℋ (ℤ → FVec)) (d : ℋ (ℝ → Frame cfg)) : Prop where
  sym {i : ℋ ℤ} {t : ℋ ℝ} :
    Ev (t ∈ Set.Icc (earlyTime (i-1)) (earlyTime i)) →
    K.g.Sym ⊤ d t (fun _ => 1) ‖J i‖
  advance {g : ℋ (ℝ → TenF)} {z : ℋ (ℝ → ℝ → Frame cfg)}
      {F : ℋ (ℤ → FVec)}
      (path : Ev (MeshPath d g z F))
      {i : ℋ ℤ} {h : ℋ TenF} {w : ℋ ℝ}
      (read : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc (earlyTime (i-1)) (earlyTime i)) →
        Ev (CAt (cfg.N+2) (packetRead h) (axle t)) ∧
        K.g.Dom
          (tape (cfg.N+2) (fun x => deriv (fun s => g s x) 0) (axle t) -
            tape (cfg.N+2) (packetRead h) (axle t)) w)
      (M : ℋ (ℤ → ℝ)) :
    K.g.Dom ((frameJump h F M i - J i).low) w

end

-- begin internal

namespace Axle
open scoped Price
open scoped Accelerate FastAdditive

open Set MeasureTheory
variable [Epoch]

/-! ## Impulse construction

A short unit-integral smooth scalar pulse (`kick`) times a vector x has Duhamel
integral `strike C i x`. The propagator at that timescale is close to identity,
so this map is invertible. Solve for amplitudes (minus sign, see `equation`
below).
-/

def slope (C : ℝ) :=
  rent C * (‖projectL (c := cfg)‖ * (C * ‖injectLowL (c := cfg)‖))

def width (C : ℝ) :=
  min Δ (1/(2*(|slope C|+1)))

lemma width_pos (C : ℝ) : 0 < width C := lt_min Δ_pos (by positivity)
lemma short (C : ℝ) : width C ≤ Δ := min_le_left ..
lemma thin (C : ℝ) : slope C * width C ≤ 1/2 := by unfold width; price only [Δ_pos]

def beat (C : ℝ) : ContDiffBump (-(width C)/2) :=
  ⟨width C/7, width C/6, by linarith only [width_pos C], by linarith only [width_pos C]⟩

def pulse (C : ℝ) := (beat C).normed volume

lemma pulsed {C x : ℝ} (h : pulse C x ≠ 0) : -2*width C/3 < x ∧ x < -(width C)/3 := by
  change x ∈ Function.support ((beat C).normed volume) at h
  rw [(beat C).support_normed_eq, Metric.mem_ball, Real.dist_eq] at h
  change |x - -(width C)/2| < width C/6 at h
  constructor <;> linarith only [(abs_lt.mp h).1, (abs_lt.mp h).2]

section

open Filter Topology

variable [Cur]

def kick (C : ℝ) (i : ℤ) (t : ℝ) := pulse C (t - earlyTime i)
def kickTo (C : ℝ) (i : ℤ) (x : Low cfg) (t : ℝ) := kick C i t • x
def strike (C : ℝ) (i : ℤ) (x : Low cfg) := sendTorque (kickTo C i x) i

variable {C : ℝ} {i : ℤ}

lemma kick_cont : Continuous (kick C i) :=
  (beat C).continuous_normed.comp (continuous_id.sub continuous_const)

lemma kickTo_cont (x : Low cfg) : Continuous (kickTo C i x) :=
  kick_cont.smul continuous_const

lemma kick_nn (t : ℝ) : 0 ≤ kick C i t :=
  (beat C).nonneg_normed _

lemma mass :
    ∫ t in (earlyTime (i-1))..(earlyTime i), kick C i t = 1 := by
  unfold kick
  rw [intervalIntegral.integral_comp_sub_right, sub_self,
      intervalIntegral.integral_of_le (sub_nonpos.mpr (oriented i)),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (beat C).integral_normed
  · intro t ht
    by_contra h
    have p := pulsed h
    exact ht ⟨by linarith only [span i, short C, width_pos C, p.1],
      by linarith only [p.2, width_pos C]⟩

variable (G : Gear C)
include G

lemma almost {t : ℝ} (ht : t ∈ stretch i) (near : earlyTime i - t ≤ width C) :
    ‖belt t (earlyTime i) - ContinuousLinearMap.id ℝ _‖ ≤ 1/2 := by
  have hc := zero_le_one.trans G.one
  have hc' := (rent_pos G).le
  have b : 0 ≤ slope C := mul_nonneg hc' (by positivity)
  have id : belt (earlyTime i) (earlyTime i) = ContinuousLinearMap.id ℝ _ := Ode.prop_self
  rw [← id]
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := stretch i) (C := slope C)
    (fun y _ => (contCoeff G.lowReg y (earlyTime i)).hasDerivAt_left.hasDerivWithinAt)
    ?_ (convex_Icc ..) ⟨oriented i, le_rfl⟩ ht).trans ?_
  · intro y hy
    rw [norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul (rent_belt G hy) ?_ (norm_nonneg _) hc')
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_right (G.bound _) (norm_nonneg _))
  · rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left near b).trans (thin C)

lemma strike_near (x : Low cfg) :
    ‖strike C i x - x‖ ≤ 1/2 * ‖x‖ := by
  have eq : (∫ t in (earlyTime (i-1))..(earlyTime i), kickTo C i x t) = x := by
    simp only [kickTo, intervalIntegral.integral_smul_const, mass, one_smul]
  conv_lhs => arg 1; rhs; rw [← eq]
  rw [strike, sendTorque, ← intervalIntegral.integral_sub
    (torque_ii G (kickTo_cont x).continuousOn) ((kickTo_cont x).intervalIntegrable ..)]
  refine (intervalIntegral.norm_integral_le_of_norm_le (oriented i)
    (g := fun t => kick C i t * (1/2 * ‖x‖))
    (.of_forall ?_) ((kick_cont.mul continuous_const).intervalIntegrable ..)).trans_eq ?_
  · intro t ht
    rw [kickTo, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (kick_nn _)]
    by_cases near : earlyTime i - t ≤ width C
    · exact mul_le_mul_of_nonneg_left
        ((belt t (earlyTime i) - ContinuousLinearMap.id ℝ _).le_of_opNorm_le
          (almost G ⟨ht.1.le, ht.2⟩ near) x)
        (kick_nn _)
    · have : kick C i t = 0 := by
        by_contra h; linarith only [near, width_pos C, (pulsed h).1]
      simp only [this, zero_mul, le_refl]
  · rw [intervalIntegral.integral_mul_const, mass, one_mul]

lemma strike_lower (x : Low cfg) : ‖x‖ ≤ 2 * ‖strike C i x‖ := by
  have e := norm_sub_norm_le x (strike C i x)
  rw [norm_sub_rev] at e
  linarith only [e, strike_near G (i := i) x]

lemma strike_surj : Function.Surjective (strike C i) := by
  let A : Low cfg →ₗ[ℝ] Low cfg := {
    toFun := strike C i
    map_add' := fun x y => by
      rw [strike, strike, strike, ← send_add G
        (kickTo_cont x).continuousOn (kickTo_cont y).continuousOn]
      exact send_congr fun _ _ => smul_add _ _ _
    map_smul' := fun c x => by
      rw [strike, strike, RingHom.id_apply, ← send_smul]
      exact send_congr fun _ _ => smul_comm _ _ _
  }
  refine LinearMap.surjective_of_injective ((injective_iff_map_eq_zero A).mpr fun x h => ?_)
  change strike C i x = 0 at h
  simpa only [h, norm_zero, mul_zero, norm_le_zero_iff] using strike_lower G (i := i) x

def amplitude (C : ℝ) (J : ℤ → FVec) (i : ℤ) :=
  Classical.epsilon fun x => strike C i x = -(J i).low

variable {J : ℤ → FVec}

lemma amp_eq : strike C i (amplitude C J i) = -(J i).low :=
  Classical.epsilon_spec (strike_surj G _)

lemma amp_bound : ‖amplitude C J i‖ ≤ 2 * ‖(J i).low‖ := by
  have h := strike_lower G (i := i) (amplitude C J i)
  rwa [amp_eq G, norm_neg] at h

omit G

-- Stitch, giving local identities against the standard bump (overlaps: both zero).

def fringe (C : ℝ) (i : ℤ) := Ioo (earlyTime (i-1) - width C/3) (earlyTime i + width C/3)
def patch (C : ℝ) (J : ℤ → FVec) (i : ℤ) (t : ℝ) :=
  injectLowL (kickTo C i (amplitude C J i) t)
def yarn (C : ℝ) (J : ℤ → FVec) (t : ℝ) :=
  patch C J (Classical.epsilon (fun i => t ∈ fringe C i)) t

lemma early_mono : Monotone earlyTime :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr h) Δ_pos.le) _

lemma consistent {j : ℤ} {t : ℝ} (h : i < j) (hi : t ∈ fringe C i) (hj : t ∈ fringe C j) :
    patch C J i t = patch C J j t := by
  have ord : earlyTime i ≤ earlyTime (j-1) := early_mono (by omega)
  have e : kick C i t = 0 := by
    by_contra h
    linarith only [ord, hj.1, (pulsed h).2]
  have f : kick C j t = 0 := by
    by_contra h
    linarith only [ord, hi.2, span j, short C, (pulsed h).1]
  simp only [patch, kickTo, e, f, zero_smul]

lemma yarn_patch {t : ℝ} (ht : t ∈ stretch i) :
    yarn C J =ᶠ[𝓝 t] patch C J i := by
  have hin : t ∈ fringe C i :=
    ⟨by linarith only [ht.1, width_pos C], by linarith only [ht.2, width_pos C]⟩
  filter_upwards [isOpen_Ioo.mem_nhds hin] with t ht
  let j := Classical.epsilon fun j => t ∈ fringe C j
  change patch C J j t = _
  have hj : t ∈ fringe C j := Classical.epsilon_spec (show ∃ idx, t ∈ fringe C idx from ⟨i, ht⟩)
  rcases lt_trichotomy j i with l|e|l
  · exact consistent l hj ht
  · rw [e]
  · exact (consistent l ht hj).symm

include G in
lemma yarn_kick : sendTorque (fun t => projectL (yarn C J t)) i = -(J i).low := by
  rw [← amp_eq G]
  exact send_congr fun t ht => by
    rw [(yarn_patch ht).self_of_nhds, patch, FullGear.proj_inj]

lemma yarn_cont : ContinuousOn (yarn C J) (stretch i) :=
  (injectLowL.continuous.comp (kickTo_cont _)).continuousOn.congr
    (fun _ ht => (yarn_patch ht).self_of_nhds)

end

lemma yarn_sym {C : ℝ} (G : Ev (Gear C))
    {J : ℋ (ℤ → FVec)} {t : ℋ ℝ} {i : ℋ ℤ} (ht : Ev (t ∈ stretch i)) :
    K.g.Sym ⊤ (yarn C J) t (fun _ => 1) ‖J i‖ := by
  have k : K.g.Sym ⊤ (kick C i) t (fun _ => 1) 1 := by
    have hid : K.g.Drift ⊤ (fun t => t) t (fun _ => 1) 1 :=
      .of_linear (ContinuousLinearMap.id ℝ ℝ) fun i => by
        simp only [one_mul, ContinuousLinearMap.id_apply]
        exact .const _
    refine (hid.sub (.const (earlyTime i))).smooth (S := Icc (-Δ) 0)
      (g := pulse C) (fun _ _ => (beat C).contDiff_normed.contDiffAt)
      (Gauge.Safe.of_compact isCompact_Icc ?_)
    evt [ht] with ht
    exact ⟨by linarith only [span i, ht.1], sub_nonpos.mpr ht.2⟩
  let L := ((LinearMap.fst ℝ (Low cfg) ℝ).comp FVec.coords.toLinearMap).toContinuousLinearMap
  have h : K.g.Dom (J i).low ‖J i‖ := Gauge.Dom.self_norm.clm L
  have ha : K.g.Dom (amplitude C J i) ‖J i‖ := by
    apply (h.norm.const_mul 2).mono_left
    evt [G] with G
    exact (amp_bound G).trans (le_abs_self _)
  have s := k.smul (.const ha)
  simp only [one_mul] at s
  exact (s.clm injectLowL).congr (ht.mono (fun h => yarn_patch h))

/-! ## Variation and transmission

At each axle time split up the `MeshPath` error derivative. Metric dependence
factors through the tape. Frame dependence with metric frozen uses
`Source.Frame.fderiv_error`.
-/

open Filter Topology

def delta {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → E → F) (x : E) :=
  deriv (fun s => f s x) 0

section
open StableAttractors.Extensions

variable [Cur]

variable {d : ℝ → Frame cfg} {g : ℝ → TenF} {z : ℝ → ℝ → Frame cfg} {F : ℤ → FVec}
  (b : Basic) (path : MeshPath d g z F)

include path

lemma g_reg (t : ℝ) :
    CAt (↑(cfg.N+3)) (Function.uncurry g) (0, axle t) :=
  (path.g_reg t).lower (by exact_mod_cast Nat.le_succ _)

lemma tape_delta (t : ℝ) :
    CAt (↑(cfg.N+2)) (delta g) (axle t) :=
  (g_reg path t).sliceL [()] le_rfl

lemma tape_d (t : ℝ) :
    HasDerivAt (fun s => tape (cfg.N+2) (g s) (axle t))
      (tape (cfg.N+2) (delta g) (axle t)) 0 := by
  refine hasDerivAt_pi.mpr fun w => ?_
  have h : 1 + w.1.length ≤ cfg.N+3 := by have := w.property; omega
  have hg := g_reg path t
  have e : tape (cfg.N+2) (delta g) (axle t) w =
      deriv (fun s => tape (cfg.N+2) (g s) (axle t) w) 0 :=
    pds_mixed hg [()] w.1 h
  rw [e]
  exact ((hg.sliceR w.1 h).differentiableAt (by decide)).hasDerivAt

lemma frame_d (t : ℝ) :
    HasDerivAt (fun s => (z s t, deriv (z s) t))
      (delta z t, deriv (delta z) t) 0 := by
  have h : CAt (↑(2 : ℕ)) (Function.uncurry z) (0, t) := path.z_reg t
  refine ((h.sliceR (m := 1) [] (by decide)).differentiableAt (by decide)).hasDerivAt.prodMk ?_
  have e : deriv (delta z) t = deriv (fun s => deriv (z s) t) 0 :=
    pds_mixed h [()] [()] le_rfl
  rw [e]
  exact ((h.sliceR (m := 1) [()] le_rfl).differentiableAt (by decide)).hasDerivAt

include b

omit b in
lemma g_reg0 (t : ℝ) : CAt (↑(cfg.N+2)) (g 0) (axle t) :=
  (g_reg path t).sliceL [] (by simp)

lemma temp0 (t : ℝ) : TemporalAt (cfg.N+2) (tensor (g 0)) (axle t) := by
  have eq : tensor (g 0) (axle t) = tensor gHost (axle t) :=
    congrArg (fun (a : Reel) => unpack a.value) (path.axis t)
  have h := temporal (g_reg0 path t) (eq.symm ▸ b.temp t)
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

lemma gear0 (t : ℝ) : (uframe t).coeff (tensor (g 0)) rates t = gear t := by
  rw [Frame.coeff_eq (b.pose t) _ (temp0 b path t)]
  change coeffTape (tape _ _ (axle t)) _ _ = _
  rw [← decode_eq (g_reg0 path t) le_rfl, path.axis, b.gear_eq]
  rfl

lemma vel0 (t : ℝ) : frameVel (tensor (g 0)) rates t (uframe t) = deriv uframe t := by
  have n : (cfg.N : ℕ∞) + 1 ≤ cfg.N + 2 := by exact_mod_cast Nat.le_succ _
  rw [(b.run t).deriv, frameVel_eq (b.pose t) ((temp0 b path t).of_le n),
      frameVel_eq (b.pose t) ((b.tempAt t).of_le n)]
  change frameVelTape (tape _ _ (axle t)) _ _ = frameVelTape (tape _ _ (axle t)) _ _
  rw [← decode_eq (g_reg0 path t) (Nat.le_succ _), ← decode_eq (b.rh (axle t)) (Nat.le_succ _),
      path.axis]

abbrev Panel := ℝ × Frame cfg × Frame cfg

def base (t : ℝ) : Panel := (0, uframe t, deriv uframe t)

-- Combine arguments: family parameter in the metric, arbitrary frame and frame velocity.
-- The matching error factors locally through a regular Case (casing).

def joint (g : ℝ → TenF) (t : ℝ) (p : Panel) :=
  p.2.1.error p.2.2 (tensor (g p.1)) rates t

def seat (t : ℝ) (p : Panel) :=
  (p.1, p.2.1.1.event t)

omit path in
lemma seat_reg (t : ℝ) : CAt ⊤ (seat t) (base t) := by
  have h : CAt ⊤ id (base t) := contDiffAt_id
  have hf : CAt ⊤ (fun p => p.2.1.1.center) (base t) :=
    ContDiffAt.comp (base t) (f := fun p => (p.2.1.1, Cyl.focus)) ((b.pose t).smooth_fwd _)
      (h.snd.fst.fst.prodMk (CAt.const _))
  exact h.fst.prodMk ((CAt.const t).xcons hf)

def casing (g : ℝ → TenF) (t : ℝ) (p : Panel) : Case :=
  (tape (cfg.N+2) (g p.1) (seat t p).2, p.2)

def fault (p : Case) := frameError p.1 p.2.1 p.2.2

lemma local_joint (t : ℝ) :
    joint g t =ᶠ[𝓝 (base t)] fault ∘ casing g t := by
  have h := (seat_reg b t).continuousAt
  have hg : CAt (↑(cfg.N+2)) (Function.uncurry g) (seat t (base t)) :=
    (g_reg path t).lower (by exact_mod_cast Nat.le_succ _)
  have c : ContinuousAt (fun p => tensor (g p.1) (seat t p).2) (base t) :=
    (hg.clm unpackCLM).continuousAt.comp h
  have cp : ContinuousAt (fun p => p.2.1.1) (base t) :=
    continuousAt_id.snd.fst.fst
  have temp : Temporal (tensor (g (base t).1) (seat t (base t)).2) :=
    (temp0 b path t).temporal
  filter_upwards [h.eventually hg.ev_nat, c.eventually temp.eventually,
    cp.eventually (Pose.Valid.eventually (b.pose t))] with p r tmp v
  have r' : CAt (↑(cfg.N+2)) (g p.1) (seat t p).2 :=
    (show CAt (↑(cfg.N+2)) (Function.uncurry g) (p.1, (seat t p).2) from r).sliceL [] le_rfl
  exact (frameError_eq _ v r' (tmp fun i j => unpack_swap _ i j)).symm

omit path in
lemma fault_reg (t : ℝ) : DifferentiableAt ℝ fault (packet t) :=
  (err_reg (b.good t)).differentiableAt (by simp)

lemma joint_reg (t : ℝ) : DifferentiableAt ℝ (joint g t) (base t) := by
  have he : casing g t (base t) = packet t := Prod.ext (path.axis t) rfl
  have hc : DifferentiableAt ℝ (casing g t) (base t) := by
    have h := (g_reg path t).tape_joint (l := 1) (cfg.N+2) (by
      exact_mod_cast (show 1 + (cfg.N+2) ≤ cfg.N+3 by omega))
    exact ((h.differentiableAt (by decide)).comp (base t) (f := seat t)
      ((seat_reg b t).differentiableAt (by simp))).prodMk differentiableAt_id.snd
  exact ((show DifferentiableAt ℝ fault (casing g t (base t)) from
    he.symm ▸ fault_reg b t).comp _ hc).congr_of_eventuallyEq (local_joint b path t)

def override (t : ℝ) (a : Reel) :=
  frameError a (uframe t) (deriv uframe t)

-- Metric-family partial, using the end-user frameError function.

def input (g : ℝ → TenF) (t : ℝ) :=
  fderiv ℝ (override t) (packet t).1 (tape (cfg.N+2) (delta g) (axle t))

lemma input_deriv (t : ℝ) :
    HasDerivAt (fun s => joint g t (s, (base t).2)) (input g t) 0 := by
  have hd : DifferentiableAt ℝ (override t) (packet t).1 :=
    (fault_reg b t).comp _ (f := fun a => (a, (packet t).2))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  exact (hd.along_path (tape_d path t) (path.axis t)).congr_of_eventuallyEq
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (local_joint b path t))

def y (z : ℝ → ℝ → Frame cfg) (t : ℝ) :=
  (uframe t).action (delta z t)

/-- Evolution of the action-transformed frame variation:
gear generator, metric input and *minus* the prescribed drive. -/
lemma equation (t : ℝ) :
    HasDerivAt (y z) (gear t (y z t) + (input g t - d t)) t := by
  have ju := joint_reg b path t
  have hdir := ju.along_path
    ((hasDerivAt_id' _).prodMk (frame_d path t)) (by rw [path.center]; rfl)
  let r₀ := (uframe t, deriv uframe t)
  let dr := (delta z t, deriv (delta z) t)
  have e := Frame.fderiv_error (b.pose t) rates (temp0 b path t) b.large
    (delta z t) (deriv (delta z) t)
  rw [vel0 b path, gear0 b path] at e
  let v := fderiv ℝ (Function.uncurry Frame.action) (uframe t, delta z t)
    (deriv uframe t, deriv (delta z) t)
  have eq : d t = input g t + (gear t (y z t) - v) := calc
    d t = fderiv ℝ (joint g t) (base t) (1, dr) := (hdir.unique (path.error t)).symm
    _ = fderiv ℝ (fun s => joint g t (s, r₀)) 0 1 +
        fderiv ℝ (fun r => joint g t (0, r)) r₀ dr := fderiv_split ju 1 dr
    _ = _ := congrArg₂ (· + ·) (input_deriv b path t).deriv e
  -- The action is smooth: so v is the derivative of y.
  have a : HasDerivAt uframe (deriv uframe t) t := (b.run t).differentiableAt.hasDerivAt
  have zz : CAt (↑(2 : ℕ)) (Function.uncurry z) (0, t) := path.z_reg t
  have w : DifferentiableAt ℝ (delta z) t :=
    (zz.sliceL (m := 1) [()] le_rfl).differentiableAt (by decide)
  rw [eq, show gear t (y z t) + (input g t - (input g t + (gear t (y z t) - v))) = v by abel]
  exact (((b.pose t).smooth_frameAction (delta z t)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t (f := fun t => (uframe t, delta z t))
    (a.prodMk w.hasDerivAt)

variable {C : ℝ} (G : Gear C)
include G

lemma low_eq (t : ℝ) : HasDerivAt (projectL ∘ y z)
    (lowGear t (projectL (y z t)) + (torque (delta g) t - projectL (d t))) t := by
  have e := projectL.hasFDerivAt.comp_hasDerivAt _ (equation b path t)
  have a : projectL (gear t (y z t)) = lowGear t (projectL (y z t)) := G.intertwine ..
  rw [map_add, map_sub, a] at e
  exact e

lemma transmit {i : ℤ} (cd : ContinuousOn d (stretch i)) :
    (F i).low = (carry 1 (F (i-1))).low +
      (sendTorque (torque (delta g)) i - sendTorque (projectL ∘ d) i) := by
  have c := torque_cont G b.axle_cont (i := i) (fun t _ => tape_delta path t)
  have cp : ContinuousOn (projectL ∘ d) (stretch i) := projectL.continuous.comp_continuousOn cd
  have e := G.carry_coord (i-1) i (F (i-1))
  rw [show i - (i-1) = 1 by omega] at e
  rw [← send_sub G c cp, e, path.record, path.record]
  rw [← unoriented] at c cp
  exact (contCoeff G.lowReg _ _).duhamel (c.sub cp).intervalIntegrable
    (f := projectL ∘ y z) (fun t _ => (low_eq b path G t).hasDerivWithinAt)

lemma jump {i : ℤ} {J : FVec} (cd : ContinuousOn d (stretch i))
    (val : sendTorque (projectL ∘ d) i = -J.low)
    (h : TenF) (M : ℤ → ℝ)
    (reg : ∀ t ∈ stretch i, CAt (↑(cfg.N+2)) (packetRead h) (axle t)) :
    (frameJump h F M i - J).low =
      sendTorque (fun t => torque (delta g) t - torque (packetRead h) t) i := by
  change (F i).low - (carry 1 (F (i-1))).low -
     sendTorque (torque (packetRead h)) i - J.low = _
  have c := torque_cont G b.axle_cont (i := i) (fun t _ => tape_delta path t)
  rw [transmit b path G cd, val, send_sub G c (torque_cont G b.axle_cont reg)]
  abel

end

lemma tapered {C : ℝ} (G : Ev (Gear C)) (b : Ev Basic) (J : ℋ (ℤ → FVec)) :
    ∃ d : ℋ (ℝ → Frame cfg), TaperKit J d := by
  refine ⟨yarn C J, ⟨yarn_sym G, ?_⟩⟩
  intro g z F path i h w read M
  have reg : Ev (∀ t ∈ stretch i, CAt (↑(cfg.N+2)) (packetRead h) (axle t)) := by
    simp only [Nat.cast_add, Nat.cast_ofNat]
    exact Ev.forall_imp.mpr fun t ht => (read t ht).1
  have cost := send_dom G (i := i) (w := w)
    (f := fun t => torque (delta g) t - torque (packetRead h) t)
    (fun t ht => by
      simp only [torque, ← map_sub]
      exact wind_dom G (read t ht).2)
  refine cost.congr ?_
  evt [reg, G, b, path] with reg G b path
  exact (jump b path G yarn_cont (yarn_kick G) h M reg).symm

end Axle

open Axle

-- end internal

/-- Existence of the error drive described in `TaperKit` for any request stream. -/
public theorem taper : Usually (∀ J : ℋ (ℤ → FVec),
    ∃ d : ℋ (ℝ → Frame cfg), TaperKit J d) := /-impl-/ by
  generic e =>
    obtain ⟨C, G⟩ := demand% gears
    exact tapered G (demand% supply).basic

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

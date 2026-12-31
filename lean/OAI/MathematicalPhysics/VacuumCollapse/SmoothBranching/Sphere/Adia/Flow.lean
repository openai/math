module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereAdiaFrozen
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Partial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Null-ray flow

Regularity and estimates for the ray flow used in the adiabatic patches,
CLK S4–7. The radial equations give more regularity in space than time;
thanks to this we have a derivative gain **even in time** for the flow.

First, a general ODE lemma. For a continuous vector field with
continuous spatial derivative, with global flow, we derive its
differentiability in all inputs and a formula for its differential.
If the field and its spatial derivative are C^j in the joint variables
along a solution, then the flow is C^(j+1). We implement this in path
space, extending the existing Volterra-operator approach. In particular:

* Even for j = 0, at fixed times, one can differentiate the Volterra
  equation in the initial state. The resulting inverse formula
  (`mat`) depends also on the times; the formula is C^j under our
  assumptions.
* To see that this gives joint regularity, first hold the start time
  fixed; the remaining partial derivative is given by the ODE itself.
  Then account for variation of the start time by the flow property.

For ray transport:

* `Pot.fly` (with components `Y,U`) takes a time-phase point (`Phase`)
  to a given time. Whenever `v.Good`, we have global flow and derivative
  gain. `Pot.Good.launch_rule` is the Jacobian for injections.
* `Pot.Visit` packages the regularity and gradient argument for
  transport by visits to data surfaces.
* `Pot.Good.propagate` for exact agreement, `Pot.Good.compare`
  for an estimate between two transports.
* `Patch.Trial.link`: finite-flight limit comparison.
* `Controlled.sufficient`: converting the pointwise transport
  comparison to the comparison of radial primitives, under
  bounded duration and uniform gradient bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

open scoped FilterAll RealArith

/-! ## ODE regularity gain -/

@[expose] public section

open scoped unitInterval
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "B" => ℝ × E × ℝ
local notation "H" => C(I, E)
local notation "L" => E →L[ℝ] E

structure CompleteV (v : ℝ × E → E) (A : ℝ × E → L) : Prop where
  vc : Continuous v
  Ac : Continuous A
  vd : ∀ t x, HasFDerivAt (fun y => v (t, y)) (A (t, x)) x
  good : (ode univ v).Good
  lives {s x t} : (ode univ v).Lives s x t

namespace CompleteV
variable {v : ℝ × E → E} {A : ℝ × E → E →L[ℝ] E}

local notation "P" => ode univ v

lemma of_growth [FiniteDimensional ℝ E]
    (vc : Continuous v) (Ac : Continuous A)
    (vd : ∀ t x, HasFDerivAt (fun y => v (t, y)) (A (t, x)) x)
    (growth : ∀ s t : ℝ, ∃ K ≥ 0, ∀ r ∈ uIcc s t, ∀ y, ‖v (r, y)‖ ≤ K*‖y‖ + K) :
    CompleteV v A := by
  have G : (P).Good := by
    apply ode_good isOpen_univ
    intro p _
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
      (Ac.norm.continuousAt (gt_mem_nhds (lt_add_one ‖A p‖)))
    refine ⟨_, Metric.ball_mem_nhds p hε, vc.continuousOn,
      ⟨‖A p‖+1, by positivity⟩, fun t => ?_⟩
    exact Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y _ => (vd t y).hasFDerivWithinAt) (fun y hy => le_of_lt (hb hy))
      ((convex_ball p ε).affine_preimage
        ((AffineMap.const ℝ E t).prod (.id ℝ E)))
  refine ⟨vc, Ac, vd, G, fun {s x t} => ?_⟩
  obtain ⟨K,hK,h⟩ := growth s t
  refine G.subset_life_of_isCompact isPreconnected_uIcc left_mem_uIcc (mem_univ _)
    (isCompact_closedBall (0:E) (gronwallBound ‖x‖ K K |t-s|)) (subset_univ _) ?_
    right_mem_uIcc
  intro u hu hl
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_trans ?_ (gronwallBound_mono (norm_nonneg _) hK hK
    (abs_sub_left_of_mem_uIcc hu))
  exact norm_le_gronwall (fun r hr => (G.sol_segment hl r hr).2)
    (by rw [Evolution.flow_self]) (fun r hr => h r (uIcc_subset_uIcc left_mem_uIcc hu hr) _)

def jac (A : ℝ × E → L) (p : B) (γ : H) : H →L[ℝ] H :=
  nemCLM (nem A (pathTrack (p, γ)))

variable (h : CompleteV v A)
include h

lemma continuous_flowMap : Continuous (P).flowMap :=
  continuous_iff_continuousAt.mpr fun _ => h.good.continuousAt_flowMap h.lives

lemma continuous_path : Continuous (P).flowPath := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have ht := (pathTimeL.continuous.comp (continuous_fst.fst.prodMk
    continuous_fst.snd.snd)).eval (continuous_snd (X := B))
  exact (h.continuous_flowMap.comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.fst.prodMk ht))).congr
    (fun q => (h.good.flowPath_apply h.lives q.2).symm)

lemma jac_apply (p : B) (γ δ : H) (u : I) :
    jac A p γ δ u = A (pathTrack (p, γ) u) (δ u) := by
  rw [jac, nemCLM_apply, nem_apply_of_continuousAt (fun _ => h.Ac.continuousAt)]

attribute [local irreducible] pathTrack pathPrimitive nemCLM

lemma hasF_nem (p : B) (γ : H) :
    HasFDerivAt (fun δ => nem v (pathTrack (p, δ))) (jac A p γ) γ := by
  have hc : ContinuousAt (jac A p) γ :=
    nemCLM.continuous.continuousAt.comp
      ((continuousAt_nem (fun _ => (contDiff_zero.mpr h.Ac).contDiffAt)).comp
       ((pathTrack.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt))
  refine hasFDerivAt_of_norming (E := H) (F := H) (G := E)
    (f := fun δ => nem v (pathTrack (p, δ))) (D := jac A p)
    (ContinuousMap.evalCLM ℝ) norm_evalCLM_le
    (fun δ c hn => (δ.norm_le hn).mpr) hc (Eventually.of_forall fun δ u => ?_)
  let l : H →L[ℝ] E := ContinuousMap.evalCLM ℝ u
  have e : l.comp (jac A p δ) = (A (pathTrack (p, δ) u)).comp l :=
    ContinuousLinearMap.ext fun η => h.jac_apply p δ η u
  rw [e, pathTrack_apply]
  exact ((h.vd (pathTime p.1 p.2.2 u) (l δ)).comp δ l.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => nem_apply_of_continuousAt
      (fun _ => h.vc.continuousAt) u |>.trans (congrArg v (pathTrack_apply _ _)))

variable [CompleteSpace E]

def vol (v : ℝ × E → E) (A : ℝ × E → L) (p : B) : H →L[ℝ] H :=
  pathVolterra ((p.2.2 - p.1) • jac A p ((ode univ v).flowPath p))

lemma vol_inv (p : B) : (vol v A p).IsInvertible := by
  let f : C(I, L) :=
    ⟨fun u => (p.2.2 - p.1) • A (pathTrack (p, (P).flowPath p) u),
     (h.Ac.comp (pathTrack (p, (P).flowPath p)).continuous).const_smul (p.2.2-p.1)⟩
  refine (pathVolterra_inverse f.continuous ?_ f.norm_coe_le_norm).1
  intro δ u
  rw [smul_apply, ContinuousMap.smul_apply, h.jac_apply]
  rfl

lemma hasF_path (s t : ℝ) (x : E) :
    HasFDerivAt (fun y => (P).flowPath (s,y,t))
      ((vol v A (s,x,t)).inverse.comp (pathConstL I)) x := by
  let p := (s,x,t)
  let R (γ : H) := γ - pathPrimitive ((t-s) • nem v (pathTrack (p,γ)))
  have hd : HasFDerivAt R (vol v A p) ((P).flowPath p) :=
    (hasFDerivAt_id _).sub ((pathPrimitive (E := E)).hasFDerivAt.comp _
      ((h.hasF_nem p _).const_smul (t-s)))
  refine HasFDerivAt.of_comp_of_leftInverse
    ((h.continuous_path.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).continuousAt)
    hd (pathConstL I : E →L[ℝ] H).hasFDerivAt (Eventually.of_forall fun y => ?_)
    (fun _ => (h.vol_inv p).inverse_apply_eq.mpr rfl)
  have he (γ : H) : pathTrack (p,γ) = pathTrack ((s,y,t),γ) :=
    ContinuousMap.ext fun _ => by rw [pathTrack_apply, pathTrack_apply]
  have h0 := h.good.pathResidual_flowPath (h.lives (s := s) (x := y) (t := t))
    (fun _ _ => h.vc.continuousAt)
  rw [pathResidual, ← he, sub_eq_zero] at h0
  exact h0

def mat (v : ℝ × E → E) (A : ℝ × E → L) (p : B) : L :=
  (ContinuousMap.evalCLM ℝ 1).comp ((vol v A p).inverse.comp (pathConstL I))

lemma hasF_mat (s t : ℝ) (x : E) :
    HasFDerivAt (fun y => (P).flow s y t) (mat v A (s,x,t)) x :=
  (((ContinuousMap.evalCLM ℝ 1 : H →L[ℝ] E).hasFDerivAt).comp x
    (h.hasF_path s t x)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (h.good.flowPath_one h.lives).symm)

lemma mat_self (s : ℝ) (x : E) : mat v A (s,x,s) = .id ℝ E := by
  refine (h.hasF_mat s s x).unique ?_
  simp only [Evolution.flow_self]
  exact hasFDerivAt_id _

variable {s t : ℝ} {x : E} {n : ℕ}

lemma cd_path
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ n v (u,(P).flow s x u)) :
    ContDiffAt ℝ n (P).flowPath (s,x,t) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero]
    exact (contDiff_zero.mpr h.continuous_path).contDiffAt
  | succ n =>
    exact h.good.contDiffAt_flowPath h.lives (by simp) (by simp) hv

lemma cd_mat
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ n v (u,(P).flow s x u))
    (ha : ∀ u ∈ uIcc s t, ContDiffAt ℝ n A (u,(P).flow s x u)) :
    ContDiffAt ℝ n (mat v A) (s,x,t) := by
  have ht := (pathTrack (E := E)).contDiff.contDiffAt.comp _
    (contDiffAt_id.prodMk (h.cd_path hv))
  have hj : ContDiffAt ℝ n (fun p => jac A p ((P).flowPath p)) (s,x,t) :=
    (ContinuousLinearMap.contDiff (E := C(I, L))
      (𝕜 := ℝ) (F := H →L[ℝ] H) nemCLM).contDiffAt.comp _
      ((contDiffAt_nem (h.good.along_pathTrack h.lives ha) (by simp)).comp
        (f := fun p => pathTrack (p,(P).flowPath p)) _ ht)
  have hc : ContDiffAt ℝ n (vol v A) (s,x,t) :=
    contDiffAt_const.sub (contDiffAt_const.clm_comp
      ((contDiffAt_snd.snd.sub contDiffAt_fst).smul hj))
  have hi : ContDiffAt ℝ n inverse (vol v A (s,x,t)) := by
    obtain ⟨e, he⟩ := h.vol_inv (s,x,t)
    rw [←he]; exact contDiffAt_map_inverse _
  exact contDiffAt_const.clm_comp ((hi.comp _ hc).clm_comp contDiffAt_const)

lemma continuous_mat : Continuous (mat v A) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (h.cd_mat (n := 0)
      (by simpa only [Nat.cast_zero] using fun _ _ => (contDiff_zero.mpr h.vc).contDiffAt)
      (by simpa only [Nat.cast_zero] using fun _ _ => (contDiff_zero.mpr h.Ac).contDiffAt)
    ).continuousAt

lemma hasF_fix (s : ℝ) (x : E) (t : ℝ) :
    HasFDerivAt (fun p : E × ℝ => (P).flow s p.1 p.2)
      ((mat v A (s,x,t)).coprod (.toSpanSingleton ℝ (v (t,(P).flow s x t)))) (x,t) :=
  (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (x,t))
    (f := (P).flow s)
    (f₁ := fun x t => mat v A (s,x,t))
    (f₂ := fun x t => .toSpanSingleton ℝ (v (t,(P).flow s x t)))
    (Eventually.of_forall fun _ => h.hasF_mat ..)
    (Eventually.of_forall fun _ => (h.good.hasDerivAt h.lives).hasFDerivAt)
    ((h.continuous_mat.comp (continuous_const.prodMk continuous_id)).continuousAt)
    (((smulRightL ℝ ℝ E (.id ℝ ℝ)).continuous.comp (h.vc.comp
      (continuous_snd.prodMk (h.continuous_flowMap.comp
        (continuous_const.prodMk continuous_id))))).continuousAt)).hasFDerivAt

def initial (v : ℝ × E → E) (p : B) : B →L[ℝ] E :=
  (fst ℝ E ℝ).comp (snd ℝ ℝ _)
    - smulRightL ℝ B E (fst ℝ ℝ _) (v (p.1,p.2.1))

lemma hasF_initial (s : ℝ) (x : E) (t : ℝ) :
    HasFDerivAt (fun p : B => (P).flow p.1 p.2.1 s)
      (initial v (s,x,t)) (s,x,t) := by
  let R : B → E × ℝ := fun p => ((P).flow p.1 p.2.1 s, p.1)
  have rc : Continuous R :=
    (h.continuous_flowMap.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk continuous_const))).prodMk continuous_fst
  have rs : R (s,x,t) = (x,s) := by simp only [R, Evolution.flow_self]
  have hd := h.hasF_fix s x s
  rw [h.mat_self, Evolution.flow_self, ←rs] at hd
  let D := (fst ℝ E ℝ - smulRightL ℝ (E × ℝ) E (snd ℝ E ℝ)
    (v (s,x))).prod (snd ℝ E ℝ)
  let J := ((fst ℝ E ℝ).comp (snd ℝ ℝ _)).prod (fst ℝ ℝ _)
  have dR : HasFDerivAt R (D.comp J) (s,x,t) := by
    refine HasFDerivAt.of_comp_of_leftInverse rc.continuousAt
      (hd.prodMk hasFDerivAt_snd) J.hasFDerivAt
      (Eventually.of_forall fun _ => Prod.ext (h.good.flow_back h.lives) rfl) ?_
    rintro ⟨a,b⟩
    exact Prod.ext (add_sub_cancel_right a (b • v (s,x))) rfl
  exact dR.fst

/-- Variation of flow output, with the two times also varying. -/
def tangent (v : ℝ × E → E) (A : ℝ × E → L) (p : B) : B →L[ℝ] E :=
  (mat v A p).comp (initial v p) +
  smulRightL ℝ B E ((snd ℝ E ℝ).comp (snd ℝ ℝ _))
    (v (p.2.2,(ode univ v).flowMap p))

lemma hasF (p : B) :
    HasFDerivAt (P).flowMap (tangent v A p) p := by
  obtain ⟨s,x,t⟩ := p
  let R : B → E × ℝ := fun p => ((P).flow p.1 p.2.1 s, p.2.2)
  have rs : R (s,x,t) = (x,t) := by simp only [R, Evolution.flow_self]
  have hd := h.hasF_fix s x t
  nth_rw 2 [←rs] at hd
  exact (hd.comp (f := R) _ ((h.hasF_initial s x t).prodMk
    hasFDerivAt_snd.snd)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (h.good.flow_flow h.lives h.lives).symm)

lemma gain
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ n v (u,(P).flow s x u))
    (ha : ∀ u ∈ uIcc s t, ContDiffAt ℝ n A (u,(P).flow s x u)) :
    ContDiffAt ℝ (n+1 : ℕ) (P).flowMap (s,x,t) := by
  have hpath := h.cd_path hv
  have hf : ContDiffAt ℝ n (P).flowMap (s,x,t) :=
    ((ContinuousMap.evalCLM ℝ 1 : H →L[ℝ] E).contDiff.contDiffAt.comp _ hpath
      ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (h.good.flowPath_one h.lives).symm)
  have hend := (hv t right_mem_uIcc).comp
    (f := fun p : B => (p.2.2,(P).flowMap p)) (s,x,t)
    (contDiffAt_snd.snd.prodMk hf)
  have hs := hv s left_mem_uIcc
  rw [Evolution.flow_self] at hs
  have hstart := hs.comp (f := fun p : B => (p.1,p.2.1)) (s,x,t)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨tangent v A, ⟨univ, univ_mem, fun p _ => h.hasF p⟩,
    ((h.cd_mat hv ha).clm_comp (contDiffAt_const.sub
      ((smulRightL ℝ B E _).contDiff.contDiffAt.comp _ hstart))).add
      ((smulRightL ℝ B E _).contDiff.contDiffAt.comp _ hend)⟩

lemma deriv_mat (s : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun u => mat v A (s,x,u))
      ((A (t,(P).flow s x t)).comp (mat v A (s,x,t))) t := by
  have hf := h.continuous_flowMap.comp (continuous_const.prodMk
    (continuous_snd.prodMk continuous_fst) : Continuous (fun p : ℝ × E => (s,p.2,p.1)))
  have hc := h.continuous_mat.comp (continuous_const.prodMk
    (continuous_snd.prodMk continuous_fst) : Continuous (fun p : ℝ × E => (s,p.2,p.1)))
  exact mixed_deriv (f := fun p => (P).flow s p.2 p.1)
    (g := fun p => v (p.1,(P).flow s p.2 p.1)) (x := x) (t := t)
    (A := fun p => (A (p.1,(P).flow s p.2 p.1)).comp (mat v A (s,p.2,p.1)))
    (Eventually.of_forall fun p => ⟨h.good.hasDerivAt h.lives,
      (h.vd ..).comp (f := fun y => (P).flow s y p.1) _ (h.hasF_mat ..)⟩)
    (((h.Ac.comp (continuous_fst.prodMk hf)).clm_comp hc).continuousAt)
    (Eventually.of_forall fun _ => h.hasF_mat ..)

lemma mat_le {K : ℝ}
    (ha : ∀ u ∈ uIcc s t, ‖A (u,(P).flow s x u)‖ ≤ K) :
    ‖mat v A (s,x,t)‖ ≤ Real.exp (K * |t-s|) := by
  rw [←one_mul (Real.exp _), ←gronwallBound_ε0]
  refine norm_le_gronwall (f := fun u => mat v A (s,x,u))
    (fun u _ => (h.deriv_mat ..).hasDerivWithinAt) ?_ ?_
  · rw [h.mat_self]; exact norm_id_le ..
  intro u hu
  rw [add_zero]
  exact (opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_right (ha u hu) (norm_nonneg _))

lemma tangent_le {K T : ℝ}
    (ha : ∀ u ∈ uIcc s t, ‖A (u,(P).flow s x u)‖ ≤ K)
    (hs : ‖v (s,x)‖ ≤ K) (ht : ‖v (t,(P).flow s x t)‖ ≤ K) (hT : |t-s| ≤ T) :
    ‖tangent v A (s,x,t)‖ ≤ Real.exp (K*T)*(1+K) + K := by
  have hK := (norm_nonneg _).trans hs
  refine opNorm_le_bound _ (by positivity) fun p => ?_
  obtain ⟨ds,y,dt⟩ := p
  let N := ‖(ds,y,dt)‖
  change ‖mat v A (s,x,t) (y - ds • v (s,x)) + dt • v (t, (P).flow s x t)‖ ≤ _ * N
  have hN : 0 ≤ N := norm_nonneg _
  have hsm {a : ℝ} {z : E} (ha : ‖a‖ ≤ N) (hz : ‖z‖ ≤ K) : ‖a • z‖ ≤ K*N := by
    rw [norm_smul, mul_comm K]
    exact mul_le_mul ha hz (norm_nonneg _) hN
  rw [add_mul, mul_assoc]
  refine (norm_add_le ..).trans (add_le_add
    (le_of_opNorm_le_of_le _ ((h.mat_le ha).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hT hK))) ?_)
    (hsm ((le_max_right ..).trans (le_max_right ..)) ht))
  rw [add_mul, one_mul]
  exact (norm_sub_le ..).trans (add_le_add ((le_max_left ..).trans (le_max_right ..))
    (hsm (le_max_left ..) hs))

end CompleteV
end

/-! ## Phase flow definitions -/

public abbrev Phase := (ℝ × ℝ) × ℝ

namespace Pot

@[expose] public def field (v : Pot) (p : Phase) : Phase :=
  ((1, v.q p.1 + p.2/2), -2*v.k p.1*p.2)

/-- State = (y,u) with an auxiliary age variable integrating `-k`. -/
public abbrev State := (ℝ × ℝ) × ℝ

@[expose] public def rhs (v : Pot) (p : ℝ × State) : State :=
  let x := (p.1,p.2.1.1)
  let u := p.2.1.2
  ((v.q x + u/2, -2*v.k x*u), -v.k x)

@[expose] public def seed (p : Phase) : State := ((p.1.2,p.2),0)

@[expose] public def triple (v : Pot) (p : Phase) (t : ℝ) : State :=
  (ode univ v.rhs).flow p.1.1 (seed p) t

public def Y (v : Pot) (p : Phase) (t : ℝ) : ℝ := (v.triple p t).1.1
public def U (v : Pot) (p : Phase) (t : ℝ) : ℝ := (v.triple p t).1.2
public def age (v : Pot) (p : Phase) (t : ℝ) : ℝ := (v.triple p t).2

public lemma Y_triple (v : Pot) (p : Phase) (t : ℝ) :
    v.Y p t = (v.triple p t).1.1 := Eq.refl _

public lemma U_triple (v : Pot) (p : Phase) (t : ℝ) :
    v.U p t = (v.triple p t).1.2 := Eq.refl _

public lemma age_triple (v : Pot) (p : Phase) (t : ℝ) :
    v.age p t = (v.triple p t).2 := Eq.refl _

@[expose] public def fly (v : Pot) (p : Phase) (t : ℝ) : Phase :=
  ((t, v.Y p t), v.U p t)

/-- Gas propagation factor **back** to p from time t. Here ν = 1
in the adiabatic construction (0 in the scri continuation problem). -/
@[expose] public def factor (v : Pot) (ν : ℝ) (p : Phase) (t : ℝ) : ℝ :=
  Real.exp (ν * (p.1.1-t) + 2*v.age p t)

/-! ### Apply the ODE lemma -/

open ContinuousLinearMap

@[expose] public def dy : State →L[ℝ] ℝ := (fst ..).comp (fst ..)
@[expose] public def du : State →L[ℝ] ℝ := (snd ..).comp (fst ..)

@[expose] public def A (v : Pot) (p : ℝ × State) : State →L[ℝ] State :=
  let k := v.k (p.1,p.2.1.1)
  let ky := v.ky (p.1,p.2.1.1)
  let K := ky • dy
  ((-k • dy + (2:ℝ)⁻¹ • du).prod
    ((-2*k) • du + p.2.1.2 • ((-2:ℝ) • K))).prod (-K)

variable {v : Pot} {B : ℝ} {p : Phase} {t : ℝ} {j : ℕ}

lemma prod_cd {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → F →L[ℝ] G} {g : E → F →L[ℝ] H} {x : E} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => (f y).prod (g y)) x :=
  (prodL (𝕜 := ℝ) (E := F) (F := G) (G := H) ℝ).contDiff.contDiffAt.comp _
    (hf.prodMk hg)

public lemma Smooth.cd_rhs {w : ℝ × State} (h : v.Smooth j (w.1,w.2.1.1)) :
    ContDiffAt ℝ j v.rhs w ∧ ContDiffAt ℝ j v.A w := by
  have hbase := (contDiffAt_fst.prodMk contDiffAt_snd.fst.fst :
    ContDiffAt ℝ j (fun p => (p.1,p.2.1.1)) w)
  have hq := h.cd_q.comp (f := fun p => (p.1,p.2.1.1)) w hbase
  have hk := h.cd_k.comp (f := fun p => (p.1,p.2.1.1)) w hbase
  have hy := h.cd_ky.comp (f := fun p => (p.1,p.2.1.1)) w hbase
  have hK := hy.smul (contDiffAt_const (c := dy))
  exact ⟨((hq.add (contDiffAt_snd.fst.snd.div_const _)).prodMk
      ((contDiffAt_const.mul hk).mul contDiffAt_snd.fst.snd)).prodMk hk.neg,
    prod_cd (prod_cd ((hk.neg.smul contDiffAt_const).add contDiffAt_const)
      (((contDiffAt_const.mul hk).smul contDiffAt_const).add
        (contDiffAt_snd.fst.snd.smul ((contDiffAt_const (c := (-2:ℝ))).smul hK)))) hK.neg⟩

namespace Good
variable (h : v.Good B)
include h

public lemma smooth_zero (x : ℝ × ℝ) : v.Smooth 0 x := by
  constructor <;> rw [Nat.cast_zero]
  · exact (contDiff_zero.mpr h.cont_q).contDiffAt
  · exact (contDiff_zero.mpr h.cont_k).contDiffAt
  · exact (contDiff_zero.mpr h.cont_ky).contDiffAt

public lemma nonneg : 0 ≤ B := (abs_nonneg _).trans (h.bound_k 0)

lemma vd (s : ℝ) (x : State) :
    HasFDerivAt (fun y => v.rhs (s,y)) (v.A (s,x)) x := by
  have hq := (h.dq s _).comp_hasFDerivAt x dy.hasFDerivAt
  have hk := (h.dk s _).comp_hasFDerivAt x dy.hasFDerivAt
  simp only [rhs, div_eq_inv_mul]
  exact ((hq.add (du.hasFDerivAt.const_mul _)).prodMk
    ((hk.const_mul _).mul du.hasFDerivAt)).prodMk hk.neg

lemma rhs_le (w : ℝ × State) :
    ‖v.rhs w‖ ≤ |v.q (w.1,w.2.1.1)| + (2*B+1)*|w.2.1.2| + B := by
  let x := (w.1,w.2.1.1)
  let u := w.2.1.2
  have hq := abs_nonneg (v.q x)
  have hu := abs_nonneg u
  have hB := h.nonneg
  have hBu := mul_nonneg hB hu
  change max (max |v.q x + u/2| |-2*v.k x*u|) |-v.k x|
    ≤ |v.q x| + (2*B+1)*|u| + B
  rw [abs_neg, abs_mul, abs_mul]
  norm_num
  refine ⟨⟨(abs_add_le ..).trans ?_, ?_⟩, ?_⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    rarith [hB,hBu,hu]
  · rarith [hq,hu,hB,mul_le_mul_of_nonneg_right (h.bound_k x) hu]
  · rarith [hq,hu,hBu,h.bound_k x]

public lemma complete : CompleteV v.rhs v.A := by
  apply CompleteV.of_growth
    (continuous_iff_continuousAt.mpr (fun _ => (h.smooth_zero _).cd_rhs.1.continuousAt))
    (continuous_iff_continuousAt.mpr (fun _ => (h.smooth_zero _).cd_rhs.2.continuousAt))
    h.vd
  intro s t
  obtain ⟨M,hM⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    (h.cont_q.comp (continuous_id.prodMk (continuous_const (y := (0:ℝ))))).continuousOn
  have hm := (norm_nonneg _).trans (hM s left_mem_uIcc)
  have hB := h.nonneg
  refine ⟨M+3*B+1, by positivity, fun r hr y => (h.rhs_le _).trans ?_⟩
  have hq : |v.q (r,y.1.1)| ≤ M+B*‖y‖ := by
    have hl := h.q_lip r 0 y.1.1
    rw [sub_zero] at hl
    rw [add_comm, ←sub_add_cancel (v.q (r,y.1.1)) (v.q (r,0))]
    exact (abs_add_le ..).trans (add_le_add (hl.trans
      (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_max_left ..)) hB)) (hM r hr))
  have hu : (2*B+1)*|y.1.2| ≤ (2*B+1)*‖y‖ :=
    mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_max_left ..)) (by positivity)
  dsimp only
  rarith [hq,hu,mul_nonneg hm (norm_nonneg y),hB]

lemma A_le {C : ℝ} {w : ℝ × State} (hu : |w.2.1.2| ≤ C) :
    ‖v.A w‖ ≤ 1 + 2*B*(1+C) := by
  have hc := (abs_nonneg _).trans hu
  have hb := h.nonneg
  let x := (w.1,w.2.1.1)
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  let K := v.ky x*z.1.1
  change max (max |-v.k x*z.1.1 + 2⁻¹*z.1.2|
    |-2*v.k x*z.1.2 + w.2.1.2*(-2*K)|) |-K| ≤ _
  have hy : |z.1.1| ≤ ‖z‖ := (le_max_left ..).trans (le_max_left ..)
  have hz : |z.1.2| ≤ ‖z‖ := (le_max_right ..).trans (le_max_left ..)
  have hK : |K| ≤ B*‖z‖ :=
    (abs_mul ..).trans_le (mul_le_mul (h.bound_ky x) hy (abs_nonneg _) hb)
  have hbn := mul_nonneg hb (norm_nonneg z)
  have hbcn := mul_nonneg hc hbn
  refine max_le (max_le ((abs_add_le ..).trans ?_) ((abs_add_le ..).trans ?_)) ?_
  · norm_num [abs_mul]
    rarith [hbn,hbcn,hz,abs_nonneg z.1.2,mul_le_mul (h.bound_k x) hy (abs_nonneg _) hb]
  · norm_num [abs_mul]
    rarith [norm_nonneg z,mul_le_mul hu hK (abs_nonneg _) hc,
      mul_le_mul (h.bound_k x) hz (abs_nonneg _) hb]
  · rw [abs_neg]
    rarith [hK,hbn,hbcn,norm_nonneg z]

lemma deriv_triple (p : Phase) (t : ℝ) :
    HasDerivAt (v.triple p) (v.rhs (t,v.triple p t)) t :=
  h.complete.good.hasDerivAt h.complete.lives

end Good

/-! ### Basic flow identities -/

public section

lemma Y_self (v : Pot) (p : Phase) : v.Y p p.1.1 = p.1.2 :=
  congrArg (fun w : State => w.1.1) (Evolution.flow_self _ _ (seed p))

lemma U_self (v : Pot) (p : Phase) : v.U p p.1.1 = p.2 :=
  congrArg (fun w : State => w.1.2) (Evolution.flow_self _ _ (seed p))

lemma age_self (v : Pot) (p : Phase) : v.age p p.1.1 = 0 :=
  congrArg Prod.snd (Evolution.flow_self _ _ (seed p))

lemma fly_self (v : Pot) (p : Phase) : v.fly p p.1.1 = p := by
  rw [fly, Y_self, U_self]

lemma factor_self (v : Pot) (ν : ℝ) (p : Phase) : v.factor ν p p.1.1 = 1 := by
  simp [factor, age_self]

lemma factor_pos (v : Pot) (ν : ℝ) (p : Phase) (t : ℝ) : 0 < v.factor ν p t := Real.exp_pos _

namespace Good
variable (h : v.Good B)
include h

lemma deriv_Y (p : Phase) (t : ℝ) :
    HasDerivAt (v.Y p) (v.q (t,v.Y p t) + v.U p t / 2) t :=
  (h.deriv_triple ..).fst.fst

lemma deriv_U (p : Phase) (t : ℝ) :
    HasDerivAt (v.U p) (-2*v.k (t,v.Y p t)*v.U p t) t :=
  (h.deriv_triple ..).fst.snd

lemma deriv_age (p : Phase) (t : ℝ) :
    HasDerivAt (v.age p) (-v.k (t,v.Y p t)) t :=
  (h.deriv_triple ..).snd

lemma deriv_fly (p : Phase) (t : ℝ) :
    HasDerivAt (v.fly p) (v.field (v.fly p t)) t :=
  ((hasDerivAt_id t).prodMk (h.deriv_Y ..)).prodMk (h.deriv_U ..)

lemma deriv_factor (ν : ℝ) (p : Phase) (t : ℝ) :
    HasDerivAt (v.factor ν p) (v.factor ν p t * -(ν + 2*v.k (t,v.Y p t))) t := by
  have hd := ((((hasDerivAt_id' t).const_sub p.1.1).const_mul ν).add
    ((h.deriv_age p t).const_mul 2))
  exact (hd.congr_deriv (show _ = -(ν+2*v.k (t,v.Y p t)) by rarith)).exp

private lemma comp_triple (p : Phase) (s t : ℝ) :
    v.triple (v.fly p s) t = ((v.triple p t).1, v.age p t - v.age p s) := by
  let f := fun r => ((v.triple p r).1, v.age p r - v.age p s)
  have hd (r : ℝ) : HasDerivAt f (v.rhs (r,f r)) r :=
    (h.deriv_triple ..).fst.prodMk ((h.deriv_age p r).sub_const _)
  have hs : f s = seed (v.fly p s) := Prod.ext rfl (sub_self _)
  rw [triple, ← hs]
  exact h.complete.good.eq_of_sol isPreconnected_univ
    (fun r _ => ⟨mem_univ _, (hd r).hasDerivWithinAt⟩) (mem_univ _) (mem_univ _)

lemma Y_fly (p : Phase) (s t : ℝ) : v.Y (v.fly p s) t = v.Y p t :=
  congrArg (fun w => w.1.1) (h.comp_triple p s t)

lemma U_fly (p : Phase) (s t : ℝ) : v.U (v.fly p s) t = v.U p t :=
  congrArg (fun w => w.1.2) (h.comp_triple p s t)

lemma age_fly (p : Phase) (s t : ℝ) : v.age (v.fly p s) t = v.age p t - v.age p s :=
  congrArg Prod.snd (h.comp_triple p s t)

lemma fly_fly (p : Phase) (s t : ℝ) : v.fly (v.fly p s) t = v.fly p t :=
  Prod.ext (Prod.ext rfl (h.Y_fly ..)) (h.U_fly ..)

lemma back (p : Phase) (s : ℝ) : v.fly (v.fly p s) p.1.1 = p :=
  (h.fly_fly ..).trans (v.fly_self p)

lemma factor_mul (ν : ℝ) (p : Phase) (s t : ℝ) :
    v.factor ν p s * v.factor ν (v.fly p s) t = v.factor ν p t := by
  unfold factor
  rw [h.age_fly, show (v.fly p s).1.1 = s from rfl, ← Real.exp_add]
  exact congrArg Real.exp (by rarith)

lemma factor_back (ν : ℝ) (p : Phase) (s : ℝ) :
    v.factor ν p s * v.factor ν (v.fly p s) p.1.1 = 1 :=
  (h.factor_mul ..).trans (v.factor_self ..)

end Good

end
end Pot

/-- Integrating factor for an exact exponential law. -/
public lemma exp_ode {f b : ℝ → ℝ} (a : ℝ → ℝ) {s t : ℝ}
    (hf : ∀ x ∈ uIcc s t, HasDerivAt f (a x * f x) x)
    (hb : ∀ x ∈ uIcc s t, HasDerivAt b (a x) x)
    (hs : b s = 0) :
    f t = f s * Real.exp (b t) := by
  obtain ⟨_,_,he⟩ := mvt (fun x => f x * Real.exp (-b x)) (fun _ => 0) s t
    (fun x hx => ((hf x hx).mul (hb x hx).neg.exp).congr_deriv (by rarith))
  rw [zero_mul, sub_eq_zero, hs, neg_zero, Real.exp_zero, mul_one,
    Real.exp_neg, ← div_eq_mul_inv] at he
  exact (div_eq_iff (Real.exp_ne_zero _)).mp he

namespace Pot.Good

open ContinuousLinearMap
variable {v : Pot} {B : ℝ} (h : v.Good B) {j : ℕ} {p : Phase} {t : ℝ}
include h

public section

lemma U_eq (p : Phase) (t : ℝ) :
    v.U p t = p.2 * Real.exp (2*v.age p t) := by
  have := exp_ode (s := p.1.1) (t := t) (b := fun r => 2*v.age p r) _
    (fun r _ => h.deriv_U p r)
    (fun r _ => ((h.deriv_age p r).const_mul _).congr_deriv (by rarith))
    (by rw [v.age_self, mul_zero])
  rwa [U_self] at this

lemma U_pos (p : Phase) (t : ℝ) : 0 < v.U p t ↔ 0 < p.2 := by
  rw [h.U_eq, mul_pos_iff_of_pos_right (Real.exp_pos _)]

lemma sqrt_U (p : Phase) (t : ℝ) :
    √(v.U p t) = √p.2 * Real.exp (v.age p t) := by
  rw [h.U_eq, Real.sqrt_mul' _ (Real.exp_nonneg _), two_mul,
    Real.exp_add, ←sq, Real.sqrt_sq (Real.exp_nonneg _)]

lemma deriv_sqrt_U (p : Phase) (t : ℝ) :
    HasDerivAt (fun r => √(v.U p r)) (-v.k (t,v.Y p t)*√(v.U p t)) t := by
  simp only [h.sqrt_U]
  exact ((h.deriv_age ..).exp.const_mul _).congr_deriv (by rarith)

lemma mul_factor (ν : ℝ) (p : Phase) (t : ℝ) :
    p.2 * v.factor ν p t = Real.exp (ν*(p.1.1-t)) * v.U p t := by
  rw [factor,h.U_eq,Real.exp_add]
  rarith

lemma abs_age (p : Phase) (t : ℝ) : |v.age p t| ≤ B * |t-p.1.1| := by
  have := mvt_abs _ (a := p.1.1) (b := t) (fun r _ => h.deriv_age p r)
    (fun r _ => (abs_neg _).trans_le (h.bound_k _))
  rwa [age_self, sub_zero] at this

lemma age_mvt (p : Phase) (t : ℝ) :
    ∃ r ∈ uIcc p.1.1 t, v.age p t = -v.k (r,v.Y p r) * (t-p.1.1) := by
  obtain ⟨r,hr,he⟩ := mvt _ _ p.1.1 t (fun r _ => h.deriv_age p r)
  rw [age_self, sub_zero] at he
  exact ⟨r,hr,he⟩

lemma U_le {T : ℝ} (ht : |t-p.1.1| ≤ T) :
    |v.U p t| ≤ |p.2| * Real.exp (2*(B*T)) := by
  rw [h.U_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    rarith [le_abs_self (v.age p t), h.abs_age p t,
      mul_le_mul_of_nonneg_left ht h.nonneg])) (abs_nonneg _)

lemma factor_le (ν : ℝ) {T : ℝ} (ht : |t-p.1.1| ≤ T) :
    v.factor ν p t ≤ Real.exp ((|ν| + 2*B)*T) := by
  have h₁ := le_abs_self (ν*(p.1.1-t))
  rw [abs_mul, abs_sub_comm] at h₁
  exact Real.exp_le_exp.mpr (by
    rarith [le_abs_self (v.age p t), h.abs_age p t, h₁,
      mul_le_mul_of_nonneg_left ht h.nonneg,
      mul_le_mul_of_nonneg_left ht (abs_nonneg ν)])

end

/-! ### Joint regularity -/

omit h in
def arg : Phase × ℝ →L[ℝ] ℝ × State × ℝ where
  toFun z := (z.1.1.1, seed z.1, z.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext (Prod.ext rfl (add_zero _).symm) rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext (Prod.ext rfl (smul_zero _).symm) rfl)
  cont := continuous_fst.fst.fst.prodMk
    (((continuous_fst.fst.snd.prodMk continuous_fst.snd).prodMk
      continuous_const).prodMk continuous_snd)

lemma gain_triple (hs : ∀ r ∈ uIcc p.1.1 t, v.Smooth j (r,v.Y p r)) :
    ContDiffAt ℝ (j+1:ℕ) (fun w => v.triple w.1 w.2) (p,t) := by
  have hs' : ∀ r ∈ uIcc p.1.1 t,
      ContDiffAt ℝ j v.rhs (r,v.triple p r) ∧ ContDiffAt ℝ j v.A (r,v.triple p r) :=
    fun r hr => Smooth.cd_rhs (hs r hr)
  exact (h.complete.gain (fun r hr => (hs' r hr).1)
    (fun r hr => (hs' r hr).2)).comp (f := ⇑arg) (p,t) arg.contDiff.contDiffAt

public section

lemma gain_fly (hs : ∀ r ∈ uIcc p.1.1 t, v.Smooth j (r,v.Y p r)) :
    ContDiffAt ℝ (j+1:ℕ) (fun w => v.fly w.1 w.2) (p,t) :=
  (contDiffAt_snd.prodMk (h.gain_triple hs).fst.fst).prodMk
    (h.gain_triple hs).fst.snd

lemma gain_age (hs : ∀ r ∈ uIcc p.1.1 t, v.Smooth j (r,v.Y p r)) :
    ContDiffAt ℝ (j+1:ℕ) (fun w => v.age w.1 w.2) (p,t) :=
  (h.gain_triple hs).snd

lemma gain_factor (ν : ℝ) (hs : ∀ r ∈ uIcc p.1.1 t, v.Smooth j (r,v.Y p r)) :
    ContDiffAt ℝ (j+1:ℕ) (fun w => v.factor ν w.1 w.2) (p,t) :=
  ((contDiffAt_const.mul (contDiffAt_fst.fst.fst.sub contDiffAt_snd)).add
    (contDiffAt_const.mul (h.gain_age hs))).exp

lemma cd_fly : ContDiff ℝ 1 (fun w : Phase × ℝ => v.fly w.1 w.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (h.gain_fly (fun _ _ => h.smooth_zero _)).of_le (by simp)

lemma cd_age : ContDiff ℝ 1 (fun w : Phase × ℝ => v.age w.1 w.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (h.gain_age (fun _ _ => h.smooth_zero _)).of_le (by simp)

lemma cd_Y : ContDiff ℝ 1 (fun w : Phase × ℝ => v.Y w.1 w.2) := h.cd_fly.fst.snd

lemma cd_U : ContDiff ℝ 1 (fun w : Phase × ℝ => v.U w.1 w.2) := h.cd_fly.snd

lemma cd_factor (ν : ℝ) : ContDiff ℝ 1 (fun w : Phase × ℝ => v.factor ν w.1 w.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (h.gain_factor ν (fun _ _ => h.smooth_zero _)).of_le (by simp)

end

end Pot.Good

/-! ### Differential bound bookkeeping -/

@[expose] public section

open ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Grad (f : E → F) (x : E) (A : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  le : ‖fderiv ℝ f x‖ ≤ A

namespace Grad

variable {f : E → F} {x : E} {A B : ℝ}

lemma of_has {L : E →L[ℝ] F} (hd : HasFDerivAt f L x) (hb : ‖L‖ ≤ A) : Grad f x A :=
  ⟨hd.differentiableAt, hd.fderiv ▸ hb⟩

lemma nonneg (h : Grad f x A) : 0 ≤ A := (norm_nonneg _).trans h.le

lemma apply (h : Grad f x A) (y : E) :
    ‖fderiv ℝ f x y‖ ≤ A*‖y‖ :=
  le_of_opNorm_le _ h.le y

lemma mono (h : Grad f x A) (hle : A ≤ B) : Grad f x B :=
  ⟨h.diff,h.le.trans hle⟩

lemma congr {g : E → F} (h : Grad f x A) (he : g =ᶠ[𝓝 x] f) : Grad g x A :=
  of_has (h.diff.hasFDerivAt.congr_of_eventuallyEq he) h.le

lemma comp {g : F → G} (hg : Grad g (f x) B) (hf : Grad f x A) :
    Grad (fun y => g (f y)) x (B*A) :=
  of_has (hg.diff.hasFDerivAt.comp _ hf.diff.hasFDerivAt)
    ((opNorm_comp_le ..).trans (mul_le_mul hg.le hf.le (norm_nonneg _) hg.nonneg))

lemma andThen {g : F → G} {y : F} (hf : Grad f x A) (hg : Grad g y B)
    (he : f x = y) : Grad (fun z => g (f z)) x (B*A) := by
  subst y
  exact hg.comp hf

lemma prod {g : E → G} (hf : Grad f x A) (hg : Grad g x A) :
    Grad (fun y => (f y,g y)) x A :=
  of_has (hf.diff.hasFDerivAt.prodMk hg.diff.hasFDerivAt)
    (opNorm_le_bound _ hf.nonneg (fun _ => max_le (hf.apply _) (hg.apply _)))

lemma prodMax {g : E → G} (hf : Grad f x A) (hg : Grad g x B) :
    Grad (fun y => (f y,g y)) x (max A B) :=
  (hf.mono (le_max_left ..)).prod (hg.mono (le_max_right ..))

lemma fst {g : E → F × G} (h : Grad g x A) : Grad (fun y => (g y).1) x A :=
  of_has h.diff.hasFDerivAt.fst (opNorm_le_bound _ h.nonneg (fun y =>
    (le_max_left ..).trans (h.apply y)))

lemma snd {g : E → F × G} (h : Grad g x A) : Grad (fun y => (g y).2) x A :=
  of_has h.diff.hasFDerivAt.snd (opNorm_le_bound _ h.nonneg (fun y =>
    (le_max_right ..).trans (h.apply y)))

lemma id (x : E) : Grad (fun y => y) x 1 :=
  of_has (hasFDerivAt_id _) (norm_id_le ..)

lemma const (z : F) : Grad (fun _ => z) x 0 :=
  of_has (hasFDerivAt_const ..) (by simp)

lemma neg (h : Grad f x A) : Grad (fun y => -f y) x A :=
  of_has h.diff.hasFDerivAt.neg ((norm_neg _).trans_le h.le)

lemma add {g : E → F} (hf : Grad f x A) (hg : Grad g x B) :
    Grad (fun y => f y + g y) x (A+B) :=
  of_has (hf.diff.hasFDerivAt.add hg.diff.hasFDerivAt)
    ((norm_add_le ..).trans (add_le_add hf.le hg.le))

lemma sub {g : E → F} (hf : Grad f x A) (hg : Grad g x B) :
    Grad (fun y => f y - g y) x (A+B) :=
  of_has (hf.diff.hasFDerivAt.sub hg.diff.hasFDerivAt)
    ((norm_sub_le ..).trans (add_le_add hf.le hg.le))

lemma sub_const (h : Grad f x A) (z : F) : Grad (fun y => f y-z) x A :=
  of_has (h.diff.hasFDerivAt.sub_const z) h.le

lemma real {g : ℝ → ℝ} {x a : ℝ} (hg : HasDerivAt g a x) :
    Grad g x |a| :=
  of_has hg.hasFDerivAt (by simp)

lemma cmul {f : E → ℝ} (h : Grad f x A) (a : ℝ) :
    Grad (fun y => a*f y) x (|a| * A) :=
  of_has (h.diff.hasFDerivAt.const_mul a)
    ((norm_smul ..).trans_le (mul_le_mul_of_nonneg_left h.le (abs_nonneg _)))

lemma mul {f g : E → ℝ} (hf : Grad f x A) (hg : Grad g x B) {C D : ℝ}
    (hf0 : |f x| ≤ C) (hg0 : |g x| ≤ D) :
    Grad (fun y => f y*g y) x (C*B+D*A) := by
  refine of_has (hf.diff.hasFDerivAt.mul hg.diff.hasFDerivAt) ((norm_add_le ..).trans ?_)
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul hf0 hg.le (norm_nonneg _) ((abs_nonneg _).trans hf0))
    (mul_le_mul hg0 hf.le (norm_nonneg _) ((abs_nonneg _).trans hg0))

lemma exp {f : E → ℝ} (h : Grad f x A) (he : Real.exp (f x) ≤ B) :
    Grad (fun y => Real.exp (f y)) x (B*A) :=
  ((real (Real.hasDerivAt_exp _)).mono
    ((abs_of_pos (Real.exp_pos _)).trans_le he)).comp h

end Grad

end

/-! ### Gradient bounds for bounded-duration flights -/

namespace Pot.Good

open ContinuousLinearMap

/-- Uniform bound, not requiring any quantitative temporal continuity. -/
public lemma grad (ν B C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : Pot), v.Good B → ∀ p : Phase, ∀ t : ℝ,
      |t-p.1.1| ≤ C → |p.2| ≤ C → |v.q p.1| ≤ C → |v.q (v.fly p t).1| ≤ C →
      Grad (fun w => v.fly w.1 w.2) (p,t) M ∧
      Grad (fun w => v.age w.1 w.2) (p,t) M ∧
      Grad (fun w => v.factor ν w.1 w.2) (p,t) M ∧ v.factor ν p t ≤ M := by
  let D := C * Real.exp (2*(B*C))
  let K := max (1+2*B*(1+D)) (C+(2*B+1)*D+B)
  let N := max 1 (Real.exp (K*C)*(1+K)+K)
  let F := Real.exp ((|ν|+2*B)*C)
  let G := F*(|ν| * (1+1)+|(2:ℝ)| * N)
  have hn : 1 ≤ N := le_max_left ..
  refine ⟨max N (max F G), zero_le_one.trans (hn.trans (le_max_left ..)),
    fun v h p t ht hu hs he => ?_⟩
  have hb := h.nonneg
  have hd (r : ℝ) (hr : r ∈ uIcc p.1.1 t) : |v.U p r| ≤ D :=
    (h.U_le ((abs_sub_left_of_mem_uIcc hr).trans ht)).trans
      (mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _))
  have hrhs (r : ℝ) (hr : r ∈ uIcc p.1.1 t) (hq : |v.q (r,v.Y p r)| ≤ C) :
      ‖v.rhs (r,v.triple p r)‖ ≤ K :=
    (h.rhs_le _).trans (le_max_of_le_right (add_le_add (add_le_add hq
      (mul_le_mul_of_nonneg_left (hd r hr) (by positivity))) le_rfl))
  have hg : Grad (ode univ v.rhs).flowMap (arg (p,t)) N := by
    have h0 := hrhs _ left_mem_uIcc (by rw [Y_self]; exact hs)
    rw [triple,Evolution.flow_self] at h0
    exact .of_has (h.complete.hasF _) (le_max_of_le_right (h.complete.tangent_le
      (fun r hr => le_max_of_le_left (h.A_le (hd r hr)))
      h0 (hrhs _ right_mem_uIcc he) ht))
  have i := Grad.id (p,t)
  have gj : Grad arg (p,t) 1 :=
    i.fst.fst.fst.prod (((i.fst.fst.snd.prod i.fst.snd).prod
      ((Grad.const _).mono zero_le_one)).prod i.snd)
  have g : Grad (fun w => v.triple w.1 w.2) (p,t) N :=
    (hg.comp gj).mono (mul_one _).le
  have hf := h.factor_le ν ht
  have gf : Grad (fun w => v.factor ν w.1 w.2) (p,t) G :=
    (((i.fst.fst.fst.sub i.snd).cmul ν).add (g.snd.cmul 2)).exp hf
  exact ⟨(((i.snd.mono hn).prod g.fst.fst).prod g.fst.snd).mono (le_max_left ..),
    g.snd.mono (le_max_left ..),
    gf.mono (le_max_of_le_right (le_max_right ..)),
    le_max_of_le_right (le_max_of_le_left hf)⟩

end Pot.Good

/-! ## Phase area law

The radial strip comparison pulls area back to labels of injections
through a moving edge. We compute the Jacobian directly at our trial
regularity. Compare CLK S5c.
-/

namespace Pot

lemma det_pair (f : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    f.det = (f (1,0)).1*(f (0,1)).2 - (f (0,1)).1*(f (1,0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  rfl

/-- Injection at the moving curve b, observation time t.
The labels are (injection time − t, initial u). -/
@[expose] public def launch (v : Pot) (b : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let p := ((t+x.1,b (t+x.1)),x.2)
  (v.Y p t, v.U p t)

def M (v : Pot) (p : Phase) (t : ℝ) :=
  CompleteV.mat v.rhs v.A (p.1.1,seed p,t)

def wedge (x y : State) : ℝ :=
  x.1.1*y.1.2-y.1.1*x.1.2

namespace Good
open ContinuousLinearMap
variable {v : Pot} {B : ℝ} (h : v.Good B)
include h

lemma deriv_M (p : Phase) (t : ℝ) (x : State) :
    HasDerivAt (fun r => v.M p r x)
      (v.A (t,v.triple p t) (v.M p t x)) t :=
  (apply ℝ State x).hasFDerivAt.comp_hasDerivAt _ (h.complete.deriv_mat ..)

omit h in
lemma wedge_rhs (t : ℝ) (u x y : State) :
    let X := v.A (t,u) x
    let Y := v.A (t,u) y
    X.1.1*y.1.2 + x.1.1*Y.1.2 - (Y.1.1*x.1.2 + y.1.1*X.1.2) =
      3*(-v.k (t,u.1.1))*wedge x y := by
  simp only [A,prod_apply,add_apply,smul_apply,dy,du,coe_comp,Function.comp_apply,
    coe_fst',coe_snd',smul_eq_mul,wedge]
  rarith

lemma wedge_M (p : Phase) (t : ℝ) (x y : State) :
    wedge (v.M p t x) (v.M p t y) = wedge x y * Real.exp (3*v.age p t) := by
  let f (r : ℝ) := wedge (v.M p r x) (v.M p r y)
  have hd (r : ℝ) : HasDerivAt f (3*(-v.k (r,v.Y p r))*f r) r := by
    let d₁ z := Pot.dy.hasFDerivAt.comp_hasDerivAt r (h.deriv_M p r z)
    let d₂ z := Pot.du.hasFDerivAt.comp_hasDerivAt r (h.deriv_M p r z)
    exact (((d₁ x).mul (d₂ y)).sub ((d₁ y).mul (d₂ x))).congr_deriv
      (wedge_rhs r (v.triple p r) (v.M p r x) (v.M p r y))
  refine (exp_ode (s := p.1.1) _ (fun r _ => hd r)
    (fun r _ => (h.deriv_age p r).const_mul 3) (by simp [age_self])).trans ?_
  have hs : f p.1.1 = wedge x y := by
    unfold f M
    rw [h.complete.mat_self]
    rfl
  rw [hs]

public lemma launch_rule (b : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) {d : ℝ}
    (hb : HasDerivAt b d (t+x.1)) :
    DifferentiableAt ℝ (v.launch b t) x ∧
      (fderiv ℝ (v.launch b t) x).det =
        (d - (v.q (t+x.1,b (t+x.1)) + x.2/2)) *
          Real.exp (3*v.age ((t+x.1,b (t+x.1)),x.2) t) := by
  let F (x : ℝ × ℝ) : ℝ × State × ℝ := (t+x.1, ((b (t+x.1),x.2),0), t)
  let p := ((t+x.1,b (t+x.1)),x.2)
  have ht : HasFDerivAt (fun y => t+y.1) (fst ℝ ℝ ℝ) x := hasFDerivAt_fst.const_add t
  have hd := (h.complete.hasF (F x)).comp (f := F) x
    (ht.prodMk
      ((((hb.comp_hasFDerivAt (f := fun x => t+x.1) x
          ht).prodMk hasFDerivAt_snd).prodMk
        (hasFDerivAt_const ..)).prodMk (hasFDerivAt_const ..)))
  refine ⟨hd.fst.differentiableAt, ?_⟩
  let w := v.rhs (p.1.1,seed p)
  let X (y : ℝ × ℝ) : State := ((d*y.1,y.2),0) - y.1 • w
  have col (y : ℝ × ℝ) :
      fderiv ℝ (v.launch b t) x y = (v.M p t (X y)).1 := by
    refine (DFunLike.congr_fun hd.fst.fderiv y).trans ?_
    change (v.M p t (X y) + (0:ℝ) • _).1 = _
    rw [zero_smul,add_zero]
  rw [det_pair,col,col]
  refine (h.wedge_M p t (X (1,0)) (X (0,1))).trans ?_
  congr 1
  simp [X,wedge,w,rhs,p,seed]

end Good
end Pot

/-! ## Data by transverse intersection -/

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open ContinuousLinearMap

public lemma implicit_real [CompleteSpace E] {f : E × ℝ → ℝ} {x : E} {y d : ℝ}
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ n f (x,y)) (hz : f (x,y) = 0)
    (hd : HasDerivAt (fun t => f (x,t)) d y) (hne : d ≠ 0) :
    ∃ u : E → ℝ, ContDiffAt ℝ n u x ∧ u x = y ∧ ∀ᶠ z in 𝓝 x, f (z,u z) = 0 := by
  have hi : (fderiv ℝ (fun t => f (x,t)) y).IsInvertible := by
    rw [hd.hasFDerivAt.fderiv]
    refine .of_inverse (g := toSpanSingleton ℝ d⁻¹)
      (ContinuousLinearMap.ext fun t => ?_) (ContinuousLinearMap.ext fun t => ?_)
    · exact inv_mul_cancel_right₀ hne t
    · exact mul_inv_cancel_right₀ hne t
  obtain ⟨_,u,hu,he,-,hs,-⟩ := (hf.tendsCAt (l := pure ())).exists_implicit hn hz hi
  exact ⟨u,hu.contDiffAt,he,hs⟩

lemma Grad.implicit {f : E × ℝ → ℝ} {x : E} {y d : ℝ}
    {u : E → ℝ} {A : ℝ} (hf : Grad f (x,y) A)
    (hd : HasDerivAt (fun t => f (x,t)) d y) (hne : d ≠ 0)
    (hu : DifferentiableAt ℝ u x) (he : u x = y) (hs : ∀ᶠ z in 𝓝 x, f (z,u z) = 0) :
    Grad u x (|d|⁻¹*A) := by
  subst y
  refine ⟨hu, opNorm_le_bound _ (mul_nonneg (by positivity) hf.nonneg) fun v => ?_⟩
  let L := fderiv ℝ f (x,u x)
  let a := fderiv ℝ u x v
  have h₁ : L (0,a) = a*d :=
    DFunLike.congr_fun ((hf.diff.hasFDerivAt.comp (f := fun t => (x,t))
      (u x) (hasFDerivAt_prodMk_right ..)).unique hd.hasFDerivAt) a
  have h₂ : L (v,a) = 0 :=
    DFunLike.congr_fun ((hf.diff.hasFDerivAt.comp (f := fun z => (z,u z)) x
      ((hasFDerivAt_id _).prodMk hu.hasFDerivAt)).unique
        ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq hs)) v
  change |a| ≤ _
  rw [mul_assoc, le_inv_mul_iff₀ (abs_pos.mpr hne), mul_comm, ←abs_mul, ← h₁]
  have heq : (0,a) = (v,a) - (v,0) := Prod.ext (sub_self _).symm (sub_zero _).symm
  rw [heq,map_sub,h₂,zero_sub,abs_neg]
  simpa using hf.apply (v,0)

end

namespace Pot

@[expose] public section

/-- Pointwise transport equation. -/
structure Carries (v : Pot) (ν : ℝ) (g : Gas) (p : Phase) : Prop where
  diff : DifferentiableAt ℝ g p
  eqn : fderiv ℝ g p (v.field p) = (ν+2*v.k p.1)*g p

/-- Derivative of a section test along the ray. -/
def speed (v : Pot) (φ : Phase → ℝ) (p : Phase) : ℝ :=
  fderiv ℝ φ p (v.field p)

/-- A local germ of transported gas, described by a visit to
data d at a section φ = 0. No global uniqueness-of-hit is required. -/
structure Visit (v : Pot) (ν : ℝ) (g : Gas) (n : ℕ)
    (p : Phase) (t : ℝ) (φ d : Phase → ℝ) : Prop where
  one_le : 1 ≤ n
  hit : φ (v.fly p t) = 0
  transv : v.speed φ (v.fly p t) ≠ 0
  cd_φ : ContDiffAt ℝ n φ (v.fly p t)
  cd_d : ContDiffAt ℝ n d (v.fly p t)
  formula : ∀ᶠ w in 𝓝 (p,t), φ (v.fly w.1 w.2) = 0 →
    g w.1 = v.factor ν w.1 w.2 * d (v.fly w.1 w.2)

structure VisitCost (v : Pot) (p : Phase) (t : ℝ) (φ d : Phase → ℝ) (C : ℝ) : Prop where
  time : |t-p.1.1| ≤ C
  momentum : |p.2| ≤ C
  here : |v.q p.1| ≤ C
  there : |v.q (v.fly p t).1| ≤ C
  speed : |v.speed φ (v.fly p t)|⁻¹ ≤ C
  data : |d (v.fly p t)| ≤ C
  deriv_φ : ‖fderiv ℝ φ (v.fly p t)‖ ≤ C
  deriv_d : ‖fderiv ℝ d (v.fly p t)‖ ≤ C

variable {v : Pot} {B ν : ℝ} {g : Gas} {n : ℕ} {p : Phase} {t : ℝ} {φ d : Phase → ℝ}

lemma VisitCost.mono {C D : ℝ} (h : v.VisitCost p t φ d C) (hle : C ≤ D) :
    v.VisitCost p t φ d D :=
  ⟨h.time.trans hle,h.momentum.trans hle,h.here.trans hle,h.there.trans hle,
    h.speed.trans hle,h.data.trans hle,h.deriv_φ.trans hle,h.deriv_d.trans hle⟩

lemma Good.deriv_speed (hv : v.Good B) (h : DifferentiableAt ℝ φ (v.fly p t)) :
    HasDerivAt (fun r => φ (v.fly p r)) (v.speed φ (v.fly p t)) t :=
  h.hasFDerivAt.comp_hasDerivAt _ (hv.deriv_fly ..)

namespace Visit

variable (h : v.Visit ν g n p t φ d) (hv : v.Good B)
include h

lemma one : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast h.one_le

lemma diff_φ : DifferentiableAt ℝ φ (v.fly p t) :=
  h.cd_φ.differentiableAt (zero_lt_one.trans_le h.one).ne'

lemma diff_d : DifferentiableAt ℝ d (v.fly p t) :=
  h.cd_d.differentiableAt (zero_lt_one.trans_le h.one).ne'

lemma value : g p = v.factor ν p t * d (v.fly p t) :=
  h.formula.self_of_nhds h.hit

include hv

lemma solve {k : ℕ∞ω} (hk : 1 ≤ k) (hle : k ≤ n)
    (hf : ContDiffAt ℝ k (fun w => v.fly w.1 w.2) (p,t)) :
    ∃ u : Phase → ℝ, ContDiffAt ℝ k u p ∧ u p = t ∧
      (∀ᶠ x in 𝓝 p, φ (v.fly x (u x)) = 0) ∧
      (g =ᶠ[𝓝 p] fun x => v.factor ν x (u x) * d (v.fly x (u x))) := by
  obtain ⟨u,hu,he,hs⟩ := implicit_real hk
    ((h.cd_φ.of_le hle).comp (f := fun w : Phase × ℝ => v.fly w.1 w.2) _ hf)
    h.hit (hv.deriv_speed h.diff_φ) h.transv
  subst t
  refine ⟨u,hu,rfl,hs,?_⟩
  filter_upwards [hs, (tendsto_id.prodMk_nhds hu.continuousAt).eventually h.formula]
    with x hx h using h hx

/-- Derivative gain applies if the potential is C^j with C^j radial
derivatives along the flight. -/
lemma gain {j : ℕ} (hj : j < n)
    (hs : ∀ r ∈ uIcc p.1.1 t, v.Smooth j (r,v.Y p r)) :
    ContDiffAt ℝ (j+1:ℕ) g p := by
  have hf := hv.gain_fly hs
  have hle : ((j+1:ℕ):ℕ∞ω) ≤ n := by exact_mod_cast hj
  obtain ⟨u,hu,rfl,-,he⟩ := h.solve hv (by simp) hle hf
  exact (((hv.gain_factor ν hs).mul ((h.cd_d.of_le hle).comp
    (f := fun w : Phase × ℝ => v.fly w.1 w.2) _ hf)).comp (f := fun x => (x,u x)) _
      (contDiffAt_id.prodMk hu)).congr_of_eventuallyEq he

lemma cd : ContDiffAt ℝ 1 g p :=
  (h.gain hv (j := 0) h.one_le (fun _ _ => hv.smooth_zero _)).of_le (by simp)

lemma carries : v.Carries ν g p := by
  have he : ∀ᶠ r in 𝓝 p.1.1, v.factor ν p r * g (v.fly p r) = g p := by
    have ht : Tendsto (fun r => (v.fly p r,t)) (𝓝 p.1.1) (𝓝 (p,t)) := by
      have := (hv.deriv_fly p p.1.1).continuousAt.tendsto
      rw [fly_self] at this
      exact this.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually h.formula] with r hr
    rw [hv.fly_fly] at hr
    rw [hr h.hit, ←mul_assoc, hv.factor_mul]
    exact h.value.symm
  have hd := (h.cd hv).differentiableAt_one
  refine ⟨hd,?_⟩
  have hgp : DifferentiableAt ℝ g (v.fly p p.1.1) := by rw [fly_self]; exact hd
  have eq := ((hv.deriv_factor ν p p.1.1).mul
    (hgp.hasFDerivAt.comp_hasDerivAt _ (hv.deriv_fly ..))).unique
    ((hasDerivAt_const _ (g p)).congr_of_eventuallyEq he)
  simp only [factor_self,Y_self,Function.comp_apply,fly_self] at eq
  rarith [eq]

omit h hv in
lemma bound (ν B C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {v : Pot} {g n p t φ d},
      v.Visit ν g n p t φ d → v.Good B → v.VisitCost p t φ d C →
      |g p| ≤ M ∧ ‖fderiv ℝ g p‖ ≤ M := by
  obtain ⟨K,hK,hh⟩ := Good.grad ν B C
  let S := K*(C*K)+C*K
  refine ⟨max 0 (max (K*C) (S*max 1 (C*(C*K)))), le_max_left ..,
    fun {v g n p t φ d} h hv hc => ?_⟩
  obtain ⟨u,hu,rfl,hs,he⟩ := h.solve hv le_rfl h.one hv.cd_fly.contDiffAt
  obtain ⟨gf,-,gr,hr⟩ := hh v hv _ _ hc.time hc.momentum hc.here hc.there
  have hr' := (abs_of_pos (v.factor_pos ..)).trans_le hr
  constructor
  · rw [h.value,abs_mul]
    exact le_max_of_le_right (le_max_of_le_left
      (mul_le_mul hr' hc.data (abs_nonneg _) hK))
  · have gφ := gf.andThen ⟨h.diff_φ,hc.deriv_φ⟩ rfl
    have gu := (gφ.implicit (hv.deriv_speed h.diff_φ) h.transv
      hu.differentiableAt_one rfl hs).mono
        (mul_le_mul_of_nonneg_right hc.speed gφ.nonneg)
    have gd := gf.andThen ⟨h.diff_d,hc.deriv_d⟩ rfl
    have gg := ((Grad.id p).prodMax gu).andThen (gr.mul gd hr' hc.data) rfl
    exact le_max_of_le_right (le_max_of_le_right (gg.congr he).le)

end Visit

def timeEq (t : ℝ) (p : Phase) : ℝ := p.1.1-t

lemma speed_timeEq (v : Pot) (t : ℝ) (p : Phase) :
    v.speed (timeEq t) p = 1 :=
  DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) p).fst.fst.sub_const t).fderiv (v.field p)

lemma grad_timeEq (t : ℝ) (p : Phase) : Grad (timeEq t) p 1 :=
  (Grad.id p).fst.fst.sub_const _

lemma Visit.time (hn : 1 ≤ n) (hd : ContDiffAt ℝ n d (v.fly p t))
    (he : ∀ᶠ x in 𝓝 p, g x = v.factor ν x t * d (v.fly x t)) :
    v.Visit ν g n p t (timeEq t) d where
  one_le := hn
  hit := sub_self _
  transv := by rw [speed_timeEq]; exact one_ne_zero
  cd_φ := contDiffAt_fst.fst.sub contDiffAt_const
  cd_d := hd
  formula := by
    filter_upwards [continuousAt_fst.eventually he] with x hx ht
    rw [show x.2 = t from sub_eq_zero.mp ht]
    exact hx

lemma Visit.vacuum (v : Pot) (ν : ℝ) (hn : 1 ≤ n)
    (he : ∀ᶠ x in 𝓝 p, g x = 0) :
    v.Visit ν g n p p.1.1 (timeEq p.1.1) (fun _ => 0) :=
  .time hn contDiffAt_const (he.mono fun _ h => h.trans (mul_zero _).symm)

def edgeEq (b : ℝ → ℝ) (p : Phase) : ℝ := p.1.2-b p.1.1

lemma speed_edgeEq (v : Pot) {b : ℝ → ℝ} {a : ℝ} (hb : HasDerivAt b a p.1.1) :
    v.speed (edgeEq b) p = v.q p.1 + p.2/2 - a := by
  have i := hasFDerivAt_id (𝕜 := ℝ) p
  refine (DFunLike.congr_fun (i.fst.snd.sub (hb.comp_hasFDerivAt
    (f := fun p : Phase => p.1.1) p i.fst.fst)).fderiv (v.field p)).trans ?_
  exact congrArg (_ - ·) (mul_one a)

lemma grad_edgeEq {b : ℝ → ℝ} {a : ℝ} (hb : HasDerivAt b a p.1.1) :
    Grad (edgeEq b) p (1+|a|) :=
  (Grad.id p).fst.snd.sub (((Grad.id p).fst.fst.andThen (Grad.real hb) rfl).mono
    (mul_one _).le)

lemma Visit.edge {b : ℝ → ℝ} (hn : 1 ≤ n)
    (hit : v.Y p t = b t)
    (hb : ContDiffAt ℝ n b t)
    (transv : v.q (t,v.Y p t) + v.U p t / 2 ≠ deriv b t)
    (hd : ContDiffAt ℝ n d (v.fly p t))
    (he : ∀ᶠ w in 𝓝 (p,t), v.Y w.1 w.2 = b w.2 →
      g w.1 = v.factor ν w.1 w.2 * d (v.fly w.1 w.2)) :
    v.Visit ν g n p t (edgeEq b) d where
  one_le := hn
  hit := sub_eq_zero.mpr hit
  transv := by
    rw [speed_edgeEq v (p := v.fly p t)
      (hb.of_le (by exact_mod_cast hn)).differentiableAt_one.hasDerivAt]
    exact sub_ne_zero.mpr transv
  cd_φ := contDiffAt_fst.snd.sub
    (hb.comp (f := fun p : Phase => p.1.1) _ contDiffAt_fst.fst)
  cd_d := hd
  formula := he.mono fun _ hw e => hw (sub_eq_zero.mp e)

end

end Pot

/-! ## Direct propagation and comparison -/

@[expose] public section

namespace Pot

def residual (v : Pot) (ν : ℝ) (g : Gas) (p : Phase) : ℝ :=
  fderiv ℝ g p (v.field p) - (ν+2*v.k p.1)*g p

variable {v w : Pot} {B ν : ℝ} {g : Gas} {p : Phase} {t : ℝ}

lemma Carries.zero (h : v.Carries ν g p) : v.residual ν g p = 0 :=
  sub_eq_zero.mpr h.eqn

lemma Carries.residual_le {C δ : ℝ} (hw : w.Carries ν g p)
    (hq : |v.q p.1 - w.q p.1| ≤ δ) (hk : |v.k p.1 - w.k p.1| ≤ δ)
    (hu : |p.2| ≤ C) (hg : |g p| ≤ C) (hd : ‖fderiv ℝ g p‖ ≤ C) :
    |v.residual ν g p| ≤ (3+2*C)*C*δ := by
  have he : v.residual ν g p =
      fderiv ℝ g p (v.field p - w.field p) - 2*(v.k p.1-w.k p.1)*g p := by
    rw [residual,map_sub,hw.eqn]
    rarith
  have hC := (abs_nonneg _).trans hu
  have hδ := (abs_nonneg _).trans hq
  have hb : ‖v.field p - w.field p‖ ≤ δ + 2*δ*C := by
    refine max_le (max_le ?_ ?_) ?_
    · simp [field]; positivity
    · simpa [field] using hq.trans (le_add_of_nonneg_right
        (by positivity : 0 ≤ 2*δ*C))
    · change |-2*v.k p.1*p.2 - -2*w.k p.1*p.2| ≤ _
      rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
      norm_num
      rarith [mul_le_mul hk hu (abs_nonneg _) hδ,hδ]
  rw [he]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂ : |fderiv ℝ g p (v.field p - w.field p)| ≤ C*(δ+2*δ*C) :=
    (fderiv ℝ g p).le_of_opNorm_le_of_le hd hb
  rarith [h₂,mul_le_mul hk hg (abs_nonneg _) hδ]

namespace Good
variable (hv : v.Good B)
include hv

lemma derivative (hg : DifferentiableAt ℝ g (v.fly p t)) (ν : ℝ) :
    HasDerivAt (fun r => v.factor ν p r * g (v.fly p r))
      (v.factor ν p t * v.residual ν g (v.fly p t)) t :=
  ((hv.deriv_factor ..).mul (hg.hasFDerivAt.comp_hasDerivAt t
    (hv.deriv_fly ..))).congr_deriv (by
      rw [residual,Function.comp_apply,fly]; rarith)

lemma propagate (hg : ∀ r ∈ uIcc p.1.1 t, v.Carries ν g (v.fly p r)) :
    g p = v.factor ν p t * g (v.fly p t) := by
  obtain ⟨r,hr,he⟩ := mvt _ _ p.1.1 t
    (fun r hr => hv.derivative (hg r hr).diff ν)
  rw [(hg r hr).zero,mul_zero,zero_mul,fly_self,factor_self,one_mul] at he
  exact (sub_eq_zero.mp he).symm

/-- Compare to a second solution by tracking its residual along the
first flow. Combined with agreement at a data section, this avoids
any need to compare hit times. -/
lemma compare {C T δ : ℝ} (ht : |t-p.1.1| ≤ T)
    (h : ∀ r ∈ uIcc p.1.1 t, let z := v.fly p r
      w.Carries ν g z ∧ |v.q z.1 - w.q z.1| ≤ δ ∧ |v.k z.1 - w.k z.1| ≤ δ ∧
      |z.2| ≤ C ∧ |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C) :
    |v.factor ν p t * g (v.fly p t) - g p| ≤
      Real.exp ((|ν|+2*B)*T) * ((3+2*C)*C*δ) * |t-p.1.1| := by
  obtain ⟨r,hr,he⟩ := mvt _ _ p.1.1 t
    (fun r hr => hv.derivative (h r hr).1.diff ν)
  rw [fly_self,factor_self,one_mul] at he
  rw [he,abs_mul,abs_mul,abs_of_pos (v.factor_pos ..)]
  obtain ⟨hw,hq,hk,hu,hg,hd⟩ := h r hr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hv.factor_le ν ((abs_sub_left_of_mem_uIcc hr).trans ht))
      (hw.residual_le hq hk hu hg hd) (abs_nonneg _) (Real.exp_nonneg _))
    (abs_nonneg _)

end Good
end Pot

end

/-!
# Finite-flight limit comparisons

In trial metrics on adiabatic patches, a limited-duration flight
that stays in the patch, with z having positive standard part,
links the frozen profiles of the endpoints. The standard endpoints
have the same energy, and amplitudes correspond by frozen transport.

A useful feature: we need no homogeneous extension or extra smoothness
at horizon points; and no control of the trial metrics past the patch.
The proof shadows the flight by a solution in the frozen limit.
See CLK S4b, S5b.
-/
open Ultra

/-! ## Exact links -/

public structure Link (r : Radial) (D y z Y Z : ℝ) : Prop where
  start : 0 < z
  finish : 0 < Z
  energy : Radial.energy (r.q Y) Z = Radial.energy (r.q y) z
  ampl : r.f Y Z = Real.exp D * r.f y z

namespace Link
variable {r : Radial} {D s t : ℝ}

lemma const {f : ℝ → ℝ}
    (hd : ∀ x ∈ uIcc s t, HasDerivWithinAt f 0 (uIcc s t) x) :
    f t = f s := by
  have := convex_uIcc s t |>.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => (norm_zero (E := ℝ)).le) left_mem_uIcc right_mem_uIcc
  simpa [sub_eq_zero] using this

lemma of_ray {y z : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc s t, r.FrozenAt (y x))
    (hp : ∀ x ∈ uIcc s t, 0 < z x)
    (hy : ∀ x ∈ uIcc s t, HasDerivWithinAt y
      (D*(r.q (y x) + z x ^ 2 / 2)) (uIcc s t) x)
    (hz : ∀ x ∈ uIcc s t, HasDerivWithinAt z
      (D*(-r.k (y x)*z x)) (uIcc s t) x) :
    Link r (D*(t-s)) (y s) (z s) (y t) (z t) where
  start := hp _ left_mem_uIcc
  finish := hp _ right_mem_uIcc
  energy := const (f := fun x => Radial.energy (r.q (y x)) (z x)) fun x hx => by
    have dq := (hf x hx).dq.comp_hasDerivWithinAt x (hy x hx)
    simp only [Radial.energy,sq]
    exact ((((hz x hx).mul (hz x hx)).div_const 2).sub dq |>.fun_div (hz x hx)
      (hp x hx).ne').congr_deriv (by rw [Pi.sub_apply,Pi.mul_apply,Function.comp_apply]; rarith)
  ampl := by
    let f x := r.f (y x) (z x)
    have fd (x) (hx : x ∈ uIcc s t) :
        HasDerivWithinAt f (D*f x) (uIcc s t) x := by
      let w := (z x^2/2 + r.q (y x), -r.k (y x)*z x)
      have hxy : HasDerivWithinAt (fun a => (y a,z a)) (D • w) (uIcc s t) x := by
        unfold w
        rw [add_comm (_ / _) _]
        exact (hy x hx).prodMk (hz x hx)
      exact (((hf x hx).df _ (hp x hx)).hasFDerivAt.comp_hasDerivWithinAt
        (f := fun a => (y a,z a)) x hxy).congr_deriv (by
          rw [map_smul, (hf x hx).transport _ (hp x hx)]; rfl)
    have := const (s := s) (t := t) (f := fun x => Real.exp (D*(t-x)) * f x)
      (fun x hx => ((((((hasDerivAt_id' _).hasDerivWithinAt).const_sub t).const_mul D).exp).mul
        (fd x hx)).congr_deriv (by rarith))
    simpa only [sub_self,mul_zero,Real.exp_zero,one_mul] using this

variable {y z Y Z : ℝ}

public lemma band (h : Link r D y z Y Z) :
    Band (r.q y) z ↔ Band (r.q Y) Z := by
  rw [Band.energy_iff h.start,Band.energy_iff h.finish,h.energy]

public lemma pop (h : Link r D y z Y Z) :
    r.f y z ≠ 0 ↔ r.f Y Z ≠ 0 := by
  rw [h.ampl,mul_ne_zero_iff]
  exact (and_iff_right (Real.exp_ne_zero D)).symm

end Link

public lemma Pot.Good.link {v : Pot} {B : ℝ} {p : Phase} {t : ℝ}
    (hv : v.Good B) (hu : 0 < p.2) {r : Radial}
    (h : ∀ s ∈ uIcc p.1.1 t,
      r.FrozenAt (v.Y p s) ∧ v.q (s,v.Y p s) = r.q (v.Y p s) ∧
      v.k (s,v.Y p s) = r.k (v.Y p s)) :
    Link r (t-p.1.1) p.1.2 √p.2 (v.Y p t) √(v.U p t) := by
  have hp (s : ℝ) := (hv.U_pos p s).mpr hu
  simpa only [Pot.Y_self, Pot.U_self, one_mul] using
    Link.of_ray (D := 1) (fun s hs => (h s hs).1)
      (fun s _ => Real.sqrt_pos.mpr (hp s))
      (fun s hs => by rw [one_mul, ←(h s hs).2.1, Real.sq_sqrt (hp s).le]
                      exact (hv.deriv_Y ..).hasDerivWithinAt)
      (fun s hs => by rw [one_mul, ←(h s hs).2.2]
                      exact (hv.deriv_sqrt_U ..).hasDerivWithinAt)

public lemma Link.gas_eq {r : Radial} {D y z Y Z : ℝ}
    (h : Link r D y z Y Z) (s t : ℝ) :
    z^2 * r.pulse.gas ((s,y),z^2) =
      Real.exp (-D) * (Z^2 * r.pulse.gas ((t,Y),Z^2)) := by
  rw [←r.f_eq_pulse_gas _ h.start, ←r.f_eq_pulse_gas _ h.finish, h.ampl,
    ←mul_assoc, ←Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

public lemma Pot.Good.exact_gas {v : Pot} {B : ℝ} {p : Phase} {t : ℝ}
    (hv : v.Good B) {r : Radial}
    (h : ∀ s ∈ uIcc p.1.1 t,
      r.FrozenAt (v.Y p s) ∧ v.q (s,v.Y p s) = r.q (v.Y p s) ∧
      v.k (s,v.Y p s) = r.k (v.Y p s)) :
    r.pulse.gas p = v.factor 1 p t * r.pulse.gas (v.fly p t) := by
  obtain hu|hu := lt_or_ge 0 p.2
  · have eq := (hv.link hu h).gas_eq p.1.1 t
    rw [Real.sq_sqrt hu.le, Real.sq_sqrt ((hv.U_pos p t).mpr hu).le] at eq
    apply mul_left_cancel₀ hu.ne'
    rw [eq, ← mul_assoc, ←mul_assoc, hv.mul_factor, one_mul, neg_sub, Pot.fly]
  · have hn := not_lt.mp ((hv.U_pos p t).not.mpr hu.not_gt)
    rw [show p = (p.1,p.2) from rfl, r.pulse_vacuum _ hu, Pot.fly, r.pulse_vacuum _ hn, mul_zero]

/-! ## Shadowing scalar functions -/

namespace Shadow
variable {I : Set ℝ} {f d : Hy (ℝ → ℝ)}

lemma micro (hi : I.OrdConnected)
    (hf : Ev (∀ x ∈ I, HasDerivAt f (d x) x))
    (hd : ∀ x : Hy ℝ, Ev (x ∈ I) → d x ≲ 1)
    {t : ℝ} (ht : t ∈ I) {x : Hy ℝ} (hx : Near (𝓝[I] t) x) :
    Near (𝓝 0) (f x - f t) := by
  obtain ⟨y,hy⟩ := ev_exists.mp (show Ev (∃ y ∈ I, f x - f t = d y * (x-t)) from
    filter_all _ => by
      have him := hi.uIcc_subset ht ¡hx.mem_of_within
      obtain ⟨y,hy,he⟩ := mvt _ _ _ _ fun y hy => (¡hf) y (him hy)
      exact ⟨y,him hy,he⟩)
  obtain ⟨h₁,h₂⟩ := ev_and.mp hy
  exact ((hd y h₁).mul_nearR (hx.of_within.sub0R (.const _))).congr
    (filter_all _ => (¡h₂).symm)

lemma deriv (hi : I.OrdConnected)
    (hf : Ev (∀ x ∈ I, HasDerivAt f (d x) x))
    {F : ℝ → ℝ} (hF : ∀ x ∈ I, Near (𝓝 (F x)) (f x))
    {t D : ℝ} (ht : t ∈ I)
    (hd : ∀ x : Hy ℝ, Near (𝓝[I] t) x → Near (𝓝 D) (d x)) :
    HasDerivWithinAt F D I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hh : ∀ x : Hy ℝ, Near (𝓝[I] t) x →
      Ev (|f x - f t - (x-t)*D| ≤ ε*|x-t|) := by
    intro x hx
    obtain ⟨y,hy⟩ := ev_exists.mp (show Ev (∃ y ∈ uIcc t x, f x - f t = d y * (x-t))
      from filter_all _ => mvt _ _ _ _ fun y hy =>
        (¡hf) y (hi.uIcc_subset ht ¡hx.mem_of_within hy))
    obtain ⟨hmem,he⟩ := ev_and.mp hy
    obtain ⟨u,hu,hy⟩ := (Near.const t).exists_uIccR hx.of_within hmem
    rw [uIcc_self,mem_singleton_iff] at hu
    subst u
    have hyd := hd y (hy.within (filter_all _ =>
      hi.uIcc_subset ht ¡hx.mem_of_within ¡hmem))
    filter_upwards [he, (hyd.sub0R (.const _)).absR.ev_lt (.const ε) (by simpa)]
      with _ he hu
    rw [he,mul_comm _ D,←sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)
  obtain ⟨S,hS,h⟩ := exists_set_of_near
    (fun x => |f x - f t - (x-t)*D| ≤ ε*|x-t|) hh
  filter_upwards [hS,self_mem_nhdsWithin] with x hx hxI
  exact (((hF x hxI).sub (hF t ht)).sub
    (Near.const ((x-t)*D))).absR.le (.const _) (filter_all _ => (¡h) x hx)

end Shadow

lemma shadow_link {y z dy dz : Hy (ℝ → ℝ)} {r : Radial} {D : ℝ}
    (hy : Ev (∀ a ∈ uIcc (0:ℝ) 1, HasDerivAt y (dy a) a))
    (hz : Ev (∀ a ∈ uIcc (0:ℝ) 1, HasDerivAt z (dz a) a))
    (h : ∀ a : Hy ℝ, Ev (a ∈ uIcc (0:ℝ) 1) → ∃ Y Z,
      Near (𝓝 Y) (y a) ∧ Near (𝓝 Z) (z a) ∧ r.FrozenAt Y ∧ 0 < Z ∧
      Near (𝓝 (D*(r.q Y + Z^2/2))) (dy a) ∧ Near (𝓝 (D*(-r.k Y*Z))) (dz a))
    {Y₀ Z₀ Y₁ Z₁ : ℝ} (hy₀ : Near (𝓝 Y₀) (y 0)) (hz₀ : Near (𝓝 Z₀) (z 0))
    (hy₁ : Near (𝓝 Y₁) (y 1)) (hz₁ : Near (𝓝 Z₁) (z 1)) :
    Link r D Y₀ Z₀ Y₁ Z₁ := by
  let I := uIcc (0:ℝ) 1
  choose! Y Z hyc hzc hf hp _ _ using
    fun a (ha : a ∈ I) => h a (.of_forall ha)
  have dyb (a : Hy ℝ) (ha : Ev (a ∈ I)) : dy a ≲ 1 :=
    (h a ha).choose_spec.choose_spec.2.2.2.2.1.limitedR
  have dzb (a : Hy ℝ) (ha : Ev (a ∈ I)) : dz a ≲ 1 :=
    (h a ha).choose_spec.choose_spec.2.2.2.2.2.limitedR
  have halo (a) (ha : a ∈ I) (b : Hy ℝ) (hb : Near (𝓝[I] a) b) :
      Near (𝓝 (D*(r.q (Y a) + Z a^2/2))) (dy b) ∧
      Near (𝓝 (D*(-r.k (Y a)*Z a))) (dz b) := by
    obtain ⟨Y',Z',hy',hz',-,-,hd⟩ := h b hb.mem_of_within
    have : Y' = Y a := hy'.unique ((hyc a ha).transR
      (Shadow.micro ordConnected_uIcc hy dyb ha hb))
    have : Z' = Z a := hz'.unique ((hzc a ha).transR
      (Shadow.micro ordConnected_uIcc hz dzb ha hb))
    subst Y' Z'
    exact hd
  have hd := Link.of_ray (s := 0) (t := 1) hf hp
    (fun a ha => Shadow.deriv ordConnected_uIcc hy hyc ha (fun b hb => (halo a ha b hb).1))
    (fun a ha => Shadow.deriv ordConnected_uIcc hz hzc ha (fun b hb => (halo a ha b hb).2))
  rw [hy₀.unique (hyc _ left_mem_uIcc), hz₀.unique (hzc _ left_mem_uIcc),
      hy₁.unique (hyc _ right_mem_uIcc), hz₁.unique (hzc _ right_mem_uIcc)]
  simpa only [sub_zero, mul_one] using hd

/-! ## Adiabatic comparisons -/

namespace Pot

variable {B : ℝ} {v : Hy Pot} {p : Hy Phase} {t : Hy ℝ}

/-- Limited duration bounds. -/
public lemma age_bound (hv : Ev (v.Good B)) (ht : t-p.1.1 ≲ 1) :
    v.age p t ≲ 1 := by
  obtain ⟨_,h⟩ := ht.nearR
  exact .trans (.of_abs_le (filter_all _ =>
    ((¡hv).abs_age p t).trans (le_abs_self _))) (((Near.const B).mul h.absR).limitedR)

public lemma U_near (hv : Ev (v.Good B)) (ht : t-p.1.1 ≲ 1)
    {u : ℝ} (hu : Near (𝓝 u) p.2) :
    ∃ c : ℝ, 0 < c ∧ Near (𝓝 (u*c)) (v.U p t) := by
  obtain ⟨_,ha⟩ := (age_bound hv ht).nearR
  exact ⟨_, Real.exp_pos _, (hu.mul ((Near.const 2).mul ha).expR).congr
    (filter_all _ => ((¡hv).U_eq ..).symm)⟩

public lemma factor_near (ν : ℝ) (hv : Ev (v.Good B)) (ht : t-p.1.1 ≲ 1) :
    ∃ c : ℝ, 0 < c ∧ Near (𝓝 c) (v.factor ν p t) := by
  obtain ⟨_,ha⟩ := (age_bound hv ht).nearR
  obtain ⟨_,h⟩ := ht.nearR
  exact ⟨_, Real.exp_pos _, (((Near.const ν).mul
    (h.neg.congr (y := p.1.1-t) (filter_all _ => neg_sub ..))).add
      ((Near.const 2).mul ha)).expR⟩

end Pot

namespace Patch
variable {P : Patch} {p : Hy (ℝ → ℝ)} {W : Hy (Set (ℝ × ℝ))}
    {B : ℝ} {v : Hy Pot}

/-- Freeze a trial ray of limited duration staying in the patch,
with momentum of positive standard part. -/
public lemma Trial.link (hv : P.Trial p W B v) (hs : P.Safe)
    (hp : Slow P.route.m p)
    {a : Hy Phase} {t : Hy ℝ} {D x y z : ℝ}
    (hf : P.Frame p a.1.1 a.1.2 x y)
    (hz : 0 < z) (hu : Near (𝓝 (z^2)) a.2)
    (ht : Near (𝓝 D) (t-a.1.1))
    (hmem : Ev (∀ s ∈ uIcc a.1.1 t, v.Y a s ∈ P.box.seg (p s))) :
    ∃ Y Z, P.Frame p t (v.Y a t) x Y ∧ Near (𝓝 (Z^2)) (v.U a t) ∧
      Link (P.model x) D y z Y Z := by
  have all (s : Hy ℝ) (hr : Ev (s ∈ uIcc a.1.1 t)) :
      ∃ Y Z, P.Frame p s (v.Y a s) x Y ∧ 0 < Z ∧ Near (𝓝 (Z^2)) (v.U a s) := by
    have hs' : s-a.1.1 ≲ 1 := .trans (.of_abs_le
      (filter_all _ => abs_sub_left_of_mem_uIcc ¡hr)) ht.limitedR
    obtain ⟨Y,hY⟩ := P.frame_at
      (hp.freeze P.route.m_ne hf.near_p hs') (filter_all _ => (¡hmem) _ ¡hr)
    obtain ⟨c,hc,hc'⟩ := Pot.U_near hv.good hs' hu
    have hpos : 0 < z^2*c := by positivity
    exact ⟨Y,_,hY, Real.sqrt_pos.mpr hpos, by rwa [Real.sq_sqrt hpos.le]⟩
  obtain ⟨Y,Z,hY,hZ,hZ'⟩ := all t (.of_forall right_mem_uIcc)
  refine ⟨Y,Z,hY,hZ',?_⟩
  let s : Hy (ℝ → ℝ) := fun r => a.1.1 + r*(t-a.1.1)
  have ds : Ev (∀ r, HasDerivAt s (t-a.1.1) r) :=
    filter_all _ => fun r =>
      (((hasDerivAt_id' r).mul_const _).const_add _).congr_deriv (one_mul _)
  refine shadow_link (y := fun r => v.Y a (s r)) (z := fun r => √(v.U a (s r)))
    (filter_all _ => fun r _ => ((¡hv.good).deriv_Y a (s r)).scomp r ((¡ds) r))
    (filter_all _ => fun r _ => ((¡hv.good).deriv_sqrt_U a (s r)).scomp r ((¡ds) r))
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have hr' : Ev (s r ∈ uIcc a.1.1 t) := by
      filter_upwards [hr] with _ hr
      rw [uIcc_of_le zero_le_one] at hr
      exact pathTime_mem _ _ ⟨_,hr⟩
    obtain ⟨yr,zr,hyr,hzr,hur⟩ := all (s r) hr'
    have hzr' := hur.sqrtR
    rw [Real.sqrt_sq hzr.le] at hzr'
    exact ⟨yr,zr,hyr.near_y,hzr',hyr.frozen hs,hzr,
      ht.mul ((hv.near_q hyr).add (hur.div (.const 2) (by norm_num))),
      ht.mul ((hv.near_k hyr).neg.mul hzr')⟩
  · simpa [s,Pot.Y_self] using hf.near_y
  · simpa [s,Pot.U_self,Real.sqrt_sq hz.le] using hu.sqrtR
  · simpa [s] using hY.near_y
  · simpa [s,Real.sqrt_sq hZ.le] using hZ'.sqrtR

end Patch

public lemma Link.transfer {r : Radial} {D y z Y Z : ℝ}
    (h : Link r D y z Y Z)
    {v : Hy Pot} {B : ℝ} {p : Hy Phase} {t d : Hy ℝ}
    (hv : Ev (v.Good B))
    (hu : Near (𝓝 (z^2)) p.2)
    (ht : Near (𝓝 D) (t-p.1.1))
    (hU : Near (𝓝 (Z^2)) (v.U p t))
    (hd : Near (𝓝 (r.pulse.gas ((0,Y),Z^2))) d) :
    Near (𝓝 (r.pulse.gas ((0,y),z^2))) (v.factor 1 p t * d) := by
  have eq := h.gas_eq 0 0
  have hz := sq_pos_of_pos h.start
  rw [← mul_div_cancel_left₀ (r.pulse.gas _) hz.ne', eq]
  refine ((ht.neg.expR.mul (hU.mul hd)).div hu hz.ne').congr ?_
  filter_upwards [hv,hu.ev_pos hz] with _ hv hp
  rw [div_eq_iff hp.ne', mul_comm _ p.2, ← mul_assoc, ←mul_assoc, hv.mul_factor,
    one_mul, neg_sub]

/-! ## Finite-flight comparison for contraction -/

@[expose] public section

structure Density (g : ℝ → ℝ) (Z C : ℝ) : Prop where
  cont : Continuous g
  support : ∀ u, g u ≠ 0 → u ∈ Ioo 0 Z
  bound : ∀ u, |g u| ≤ C

namespace Density

variable {g h : ℝ → ℝ} {C Z : ℝ}

lemma mono (hg : Density g Z C) {Z' C' : ℝ} (hZ : Z ≤ Z') (hC : C ≤ C') :
    Density g Z' C' :=
  ⟨hg.cont, fun u hu => Ioo_subset_Ioo le_rfl hZ (hg.support u hu),
    fun u => (hg.bound u).trans hC⟩

lemma nonneg (hg : Density g Z C) : 0 ≤ C := (abs_nonneg _).trans (hg.bound 0)

lemma zero (Z : ℝ) (hC : 0 ≤ C) : Density (fun _ => 0) Z C :=
  ⟨continuous_const, fun _ h => (h rfl).elim, fun _ => (abs_zero.le.trans hC)⟩

lemma lip (hg : Density g Z C) (hh : Density h Z C) (hZ : 0 ≤ Z)
    {δ : ℝ} (hd : ∀ u, |g u - h u| ≤ δ) (n : ℕ) :
    |Pulse.moment n g - Pulse.moment n h| ≤ Z^n * Z * C * δ := by
  rw [Pulse.moment_eq_interval _ _ hZ hg.support,
    Pulse.moment_eq_interval _ _ hZ hh.support,
    ← sub_div, ← intervalIntegral.integral_sub
      (f := fun u => u^n*g u^2) (g := fun u => u^n*h u^2)
      (((continuous_id.pow _).mul (hg.cont.pow _)).intervalIntegrable ..)
      (((continuous_id.pow _).mul (hh.cont.pow _)).intervalIntegrable ..)]
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (by norm_num)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (E := ℝ) (C := Z^n*((C+C)*δ)) ?_).trans ?_
  · intro u hu
    rw [←mul_sub, sq_sub_sq, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    rw [uIoc_of_le hZ] at hu
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_of_pos hu.1).trans_le hu.2) n)
      (mul_le_mul ((abs_add_le ..).trans (add_le_add (hg.bound u) (hh.bound u)))
        (hd u) (abs_nonneg _) (add_nonneg hg.nonneg hg.nonneg))
      (by positivity) (by positivity)
  · rw [sub_zero, abs_of_nonneg hZ]
    rarith

lemma abs_le (hg : Density g Z C) (hZ : 0 ≤ Z) (n : ℕ) :
    |Pulse.moment n g| ≤ Z^n * Z * C * C := by
  simpa [Pulse.moment] using hg.lip (zero Z hg.nonneg) hZ (δ := C)
    (fun u => by simpa using hg.bound u) n

end Density

/-- Uniform bounds for finite transport in a union of sections. -/
structure Controlled (D : Box) (S : Set ℝ) (v : Pot) (ν : ℝ) (g : Gas)
    (C : ℝ) : Prop where
  carries {s y : ℝ} : s ∈ S → y ∈ D.seg s → ∀ u, v.Carries ν g ((s,y),u)
  support {s y : ℝ} : s ∈ S → y ∈ D.seg s → ∀ u, g ((s,y),u) ≠ 0 → u ∈ Ioo 0 C
  bound {s y : ℝ} : s ∈ S → y ∈ D.seg s → ∀ u,
    |g ((s,y),u)| ≤ C ∧ ‖fderiv ℝ g ((s,y),u)‖ ≤ C

/-- Points with nonzero gas have a flight to agreement with a second gas field.
The weight along each such flight must be controlled. -/
def Meets (D : Box) (S : Set ℝ) (L C : ℝ) (v : Pot) (g h : Gas) : Prop :=
  ∀ p : Phase, p.1.1 ∈ S → p.1.2 ∈ D.seg p.1.1 → g p ≠ 0 →
    ∃ t, |t-p.1.1| ≤ C ∧ g (v.fly p t) = h (v.fly p t) ∧
      ∀ r ∈ uIcc p.1.1 t, r ∈ S ∧ v.Y p r ∈ D.seg r ∧
        D.weight L r (v.Y p r) ≤ 2*D.weight L p.1.1 p.1.2

variable {D : Box} {S : Set ℝ} {v w : Pot} {B ν C L δ : ℝ} {g h : Gas} {s y : ℝ}

lemma Paired.symm (hp : Paired D L δ v w) : Paired D L δ w v where
  nonneg := hp.nonneg
  anchor s := (hp.anchor s).symm
  weighted _ _ hy := (abs_sub_comm ..).trans_le (hp.weighted _ _ hy)
  outside _ _ := (abs_sub_comm ..).trans_le (hp.outside ..)

namespace Controlled

lemma density (hg : Controlled D S v ν g C) (hs : s ∈ S) (hy : y ∈ D.seg s) :
    Density (fun u => g ((s,y),u)) C C :=
  ⟨continuous_iff_continuousAt.mpr fun u =>
    (hg.carries hs hy u).diff.continuousAt.comp
      (f := fun u => ((s,y),u)) (continuousAt_const.prodMk continuousAt_id),
    hg.support hs hy, fun u => (hg.bound hs hy u).1⟩

lemma mono (hg : Controlled D S v ν g C) {C' : ℝ} (hc : C ≤ C') :
    Controlled D S v ν g C' :=
  ⟨hg.carries, fun hs hy u hu => Ioo_subset_Ioo le_rfl hc (hg.support hs hy u hu),
    fun hs hy u => ⟨(hg.bound hs hy u).1.trans hc,(hg.bound hs hy u).2.trans hc⟩⟩

private def K (B ν C : ℝ) : ℝ :=
  Real.exp ((|ν|+2*B)*C) * ((3+2*C)*C*2)*C

private lemma single (hD : D.Regular) (hL : 1 ≤ L) (hc : 0 ≤ C)
    (hv : v.Good B) (hw : w.Good B) (hg : Controlled D S v ν g C)
    (hh : Controlled D S w ν h C) (hm : Meets D S L C v g h)
    (hp : Paired D L δ v w) (p : Phase) (hs : p.1.1 ∈ S)
    (hy : p.1.2 ∈ D.seg p.1.1) (hn : g p ≠ 0) :
    |g p - h p| ≤ K B ν C * δ * D.weight L p.1.1 p.1.2 := by
  obtain ⟨t,ht,he,path⟩ := hm p hs hy hn
  have val (r) (hr : r ∈ uIcc p.1.1 t) : g p = v.factor ν p r * g (v.fly p r) :=
    hv.propagate (fun a ha => by
      obtain ⟨ha,hy,-⟩ := path a (uIcc_subset_uIcc left_mem_uIcc hr ha)
      exact hg.carries ha hy _)
  rw [val t right_mem_uIcc, he]
  let z := D.weight L p.1.1 p.1.2
  refine (hv.compare (w := w) (δ := δ*(2*z)) (C := C) ht ?_).trans ?_
  · intro r hr
    obtain ⟨hs,hy,hz⟩ := path r hr
    have hm := hg.support hs hy _ (right_ne_zero_of_mul
      (ne_of_eq_of_ne (val r hr).symm hn))
    exact ⟨hh.carries hs hy _,
      (hp.q hv hw hD (zero_lt_one.trans_le hL) hy).trans
        (mul_le_mul_of_nonneg_left ((div_le_self (D.weight_pos ..).le hL).trans hz)
          hp.nonneg),
      (hp.weighted _ _ hy).trans (mul_le_mul_of_nonneg_left hz hp.nonneg),
      (abs_of_pos hm.1).trans_le hm.2.le, hh.bound hs hy _⟩
  · have hz : 0 < z := D.weight_pos ..
    have hδ := hp.nonneg
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    unfold K z
    rarith

/-- Closing the Comparison contract. Width and all flight bounds may
be large, but should be fixed before choosing the weight rate. -/
def Sufficient (B ν C η L : ℝ) : Prop :=
  ∀ {D : Box}, D.Regular → (∀ s, D.width s ≤ C) →
    ∀ {S} {v w : Pot} {g h}, v.Good B → w.Good B →
      Controlled D S v ν g C → Controlled D S w ν h C →
      Meets D S L C v g h → Meets D S L C w h g →
      ∀ {δ}, Paired D L δ v w → ∀ s ∈ S,
        ∀ y ∈ D.seg s, ∀ f, Test f → ∀ n : ℕ, n ≤ 1 →
          |∫ r in D.a s..y, f r * (y-r) ^ (1-n) * (μ g n s r - μ h n s r)| ≤
            η * δ * D.weight L s y

lemma sufficient (B ν : ℝ) (hc : 1 ≤ C) {η : ℝ} (he : 0 < η) :
    ∀ᶠ L in atTop, Sufficient B ν C η L := by
  let k := K B ν C
  let R := C * (C*C*C*k)
  have hc' := zero_le_one.trans hc
  have hk : 0 ≤ k := by unfold k K; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (R/η)] with L hL hlo
  intro D hD hd S v w g h hv hw hg hh hm hm' δ hp s hs y hy f hf n hn
  have hδ := hp.nonneg
  have hpos := zero_lt_one.trans_le hL
  refine (Box.abs_integral_le_weight hpos (mul_nonneg hR hδ) ?_).trans ?_
  · intro r hr
    have hr := hD.subset hy hr
    have wz := D.weight_pos L s r
    have hμ := (hg.density hs hr).lip (hh.density hs hr) hc'
      (δ := k*δ*D.weight L s r) (fun u => by
        by_cases h1 : g ((s,r),u) = 0
        · by_cases h2 : h ((s,r),u) = 0
          · rw [h1,h2,sub_self,abs_zero]
            positivity
          · exact (abs_sub_comm ..).trans_le
              (single hD hL hc' hw hv hh hg hm' hp.symm _ hs hr h2)
        · exact single hD hL hc' hv hw hg hh hm hp _ hs hr h1) n
    rw [abs_mul, abs_mul, abs_pow]
    have pow {m : ℕ} (hle : m ≤ 1) : C^m ≤ C :=
      (pow_le_pow_right₀ hc hle).trans (pow_one _).le
    have hpow : |y-r|^(1-n) ≤ C :=
      (pow_le_pow_left₀ (abs_nonneg _) ((Box.width_ge hy hr).trans (hd s)) _).trans
        (pow (Nat.sub_le ..))
    refine (mul_le_mul (mul_le_mul (hf.small _) hpow (by positivity) zero_le_one)
      hμ (abs_nonneg _) (by positivity)).trans ?_
    unfold R
    rarith [mul_le_mul_of_nonneg_right (pow hn)
      (by positivity : 0 ≤ C*C*C*(k*δ*D.weight L s r))]
  · rw [←mul_div_assoc, div_le_iff₀ hpos]
    rarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hlo)
      (mul_nonneg hδ (D.weight_pos L s y).le)]

lemma Sufficient.compare {η : ℝ} (hL : Sufficient B ν C η L)
    (hD : D.Regular) (hd : ∀ s, D.width s ≤ C)
    (hv : v.Good B) (hw : w.Good B)
    (hg : Controlled D univ v ν g C) (hh : Controlled D univ w ν h C)
    (hm : Meets D univ L C v g h) (hm' : Meets D univ L C w h g)
    (hp : Paired D L δ v w) :
    Comparison D L η δ g h :=
  fun s => hL hD hd hv hw hg hh hm hm' hp s (mem_univ _)

end Controlled

/-! ## Gradient bounds for nonnegative gas and traces -/

lemma bound_of_pop {M : ℝ} (hM : 0 ≤ M) {p : Phase}
    (hn : ∀ᶠ q in 𝓝 p, 0 ≤ g q)
    (hb : g p ≠ 0 → |g p| ≤ M ∧ ‖fderiv ℝ g p‖ ≤ M) :
    |g p| ≤ M ∧ ‖fderiv ℝ g p‖ ≤ M := by
  by_cases h : g p = 0
  · have hm : IsLocalMin g p := hn.mono fun _ hn => h.trans_le hn
    rw [hm.fderiv_eq_zero,h,norm_zero,abs_zero]
    exact ⟨hM,hM⟩
  · exact hb h

lemma Grad.traceGas {b : ℝ → ℝ} {a u : ℝ} (hg : Grad g ((s,b s),u) C)
    (hb : HasDerivAt b a s) :
    Grad (traceGas g b) (s,u) (C*max (max 1 (|a| * 1)) 1) :=
  let i := Grad.id (s,u)
  ((i.fst.prodMax (i.fst.andThen (Grad.real hb) rfl)).prodMax i.snd).andThen hg rfl

end

public lemma LimitedDiff.trace {g : Hy Gas} {b : Hy (ℝ → ℝ)}
    (hb : Ev (Differentiable ℝ b)) (hb' : ∀ s : Hy ℝ, deriv b s ≲ 1)
    (hg : Ev (∀ s u, DifferentiableAt ℝ g ((s,b s),u)))
    (hg' : ∀ s u : Hy ℝ, ‖fderiv ℝ g ((s,b s),u)‖ ≲ 1) :
    LimitedDiff (traceGas g b) := by
  intro s u
  obtain ⟨_,h₁⟩ := (hg' s u).nearR
  obtain ⟨_,h₂⟩ := (hb' s).nearR
  exact .trans (.of_le (filter_all _ => norm_nonneg _) (filter_all _ =>
    (Grad.traceGas ⟨(¡hg) s u, le_rfl⟩ ((¡hb) s).hasDerivAt).le))
    (h₁.mul (((Near.const 1).max (h₂.absR.mul (.const 1))).max (.const 1))).limitedR

public lemma Patch.limited_edge {P : Patch} {p : Hy (ℝ → ℝ)} {g : Hy Gas}
    (hp : Slow P.route.m p)
    (hg : Ev (∀ s u, DifferentiableAt ℝ g ((s,P.edge (p s)),u)))
    (hg' : ∀ s u : Hy ℝ, ‖fderiv ℝ g ((s,P.edge (p s)),u)‖ ≲ 1) :
    LimitedDiff (traceGas g (fun s => P.edge (p s))) :=
  .trace (filter_all _ =>
      (P.cd_edge.comp ¡hp.cd).differentiable P.route.m_ne)
    (fun s => (P.deriv_edge hp s).limitedR) hg hg'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

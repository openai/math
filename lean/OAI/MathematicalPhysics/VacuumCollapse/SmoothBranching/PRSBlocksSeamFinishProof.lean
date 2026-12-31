module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish.Finish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish.Estimates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Regularity boost for the seam construction

PRS I.D.
Proof of `Finish.BootAPI` and `Finish.FlowAPI`.

* Travel through limits
* Gaining the gas jet
* Bootstrap the strip and interpolate

## Travel through limits

If the coefficients and spatial derivatives converge in C^n along a ray,
the ray flow converges in C^(n+1), also in the times. We extend
`Adia.Flow` to convergence as follows.

* Convergence of path without derivatives, even at n=0: use C^1 convergence
  of the Volterra residual in **path only**, with the other parameters
  moving. Local inversion through limits takes care of the solution itself.
* With derivatives, also use the existing joint Volterra result.
* Then use the tangent formula for the flow.

This part also records some identities and the linearization on an
equilibrium radial ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff FastInstances

section
namespace Sphere.Adia.CompleteV

/-! ### Convergence through limits -/

open ContinuousLinearMap
open scoped unitInterval

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {l : Filter ι} {v : ι → ℝ × E → E} {A : ι → ℝ × E → E →L[ℝ] E}
  {v₀ : ℝ × E → E} {A₀ : ℝ × E → E →L[ℝ] E} {n : ℕ}

local notation "P" => ode univ
local notation "B" => ℝ × E × ℝ
local notation "H" => C(I, E)

attribute [local irreducible] pathTrack pathPrimitive nemCLM

def linear (F : ℝ × E → E →L[ℝ] E) (z : B × H) : H →L[ℝ] H :=
  pathVolterra ((z.1.2.2 - z.1.1) • jac F z.1 z.2)

lemma residual_deriv (h : CompleteV v₀ A₀) (p : B) (γ : H) :
    HasFDerivAt (fun δ => pathResidual v₀ (p,δ)) (linear A₀ (p,γ)) γ := by
  unfold pathResidual linear pathVolterra
  exact ((hasFDerivAt_id _).sub ((pathPrimitive (E := E)).hasFDerivAt.comp γ
    ((h.hasF_nem p γ).const_smul (p.2.2 - p.1)))).sub_const (pathConstL I p.2.1)

lemma linear_conv {z : B × H}
    (ha : ∀ r, TendsCAt n l A A₀ (pathTrack z r)) :
    TendsCAt n l (fun i => linear (A i)) (linear A₀) z := by
  have ht := (pathTrack (E := E)).contDiff.contDiffAt.tendsCAt.andThen
    (.nem ha (by simp))
  have hj := ht.clm (G := H →L[ℝ] H) nemCLM
  exact tendsCAt_fixed.sub (tendsCAt_fixed.clm_comp
    ((tendsCAt_fst.snd.snd.sub tendsCAt_fst.fst).smul hj))

variable {s t : ℝ} {x : E}
variable (hi : ∀ᶠ i in l, CompleteV (v i) (A i)) (h : CompleteV v₀ A₀)
  (hv : ∀ u ∈ uIcc s t, TendsCAt n l v v₀ (u,(P v₀).flow s x u))
  (ha : ∀ u ∈ uIcc s t, TendsCAt n l A A₀ (u,(P v₀).flow s x u))

include hi h hv ha

lemma path_tend {p : ι → B} (hp : Tendsto p l (𝓝 (s,x,t))) :
    Tendsto (fun i => (P (v i)).flowPath (p i)) l (𝓝 ((P v₀).flowPath (s,x,t))) := by
  let γ := (P v₀).flowPath (s,x,t)
  have hz : pathResidual v₀ ((s,x,t),γ) = 0 :=
    h.good.pathResidual_flowPath h.lives (fun _ _ => h.vc.continuousAt)
  have hw := (tendsCAt_const hp).prodMk (tendsCAt_id (x := γ) (n := n))
  have hd := hw.andThen (linear_conv (h.good.along_pathTrack h.lives ha))
  have ht := hw.andThen (tendsCAt_pathResidual (by simp)
    (h.good.along_pathTrack h.lives hv))
  have hr := TendsCAt.succ_of_hasFDerivAt
    (f := fun i δ => pathResidual (v i) (p i,δ))
    (f₀ := fun δ => pathResidual v₀ ((s,x,t),δ)) ht.tendsto
    ((tendsto_fst.eventually hi).mono fun _ hh => hh.residual_deriv ..)
    (.of_forall fun _ => h.residual_deriv ..) hd
  have he := hr.map_eq (by simp) (by rw [(h.residual_deriv ..).fderiv]; exact h.vol_inv _)
  rw [hz] at he
  intro U hU
  have : ∀ᶠ z : ι × H in l ×ˢ 𝓝 0, z.2 = 0 → (P (v z.1)).flowPath (p z.1) ∈ U := by
    rw [← he, eventually_map]
    filter_upwards [tendsto_fst.eventually hi, tendsto_snd hU] with ⟨i,δ⟩ hh hδ eq
    have hpath := hh.good.flowPath_eq_of_residual eq
      (fun _ => ⟨mem_univ _, hh.vc.continuousAt⟩)
    exact hpath.2.symm ▸ hδ
  exact ((tendsto_id.prodMk tendsto_const_nhds).eventually this).mono fun _ hh => hh rfl

lemma path_conv : TendsCAt n l
    (fun i => (P (v i)).flowPath) (P v₀).flowPath (s,x,t) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero]
    exact .zero (path_tend (l := l ×ˢ 𝓝 (s,x,t)) (A := fun z => A z.1) (v := fun z => v z.1)
      (tendsto_fst.eventually hi) h
      (fun _ hu => (hv _ hu).reindex tendsto_fst)
      (fun _ hu => (ha _ hu).reindex tendsto_fst) tendsto_snd)
      ((tendsto_fst.eventually hi).mono fun _ hh => hh.continuous_path.continuousAt)
      (.of_forall fun _ => h.continuous_path.continuousAt)
  | succ n =>
    exact (h.good.tendsCAt_flowPath (D' := fun _ => univ) h.lives
      (hi.mono fun _ hh => hh.good) (by simp) (by simp) (by simp) hv).1

lemma mat_conv :
    TendsCAt n l (fun i => mat (v i) (A i)) (mat v₀ A₀) (s,x,t) := by
  have hc : TendsCAt n l (fun i => vol (v i) (A i)) (vol v₀ A₀) (s,x,t) :=
    (tendsCAt_id.prodMk (path_conv hi h hv ha)).andThen
      (linear_conv (h.good.along_pathTrack h.lives ha))
  have hd : ContDiffAt ℝ n inverse (vol v₀ A₀ (s,x,t)) := by
    obtain ⟨e, he⟩ := h.vol_inv (s,x,t)
    rw [← he]
    exact contDiffAt_map_inverse _
  exact tendsCAt_fixed.clm_comp ((hc.andThen hd.tendsCAt).clm_comp tendsCAt_fixed)

theorem gain_conv :
    TendsCAt (n+1 : ℕ) l (fun i => (P (v i)).flowMap) (P v₀).flowMap (s,x,t) := by
  have hf : TendsCAt n l (fun i => (P (v i)).flowMap) (P v₀).flowMap (s,x,t) :=
    ((path_conv hi h hv ha).clm (G := E) (ContinuousMap.evalCLM ℝ 1)).congr
      ((tendsto_fst.eventually hi).mono fun _ hh => hh.good.flowPath_one hh.lives)
      (.of_forall fun _ => h.good.flowPath_one h.lives)
  have ht := (tendsCAt_snd.snd.prodMk hf).andThen (hv t right_mem_uIcc)
  have hs := hv s left_mem_uIcc
  rw [Evolution.flow_self] at hs
  have hstart := ((tendsCAt_fst (p := (s,x,t))).prodMk tendsCAt_snd.fst).andThen hs
  have hc : TendsCAt n l (fun i => tangent (v i) (A i)) (tangent v₀ A₀) (s,x,t) :=
    ((mat_conv hi h hv ha).clm_comp (tendsCAt_fixed.sub
      (hstart.clm (smulRightL ℝ B E _)))).add (ht.clm (smulRightL ℝ B E _))
  rw [Nat.cast_add, Nat.cast_one]
  exact .succ_of_hasFDerivAt hf.tendsto
    ((tendsto_fst.eventually hi).mono fun _ hh => hh.hasF _)
    (.of_forall h.hasF) hc

end Sphere.Adia.CompleteV
end

section
namespace PRS.Seam.Finish

open Sphere Sphere.Adia
open Sphere.Adia.Pot ContinuousLinearMap

/-! ### Travel -/

/-- All outputs, including age. -/
def travel (v : Pot) (w : Phase × ℝ) : State :=
  ((v.Y w.1 w.2, v.U w.1 w.2), v.age w.1 w.2)

lemma travel_eq (v : Pot) (w : Phase × ℝ) :
    travel v w = (ode univ v.rhs).flowMap (w.1.1.1, seed w.1, w.2) := by
  rw [travel, Y_triple, U_triple, age_triple]
  rfl

def Nice (v : Pot) : Prop := ∃ K, v.Good K

lemma clProd {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} {l : Filter ι} {n : ℕ∞ω} {x : E}
    {f : ι → E → F →L[ℝ] G} {f₀ : E → F →L[ℝ] G}
    {g : ι → E → F →L[ℝ] H} {g₀ : E → F →L[ℝ] H}
    (hf : TendsCAt n l f f₀ x) (hg : TendsCAt n l g g₀ x) :
    TendsCAt n l (fun i y => (f i y).prod (g i y)) (fun y => (f₀ y).prod (g₀ y)) x :=
  (hf.prodMk hg).andThen
    (prodL (𝕜 := ℝ) (E := F) (F := G) (G := H) ℝ).contDiff.contDiffAt.tendsCAt

lemma field_conv {ι : Type*} {l : Filter ι} {v : ι → Pot} {v₀ : Pot}
    {n : ℕ} {w : ℝ × State}
    (h : TendsCAt n l (coords ∘ v) (coords v₀) (w.1,w.2.1.1)) :
    TendsCAt n l (rhs ∘ v) v₀.rhs w ∧ TendsCAt n l (A ∘ v) v₀.A w := by
  have hc := ((tendsCAt_fst (p := w)).prodMk tendsCAt_snd.fst.fst).andThen h
  have hk := hc.snd.fst
  have hu := (tendsCAt_snd (p := w) (n := n) (l := l)).fst.snd
  have hK := hc.snd.snd.smul (tendsCAt_fixed (c := dy))
  exact ⟨((hc.fst.add (hu.div tendsCAt_fixed (by norm_num))).prodMk
      ((tendsCAt_fixed.mul hk).mul hu)).prodMk hk.neg,
    clProd (clProd ((hk.neg.smul tendsCAt_fixed).add tendsCAt_fixed)
      (((tendsCAt_fixed.mul hk).smul tendsCAt_fixed).add
        (hu.smul ((tendsCAt_fixed (c := (-2:ℝ))).smul hK)))) hK.neg⟩

lemma Nice.complete {v : Pot} (h : Nice v) : CompleteV v.rhs v.A :=
  h.elim fun _ g => g.complete

lemma travel_conv {ι : Type*} {l : Filter ι} {v : ι → Pot} {v₀ : Pot}
    {n : ℕ} {z : Phase} {t : ℝ}
    (hi : ∀ᶠ i in l, Nice (v i)) (h : Nice v₀)
    (hc : ∀ r ∈ uIcc z.1.1 t, TendsCAt n l (coords ∘ v) (coords v₀) (r,v₀.Y z r)) :
    TendsCAt (n+1 : ℕ) l (travel ∘ v) (travel v₀) (z,t) := by
  simp only [Y_triple] at hc
  have hfield r hr := field_conv (w := (r,v₀.triple z r)) (hc r hr)
  have hf := CompleteV.gain_conv (hi.mono fun _ g => g.complete) h.complete
    (x := seed z) (fun _ hr => (hfield _ hr).1) (fun _ hr => (hfield _ hr).2)
  have hs := (((tendsCAt_fst (p := (z,t))).fst.fst).prodMk
    (((tendsCAt_fst.fst.snd.prodMk tendsCAt_fst.snd).prodMk tendsCAt_fixed).prodMk
      tendsCAt_snd)).andThen hf
  exact hs.congr (.of_forall fun _ => (travel_eq ..).symm)
    (.of_forall fun _ => (travel_eq ..).symm)

variable {v : Pot}

lemma Nice.unique {g : ℝ → State} {s t : ℝ} (h : Nice v)
    (hg : (g s).2 = 0)
    (hd : ∀ r ∈ uIcc s t, HasDerivAt g (v.rhs (r,g r)) r) :
    travel v (((s,(g s).1.1),(g s).1.2),t) = g t := by
  have he : seed ((s,(g s).1.1),(g s).1.2) = g s := Prod.ext rfl hg.symm
  rw [travel_eq, he]
  exact h.complete.good.eq_of_sol isPreconnected_uIcc
    (fun r hr => ⟨mem_univ _, (hd _ hr).hasDerivWithinAt⟩)
    left_mem_uIcc right_mem_uIcc

/-! #### Time translation -/

def shift (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (c + x.1,x.2)

def stamp (c : ℝ) (z : Phase) : Phase := (shift c z.1,z.2)

def slide (v : Pot) (c : ℝ) : Pot :=
  ⟨v.q ∘ shift c, v.k ∘ shift c, v.ky ∘ shift c⟩

lemma Nice.slide_ok (h : Nice v) (c : ℝ) : Nice (slide v c) := by
  obtain ⟨K, g⟩ := h
  have hs : Continuous (shift c) := (continuous_const.add continuous_fst).prodMk continuous_snd
  exact ⟨K, g.cont_q.comp hs, g.cont_k.comp hs, g.cont_ky.comp hs,
    fun s => g.dq (c+s), fun s => g.dk (c+s), fun _ => g.bound_k _, fun _ => g.bound_ky _⟩

lemma travel_self (v : Pot) (z : Phase) : travel v (z,z.1.1) = seed z := by
  rw [travel, Y_self, U_self, age_self]; rfl

lemma Nice.travel_deriv (h : Nice v) (z : Phase) (t : ℝ) :
    HasDerivAt (fun r => travel v (z,r)) (v.rhs (t, travel v (z,t))) t := by
  simp only [travel_eq]
  exact h.complete.good.hasDerivAt h.complete.lives

lemma Nice.slide_travel (h : Nice v) (c : ℝ) (z : Phase) (t : ℝ) :
    travel (slide v c) (z,t) = travel v (stamp c z,c+t) := by
  let g r := travel v (stamp c z,c+r)
  have he : g z.1.1 = seed z := travel_self v (stamp c z)
  have := (h.slide_ok c).unique (t := t) (g := g) (s := z.1.1)
    (by rw [he]; rfl)
    (fun r _ => ((h.travel_deriv (stamp c z) (c+r)).scomp r
      ((hasDerivAt_id' r).const_add c)).congr_deriv (one_smul ..))
  rwa [he] at this

lemma Nice.slide_Y (h : Nice v) (c : ℝ) (z : Phase) (t : ℝ) :
    (slide v c).Y z t = v.Y (stamp c z) (c+t) :=
  congrArg (fun x => x.1.1) (h.slide_travel c z t)

/-! ### Linearization -/

open Sphere.Adia.CompleteV Real

structure Root (v : Pot) (y k : ℝ) : Prop where
  nice : Nice v
  q : ∀ s, v.q (s,y) = 0
  rate : ∀ s, v.k (s,y) = -k

def point (s y : ℝ) : Phase := ((s,y),0)

namespace Root

variable {y k : ℝ} (h : Root v y k)
include h

lemma rest (s t : ℝ) : travel v (point s y,t) = ((y,0),k*(t-s)) := by
  refine h.nice.unique (g := fun r => ((y,0),k*(r-s))) (by simp) ?_
  intro r _
  simp only [rhs, h.q, h.rate, zero_div, add_zero, mul_zero, neg_neg]
  exact ((hasDerivAt_const r y).prodMk (hasDerivAt_const r (0:ℝ))).prodMk
    ((((hasDerivAt_id' r).sub_const s).const_mul k).congr_deriv (mul_one _))

lemma cost (s t : ℝ) : v.factor 1 (point s y) t = exp (-(1-2*k)*(t-s)) := by
  have a : v.age (point s y) t = k*(t-s) := congrArg Prod.snd (h.rest s t)
  rw [factor, a, point]
  congr 1
  dsimp
  ring

omit h in
lemma scalar {f : ℝ → ℝ} {a : ℝ} (hd : ∀ r, HasDerivAt f (a*f r) r)
    (s t : ℝ) : f t = f s * exp (a*(t-s)) :=
  exp_ode (b := fun r => a*(r-s)) _ (fun r _ => hd r)
    (fun r _ => by simpa only [mul_one] using
      (((hasDerivAt_id' r).sub_const s).const_mul a)) (by simp)

lemma triangular (s t : ℝ) (x : State) :
    let p := mat v.rhs v.A (s,((y,0),0),t) x
    p.1.2 = x.1.2 * exp (2*k*(t-s)) ∧
    2*k*p.1.1 - p.1.2 = (2*k*x.1.1-x.1.2) * exp (k*(t-s)) ∧
    (x.1.2 = 0 → p.1.1 = x.1.1 * exp (k*(t-s))) := by
  let F r := mat v.rhs v.A (s,((y,0),0),r) x
  have init : F s = x := by unfold F; rw [h.nice.complete.mat_self]; rfl
  have hd r : HasDerivAt (fun t => (F t).1)
      (k*(F r).1.1 + 2⁻¹*(F r).1.2, 2*k*(F r).1.2) r := by
    have he := h.rest s r
    rw [travel_eq] at he
    change (ode univ v.rhs).flow s ((y,0),0) r = _ at he
    have d := h.nice.complete.deriv_mat s ((y,0),0) r
    rw [he] at d
    have dx := d.clm_apply (hasDerivAt_const r x)
    rw [map_zero, add_zero] at dx
    have dd : HasDerivAt (fun t => (F t).1)
        (-v.k (r,y)*(F r).1.1 + 2⁻¹*(F r).1.2,
         -2*v.k (r,y)*(F r).1.2 + 0*(-2*(v.ky (r,y)*(F r).1.1))) r := dx.fst
    rwa [h.rate, neg_neg, neg_mul_neg, zero_mul, add_zero] at dd
  have d1 r : HasDerivAt (fun t => (F t).1.1) _ r := (hd r).fst
  have d2 r : HasDerivAt (fun t => (F t).1.2) _ r := (hd r).snd
  have second r := scalar d2 s r
  simp only [init] at second
  refine ⟨second _, ?_, fun hz => ?_⟩
  · have := scalar (a := k) (fun r => (((d1 r).const_mul (2*k)).sub (d2 r)).congr_deriv
      (by dsimp; ring)) s t
    rwa [Pi.sub_apply, Pi.sub_apply, init] at this
  · have := scalar (a := k) (fun r => (d1 r).congr_deriv (by simp [second, hz])) s t
    rwa [init] at this

lemma horizon (s t : ℝ) :
    HasDerivAt (fun x => v.Y ((s,x),0) t) (exp (k*(t-s))) y := by
  have dg : HasDerivAt (fun x => (((x,0),0) : State)) ((1,0),0) y :=
    ((hasDerivAt_id' y).prodMk (hasDerivAt_const y (0:ℝ))).prodMk (hasDerivAt_const y (0:ℝ))
  have d := (h.nice.complete.hasF_mat s t ((y,0),0)).comp_hasDerivAt y dg
  simp only [Y_triple]
  rw [← one_mul (exp _), ← (h.triangular s t ((1,0),0)).2.2 rfl]
  exact d.fst.fst

end Root

/-- Time-slice return map used in jet trapping. -/
def step (v : Pot) (s t : ℝ) (z : Phase) : Phase :=
  ((s,v.Y z t),v.U z t)

lemma Nice.step_deriv (h : Nice v) (s t : ℝ) (z d : Phase) :
    let j := ((d.1.2,d.2),0) - d.1.1 • v.rhs (z.1.1,seed z)
    let m := mat v.rhs v.A (z.1.1,seed z,t) j
    fderiv ℝ (step v s t) z d = ((0,m.1.1),m.1.2) := by
  have dg : HasFDerivAt (𝕜 := ℝ) (fun x : Phase => (x.1.1,((x.1.2,x.2),(0:ℝ)),t)) _ z :=
    hasFDerivAt_fst.fst.prodMk
      (((hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd).prodMk
        (hasFDerivAt_const (0:ℝ) z)).prodMk (hasFDerivAt_const t z))
  have dd := (h.complete.hasF _).comp z dg
  have dd' : HasFDerivAt (step v s t) _ z :=
    (((hasFDerivAt_const s z).prodMk dd.fst.fst).prodMk dd.fst.snd).congr_of_eventuallyEq
      (.of_forall fun x => by rw [step, Y_triple, U_triple]; rfl)
  intro j m
  rw [dd'.fderiv]
  let a := m + (0:ℝ) • v.rhs (t,v.triple z t)
  change ((0,a.1.1),a.1.2) = _
  rw [show a = m by unfold a; rw [zero_smul, add_zero]]

namespace Root

variable {y k : ℝ} (h : Root v y k)
include h

lemma step_fixed (s t : ℝ) : step v s t (point s y) = point s y :=
  congrArg (fun x : State => ((s,x.1.1),x.1.2)) (h.rest s t)

lemma step_bound (hk : 0 < k) {s t : ℝ} (ht : s ≤ t) :
    ‖fderiv ℝ (step v s t) (point s y)‖ ≤ (1+k⁻¹)*exp (2*k*(t-s)) := by
  refine opNorm_le_bound _ (by positivity) fun d => ?_
  rw [h.nice.step_deriv]
  let j := ((d.1.2,d.2),0) - d.1.1 • v.rhs (s,((y,0),0))
  let m := mat v.rhs v.A (s,((y,0),0),t) j
  have jy : |j.1.1| ≤ ‖d‖ := by
    simp only [j, rhs, h.q, zero_div, add_zero, Prod.fst_sub, Prod.smul_fst, smul_zero,
      sub_zero]
    exact (le_max_right ..).trans (le_max_left ..)
  have ju : |j.1.2| ≤ ‖d‖ := by
    simp only [j, rhs, mul_zero, Prod.snd_sub, Prod.fst_sub, Prod.smul_fst, Prod.smul_snd,
      smul_zero, sub_zero]
    exact le_max_right ..
  let D := exp (2*k*(t-s))
  have hD : 0 < D := exp_pos _
  have hsmall : exp (k*(t-s)) ≤ D :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht))
  obtain ⟨h2, h1, -⟩ := h.triangular s t j
  have hu : |m.1.2| ≤ ‖d‖ * D := by
    rw [h2, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_right ju hD.le
  change max (max |(0:ℝ)| |m.1.1|) |m.1.2| ≤ (1+k⁻¹)*D*‖d‖
  rw [abs_zero]
  refine max_le (max_le (by positivity) ?_) (hu.trans ?_)
  · apply le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
    rw [← abs_of_pos (by positivity : 0 < 2*k), ← abs_mul]
    rw [← sub_add_cancel (2*k*m.1.1) m.1.2, h1]
    rw [abs_of_pos (by positivity : 0 < 2*k)]
    calc
      _ ≤ (2*k*‖d‖ + ‖d‖)*D + ‖d‖*D := by
        refine (abs_add_le ..).trans (add_le_add ?_ hu)
        rw [abs_mul, abs_of_pos (exp_pos _)]
        refine mul_le_mul ((abs_sub ..).trans (add_le_add ?_ ju))
          hsmall (exp_pos _).le (by positivity)
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2*k)]
        gcongr
      _ = _ := by field_simp; ring
  · rarith [show 0 ≤ k⁻¹*D*‖d‖ by positivity]

/-- A time large enough for the trapped-jet argument. -/
lemma cheap (s : ℝ) (j : ℕ) (hk : 0 < k) (hj : 2*((j:ℝ)+1)*k < 1) :
    ∃ T D a : ℝ, 0 < T ∧ 1 ≤ D ∧
      |v.factor 1 (point s y) (s+T)| < a ∧
      ‖fderiv ℝ (step v s (s+T)) (point s y)‖ < D ∧
      2^j * a * (j.factorial * D^j) ≤ 1/2 := by
  let K := 1+k⁻¹
  let r := -(1-2*k) + j*(2*k)
  have hr : r < 0 := by unfold r; rarith [hj]
  let C := 2^j * 2 * ((j.factorial : ℝ) * (K+1)^j)
  have ht : Tendsto (fun T => C * exp (r*T)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using tendsto_const_nhds (x := C) |>.mul
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr))
  obtain ⟨T, hT, tiny⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨T, (K+1)*exp (2*k*T), 2*exp (-(1-2*k)*T), hT, ?_, ?_, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (by have : 0 < K := by unfold K; positivity
          linarith)
      (one_le_exp (by positivity))
  · rw [h.cost, add_sub_cancel_left, abs_of_pos (exp_pos _)]
    exact lt_two_mul_self (exp_pos _)
  · apply (h.step_bound hk (le_add_of_nonneg_right hT.le)).trans_lt
    rw [add_sub_cancel_left]
    exact mul_lt_mul_of_pos_right (lt_add_one _) (exp_pos _)
  · apply le_trans _ tiny
    apply le_of_eq
    rw [mul_pow, ← exp_nat_mul,
      show r*T = -(1-2*k)*T + j * (2*k*T) by unfold r; ring, exp_add]
    unfold C
    ring

end Root

lemma Nice.horizon_move (h : Nice v) {H : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt H (v.q (r,H r)) r) (s t : ℝ) :
    v.Y (point s (H s)) t = H t := by
  let w r := -v.k (r,H r)
  have cw : Continuous w :=
    ((h.elim fun _ g => g.cont_k).comp
      (continuous_id.prodMk (continuous_iff_continuousAt.mpr fun r =>
        (hd r).continuousAt))).neg
  let g r : State := ((H r,0), ∫ x in s..r, w x)
  have : travel v (point s (H s),t) = g t := by
    refine h.unique (g := g) (by simp [g]) (fun r _ => ?_)
    simp only [g, rhs, zero_div, add_zero, mul_zero]
    exact ((hd r).prodMk (hasDerivAt_const r (0:ℝ))).prodMk
      (intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable _ _)
        (cw.stronglyMeasurableAtFilter _ _) cw.continuousAt)
  exact congrArg (fun p => p.1.1) this

lemma Nice.coords_cont (h : Nice v) : Continuous (coords v) :=
  h.elim fun _ g => g.cont_q.prodMk (g.cont_k.prodMk g.cont_ky)

/-! ### Interface -/

lemma translated {ι : Type*} {l : Filter ι} {v : ι → Pot} {v₀ : Pot} {c : ι → ℝ}
    (hi : ∀ᶠ i in l, Nice (v i)) (h : Nice v₀)
    (hc : ∀ x, Tendsto (fun z => coords (v z.1) (shift (c z.1) z.2))
      (l ×ˢ 𝓝 x) (𝓝 (coords v₀ x)))
    (w : Phase × ℝ) :
    TendsCAt 1 l (fun i => fly (v i) (c i)) (fun z => (v₀.Y z.1 z.2, v₀.age z.1 z.2)) w := by
  let V i := slide (v i) (c i)
  have gi : ∀ᶠ i in l, Nice (V i) := hi.mono fun _ g => g.slide_ok _
  have hz x : TendsCAt (0:ℕ) l (coords ∘ V) (coords v₀) x := by
    rw [Nat.cast_zero]
    exact .zero (hc x)
      ((tendsto_fst.eventually gi).mono fun _ g => g.coords_cont.continuousAt)
      (.of_forall fun _ => h.coords_cont.continuousAt)
  have ht := travel_conv (z := w.1) (t := w.2) gi h (fun _ _ => hz _)
  norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add] at ht
  exact (ht.fst.fst.prodMk ht.snd).congr
    ((tendsto_fst.eventually hi).mono fun _ g =>
      congrArg (fun x => (x.1.1,x.2)) (g.slide_travel ..)) (.of_forall fun _ => rfl)

open Ultra in
public theorem makeFlow : FlowAPI where
  gain {v v₀ _ c} hi h hc :=
    translated (v := @v) (c := @c) hi ⟨_, h⟩ fun x =>
      (tendsto_prod_near (fun y => coords v (shift c y)) _).mpr (hc x)
  horizon h q k := Root.horizon ⟨⟨_, h⟩, q, k⟩
  unique {v _ y u a s t} h ha hd := by
    have H : Nice v := ⟨_, h⟩
    have e := H.unique (g := fun r => ((y r, u r), a r)) ha
      (t := t) (fun r hr =>
        let ⟨i,j,k⟩ := hd r hr
        (i.prodMk j).prodMk k)
    exact ⟨congrArg (fun z => z.1.1) e.symm, congrArg (fun z => z.1.2) e.symm,
      congrArg Prod.snd e.symm⟩

end PRS.Seam.Finish
end

/-!
## Gaining the gas jet

* `Window`: induction hypothesis on the metric and trace with
  translates. `Window.away` gives gas jet convergence of the next order
  except on the radial trapped ray.
* `Basic.local_gain`: static case, using the future regularity to finish.
* `Window.gain` for past translates: apply the trapped jet argument.
-/

section
namespace PRS.Seam.Finish.Cap

open Sphere Sphere.Adia

variable {c : Cap} {n j : ℕ}

def V (c : Cap) := slide c.v
def G (c : Cap) (a : ℝ) : Phase → ℝ := c.p.gas ∘ stamp a
def trace (g : Phase → ℝ) (x : ℝ × ℝ) := g ((x.1,0),x.2)

lemma Basic.nice (h : c.Basic n) : Nice c.v := h.good

lemma Basic.niceV (h : c.Basic n) (a : ℝ) : Nice (c.V a) :=
  h.nice.slide_ok a

lemma nh {x : ℝ × ℝ} (h : x.2 ∈ c.J) : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.2 ∈ c.J :=
  continuous_snd.continuousAt (isOpen_Ioo.mem_nhds h)

lemma nhG {z : Phase} (h : z.1.2 ∈ c.J) : ∀ᶠ y : Phase in 𝓝 z, y.1.2 ∈ c.J :=
  continuous_fst.continuousAt (nh h)

lemma Basic.positive (h : c.Basic n) {a : ℝ} {z : Phase} (hz : z.1.2 ∈ c.J)
    (hne : c.G a z ≠ 0) : 0 < z.2 :=
  h.support.elim fun _ g => (g (a+z.1.1) _ hz z.2 hne).1

lemma Basic.transport (h : c.Basic n) (a : ℝ) (z : Phase) (t : ℝ) :
    c.G a z = (c.V a).factor 1 z t * c.G a ((c.V a).fly z t) := by
  have e := h.nice.slide_travel a z t
  simp only [travel, Prod.mk.injEq] at e
  obtain ⟨⟨ey, eu⟩, ed⟩ := e
  change c.p.gas (stamp a z) = _ * c.p.gas _
  rw [h.trans _ (a+t)]
  simp only [V, Pot.factor, Pot.fly, ey, eu, ed]
  rw [show (stamp a z).1.1 = a+z.1.1 from rfl, add_sub_add_left_eq_sub]
  rfl

def Fields (c : Cap) (j : ℕ) (l : Filter ℝ) (v : Pot) : Prop :=
  ∀ x : ℝ × ℝ, x.2 ∈ c.J → TendsCAt j l (coords ∘ c.V) (coords v) x

structure Window (c : Cap) (n j : ℕ) (l : Filter ℝ)
    (v : Pot) (g : Phase → ℝ) (H : ℝ → ℝ) : Prop where
  cap : c.Basic n
  nice : Nice v
  horizon : ∀ s,
    Tendsto (fun z => c.H (z.1 + z.2)) (l ×ˢ 𝓝 s) (𝓝 (H s))
  pointwise : ∀ z : Phase, z.1.2 ∈ c.J → Tendsto (fun a => c.G a z) l (𝓝 (g z))
  trans : ∀ z : Phase, z.1.2 ∈ c.J → 0 < z.2 → ∀ t, v.Y z t = 0 →
    g z = v.factor 1 z t * g (v.fly z t)
  low : ∀ x, TendsCAt (0:ℕ) l (coords ∘ c.V) (coords v) x
  fields : c.Fields j l v
  seam : ∀ x, TendsCAt (j+1 : ℕ) l (trace ∘ c.G) (trace g) x

variable {l : Filter ℝ} {v : Pot} {g : Phase → ℝ} {H : ℝ → ℝ}

namespace Window

variable (w : c.Window n j l v g H)
include w

lemma ray {z : Phase} {t : ℝ} (h : ∀ r ∈ uIcc z.1.1 t, v.Y z r ∈ c.J) :
    TendsCAt (j+1 : ℕ) l (travel ∘ c.V) (travel v) (z,t) :=
  travel_conv (.of_forall w.cap.niceV) w.nice (fun _ hr => w.fields _ (h _ hr))

variable {z : Phase}

lemma active (hz : z.1.2 ∈ c.J) (hoff : z ≠ point z.1.1 (H z.1.1))
    (hf : ∃ᶠ p in l ×ˢ 𝓝 z, c.G p.1 p.2 ≠ 0) : 0 < z.2 := by
  have hp : Tendsto Prod.snd (l ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hf' := hf.and_eventually (hp.eventually (nhG hz))
  have hu : 0 ≤ z.2 :=
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hp.snd_nhds
      (hf'.mono fun _ h => (w.cap.positive h.2 h.1).le)
  obtain hu | hu := hu.lt_or_eq
  · exact hu
  obtain ⟨B, hb⟩ := w.cap.cone
  have hh := (w.horizon _).comp (tendsto_fst.prodMk hp.fst_nhds.fst_nhds)
  have hbound : |z.1.2 - H z.1.1| ≤ B * √z.2 :=
    le_of_tendsto_of_tendsto_of_frequently (hp.fst_nhds.snd_nhds.sub hh).abs
      (tendsto_const_nhds.mul hp.snd_nhds.sqrt)
      (hf'.mono fun _ h => hb _ _ _ h.2 h.1)
  rw [← hu, Real.sqrt_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hbound
  exact (hoff (Prod.ext (Prod.ext rfl hbound) hu.symm)).elim

omit w in
lemma freq_pick {α : Type*} {f : Filter α} {P : α → ℝ → Prop}
    {K : Set ℝ} (hk : IsCompact K) (hf : ∃ᶠ i in f, ∃ t ∈ K, P i t) :
    ∃ t ∈ K, ∃ᶠ q in f ×ˢ 𝓝 t, P q.1 q.2 := by
  by_contra! h
  have hp := hk.eventually_all (p := fun i t => ¬P i t)
    h
  exact hf (hp.mono fun _ g ⟨t, ht, hP⟩ => g t ht hP)

lemma hit (hz : z.1.2 ∈ c.J) (hu : 0 < z.2)
    (hf : ∃ᶠ p in l ×ˢ 𝓝 z, c.G p.1 p.2 ≠ 0) :
    ∃ t, v.Y z t = 0 ∧ ∀ r ∈ uIcc z.1.1 t, v.Y z r ∈ c.J := by
  obtain ⟨a, ha, h⟩ := w.cap.hit
  obtain ⟨ε, hε, hε'⟩ := exists_between hu
  obtain ⟨T, hT⟩ := h ε hε
  let P (p : ℝ × Phase) (d : ℝ) :=
    (c.V p.1).Y p.2 (p.2.1.1+d) = 0 ∧
    ∀ r ∈ uIcc p.2.1.1 (p.2.1.1+d),
      (c.V p.1).Y p.2 r ∈ Icc a (max p.2.1.2 0)
  have hP : ∃ᶠ p in l ×ˢ 𝓝 z, ∃ d ∈ Icc (-T) T, P p d := by
    refine (hf.and_eventually (tendsto_snd.eventually ((nhG hz).and
      (continuous_snd.continuousAt.eventually (le_mem_nhds hε'))))).mono ?_
    rintro ⟨b,x⟩ ⟨hg, hx, hεx⟩
    obtain ⟨t, ht, he, hb⟩ := hT (b+x.1.1) _ _ hx hεx hg
    refine ⟨_, abs_le.mp ht, ?_⟩
    simp only [P,V,w.cap.nice.slide_Y]
    have e : b + (x.1.1 + (t-(b+x.1.1))) = t := by ring
    rw [e]
    refine ⟨he, fun r hr => hb _ ?_⟩
    rw [← e]
    simpa only [mem_uIcc, add_le_add_iff_left] using hr
  obtain ⟨d, -, hd⟩ := freq_pick isCompact_Icc hP
  let L := (l ×ˢ 𝓝 z) ×ˢ 𝓝 d
  have hx : Tendsto (fun p => p.1.2) L (𝓝 z) := tendsto_fst.snd
  have hs := hx.fst_nhds.fst_nhds
  have ht := hs.add tendsto_snd
  have move {r : ℝ} {f : (ℝ × Phase) × ℝ → ℝ} (hr : Tendsto f L (𝓝 r)) :
      Tendsto (fun p => (c.V p.1.1).Y p.1.2 (f p)) L (𝓝 (v.Y z r)) := by
    have hmv := (travel_conv (z := z) (t := r) (.of_forall w.cap.niceV) w.nice
      (fun _ _ => w.low _)).fst.fst.tendsto.comp
      (tendsto_fst.fst.prodMk (hx.prodMk_nhds hr))
    exact hmv
  refine ⟨z.1.1+d, tendsto_nhds_unique_of_frequently_eq (move ht)
    tendsto_const_nhds (hd.mono fun _ h => h.1), ?_⟩
  intro r hr
  rw [← range_pathTime] at hr
  obtain ⟨u, rfl⟩ := hr
  let f (p : (ℝ × Phase) × ℝ) := pathTime p.1.2.1.1 (p.1.2.1.1+p.2) u
  have hm := move (f := f) (r := pathTime z.1.1 (z.1.1+d) u)
    (hs.add (tendsto_const_nhds.mul (ht.sub hs)))
  exact ⟨ha.trans_le (le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hm
      (hd.mono fun _ h => (h.2 _ (pathTime_mem _ _ u)).1)),
    lt_of_le_of_lt (le_of_tendsto_of_tendsto_of_frequently hm
      (hx.fst_nhds.snd_nhds.max tendsto_const_nhds)
      (hd.mono fun _ h => (h.2 _ (pathTime_mem _ _ u)).2))
      (max_lt hz.2 w.cap.zero.2)⟩

variable [l.NeBot]

lemma transverse {t : ℝ} (hu : 0 < z.2) (he : v.Y z t = 0) :
    (fderiv ℝ (v.Y z) t).IsInvertible := by
  obtain ⟨b, hb, hq⟩ := w.cap.seam
  rw [w.cap.q] at hq
  have hlim := (w.low (t,0)).fst.tendsto_apply tendsto_const_nhds
  have hp : 0 < v.q (t,0) :=
    hb.trans_le (ge_of_tendsto hlim (.of_forall fun _ => hq _))
  obtain ⟨_, hv⟩ := w.nice
  rw [(hv.deriv_Y z t).hasFDerivAt.fderiv, he]
  let d := v.q (t,0) + v.U z t / 2
  have hd : d ≠ 0 := (add_pos hp (half_pos ((hv.U_pos ..).mpr hu))).ne'
  exact .of_inverse (g := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹)
    (ContinuousLinearMap.ext fun x => inv_mul_cancel_right₀ hd x)
    (ContinuousLinearMap.ext fun x => mul_inv_cancel_right₀ hd x)

omit w [l.NeBot] in
lemma cost_conv {t : ℝ} (ht : TendsCAt j l (travel ∘ c.V) (travel v) (z,t)) :
    TendsCAt j l (fun a x => (c.V a).factor 1 x.1 x.2) (fun x => v.factor 1 x.1 x.2) (z,t) :=
  ((tendsCAt_fixed.mul (tendsCAt_fst.fst.fst.sub tendsCAt_snd)).add
    (tendsCAt_fixed.mul ht.snd)).post Real.contDiff_exp.contDiffAt

lemma away (hz : z.1.2 ∈ c.J) (hoff : z ≠ point z.1.1 (H z.1.1)) :
    TendsCAt (j+1 : ℕ) l c.G g z := by
  by_cases hf : ∀ᶠ p in l ×ˢ 𝓝 z, c.G p.1 p.2 = 0
  · refine tendsCAt_fixed.congr (hf.mono fun _ h => h.symm) ?_
    obtain ⟨_, ha, _, hx, h⟩ := eventually_prod_iff.mp hf
    exact (hx.and (nhG hz)).mono fun x hx =>
      tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (w.pointwise _ hx.2)
        (ha.mono fun _ hy => (h hy hx.1).symm)
  have hf := not_eventually.mp hf
  have hu := w.active hz hoff hf
  obtain ⟨t, he, hJ⟩ := w.hit hz hu hf
  have ht := w.ray hJ
  obtain ⟨f,f₀,hf,hf₀,ha,hb,-⟩ := ht.fst.fst.exists_implicit (by simp) he (w.transverse hu he)
  subst t
  have hc := (cost_conv ht).mul
    ((tendsCAt_snd.prodMk ht.fst.snd).andThen (w.seam _))
  refine ((tendsCAt_id.prodMk hf).andThen hc).congr (ha.mono fun ⟨a,x⟩ h => ?_) ?_
  · have hnow := w.cap.transport a x (f a x)
    change (c.V a).Y x (f a x) = 0 at h
    rw [Pot.fly, h] at hnow
    exact hnow.symm
  · filter_upwards [hb, nhG hz, continuous_snd.continuousAt.eventually (lt_mem_nhds hu)]
      with x h hx hp
    have hnow := w.trans x hx hp (f₀ x) h
    rw [Pot.fly, show v.Y x _ = _ from h] at hnow
    exact hnow.symm

end Window

/-! ### Regularity on a single cap -/

lemma stationary {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ∞ω} {f : ℝ → E → F} {g : E → F} {x : E}
    (he : f 0 = g) (hg : ContDiffAt ℝ m g x) :
    TendsCAt m (pure 0) f g x :=
  hg.tendsCAt.congr ((tendsto_fst.eventually
    (show ∀ᶠ a in pure 0, g = f a from eventually_pure.mpr he.symm)).mono
      fun _ h => congrFun h _) (.of_forall fun _ => rfl)

lemma shift_zero (x : ℝ × ℝ) : shift 0 x = x := by rw [shift, zero_add]

lemma G_zero (c : Cap) : c.G 0 = c.p.gas := by
  funext z; simp only [G, stamp, shift_zero, Function.comp_apply]

lemma V_zero (c : Cap) : c.V 0 = c.v := by
  rw [V, slide, show shift 0 = id from funext shift_zero]
  rfl

namespace Basic

variable (h : c.Basic n)
include h

lemma hd' (s : ℝ) : HasDerivAt c.H (c.v.q (s,c.H s)) s :=
  h.q ▸ h.hd s

lemma window (hj : j ≤ n) (hc : c.Fields j (pure 0) c.v) :
    c.Window n j (pure 0) c.v c.p.gas c.H := by
  refine ⟨h, h.nice, ?_, ?_, fun z _ _ t _ => h.trans z t, ?_, hc, ?_⟩
  · intro s
    have hlim : Tendsto (fun z => z.1+z.2) (pure 0 ×ˢ 𝓝 s) (𝓝 (0+s)) :=
      (tendsto_fst.mono_right (pure_le_nhds _)).add tendsto_snd
    rw [zero_add] at hlim
    exact (h.hd' s).continuousAt.tendsto.comp hlim
  · intro z _
    exact tendsto_const_nhds.congr' (eventually_pure.mpr (congrFun c.G_zero.symm z))
  · intro x
    apply stationary (congrArg coords c.V_zero)
    rw [Nat.cast_zero]
    exact (contDiff_zero.mpr h.nice.coords_cont).contDiffAt
  · intro x
    exact stationary (congrArg trace c.G_zero)
      (h.traces.gas.cd.contDiffAt.of_le (by exact_mod_cast (by omega : j+1 ≤ n+3)))

lemma local_gain (hj : j ≤ n) (hc : c.Fields j (pure 0) c.v)
    (z : Phase) (hz : z.1.2 ∈ c.J) :
    TendsCAt (j+1 : ℕ) (pure 0) c.G c.p.gas z := by
  have w := h.window hj hc
  by_cases hoff : z ≠ point z.1.1 (c.H z.1.1)
  · exact w.away hz hoff
  have he r : c.v.Y z r = c.H r := by
    rw [not_ne_iff.mp hoff]
    exact h.nice.horizon_move h.hd' _ _
  obtain ⟨t, late⟩ := h.late.exists
  have hJ r : c.v.Y z r ∈ c.J := he r ▸ h.H r
  have ht := w.ray (z := z) (t := t) (fun r _ => hJ r)
  have hp : TendsCAt (j+1 : ℕ) (pure 0) c.G c.p.gas (c.v.fly z t) :=
    stationary c.G_zero ((late _ (hJ t) _).of_le
      (by exact_mod_cast Nat.add_le_add_right hj 1))
  have hm := (Window.cost_conv ht).mul
    (((tendsCAt_snd.prodMk ht.fst.fst).prodMk ht.fst.snd).andThen hp)
  exact ((tendsCAt_id.prodMk tendsCAt_fixed).andThen hm).congr
    (.of_forall fun _ => (h.transport ..).symm)
    (.of_forall fun _ => (h.trans ..).symm)

end Basic

/-! ### Past translations -/

lemma G_cont {a : ℝ} {z : Phase}
    (hc : ContDiffAt ℝ j c.p.gas (stamp a z)) :
    TendsCAt j (𝓝 a) c.G (c.G a) z :=
  ((((tendsCAt_const tendsto_id).add tendsCAt_fst.fst).prodMk tendsCAt_fst.snd).prodMk
    tendsCAt_snd).post hc

lemma Basic.step_transport (h : c.Basic n) (s T a : ℝ) (z : Phase) :
    c.G a z = (c.V a).factor 1 z (s+T) *
      c.G (a+T) (step (c.V a) s (s+T) z) := by
  rw [h.transport a z (s+T)]
  simp only [G, Pot.fly, stamp, step, shift, Function.comp_apply,
    show a+(s+T) = a+T+s by ring]

/-- Fill in the radial ray also for past convergence. -/
lemma Window.gain {y k : ℝ}
    (w : c.Window n j atBot v g (fun _ => y))
    (reg : ∀ z : Phase, z.1.2 ∈ c.J → ContDiffAt ℝ (j+1 : ℕ) c.p.gas z)
    (smooth : ∀ s, ContDiffAt ℝ (j+1 : ℕ) g (point s y))
    (zero : ∀ s i, i ≤ j+1 → iteratedFDeriv ℝ i g (point s y) = 0)
    (root : Root v y k) (hk : 0 < k) (hj : 2*(((j+1:ℕ):ℝ)+1)*k < 1)
    (z : Phase) (hz : z.1.2 ∈ c.J) :
    TendsCAt (j+1 : ℕ) atBot c.G g z := by
  generalize hs : z.1.1 = s
  by_cases hne : z ≠ point s y
  · exact w.away hz (hs.symm ▸ hne)
  obtain rfl := not_ne_iff.mp hne
  obtain ⟨T, D, a, hT, hD, ha, hd, tiny⟩ := root.cheap s _ hk hj
  obtain ⟨K, hK, hKn, hsub⟩ := exists_compact_subset (x := point s y)
    ((show IsOpen c.J from isOpen_Ioo).preimage continuous_fst.snd) hz
  rw [mem_interior_iff_mem_nhds] at hKn
  have ht := w.ray (z := point s y) (t := s+T)
    (fun r _ => by
      rw [show v.Y _ _ = y from congrArg (fun u => u.1.1) (root.rest s r)]
      exact hz)
  have hp : TendsCAt (j+1 : ℕ) atBot (fun b => step (c.V b) s (s+T))
      (step v s (s+T)) (point s y) :=
    (tendsCAt_id.prodMk tendsCAt_fixed).andThen
      ((tendsCAt_fixed.prodMk ht.fst.fst).prodMk ht.fst.snd)
  have hm := (tendsCAt_id.prodMk tendsCAt_fixed).andThen (Window.cost_conv ht)
  have hf := root.step_fixed s (s+T)
  refine Trap.close (smooth _) (zero _) ?_
    (hK.inter_right (isClosed_eq continuous_fst.fst (continuous_const (y := s))))
    (fun _ x hx => G_cont (reg _ (@hsub x hx.1))) ?_ hT ?_ hp hm hf hD ha hd tiny
  · exact (tendsto_snd.eventually (nhG hz)).mono fun _ h =>
      (G_cont (reg _ h)).contDiffAt
  · intro x hx hne
    exact w.away (hsub hx.1) (hx.2.symm ▸ hne)
  · have hl := hp.tendsto
    rw [hf] at hl
    exact (hl.eventually hKn).mono fun _ h =>
      ⟨⟨h,rfl⟩, .of_forall (w.cap.step_transport s T _)⟩

open Real

lemma bounded_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (h : BoundedJet n f) (m : ℝ → E) (x : E) :
    Fast.Controls x n (fun a y => f (m a + y)) := by
  obtain ⟨C, hb⟩ := h.bound
  refine ⟨C, (norm_nonneg _).trans (hb n le_rfl x), .of_forall fun _ =>
    ⟨h.cd.contDiffAt.comp _ (contDiffAt_const.add contDiffAt_id), ?_⟩⟩
  rw [jnorm_le_iff]
  intro i hi
  rw [iteratedFDeriv_comp_add_left]
  exact hb i hi _

namespace Past

variable {r : Radial} {y : ℝ} (p : c.Past n r v y) (h : c.Basic n)
include p

lemma fast {E : Type} [NormedAddCommGroup E]
    {x : E} {w : E → ℝ × ℝ} (hw : ContinuousAt w x) (hx : (w x).2 ∈ c.J)
    {A : ℝ → E → ℝ}
    (bound : ∀ (a : ℝ) (z : E), (w z).2 ∈ c.J → ∀ δ, 0 < δ →
      Low c.p r (a+(w z).1) (w z).2 δ →
      (∀ u, |c.p.f (shift a (w z)) u - r.pulse.f (shift a (w z)) u| ≤ δ) → A a z ≤ δ) :
    Fast x A := by
  obtain ⟨σ, hs, hp⟩ := p.exponential
  apply Fast.mk (C := exp (σ*((w x).1+1))) hs
  have ht : Tendsto (fun z => (w z.2).1) ((atBot : Filter ℝ) ×ˢ 𝓝 x) (𝓝 (w x).1) :=
    hw.fst.tendsto.comp tendsto_snd
  filter_upwards [(tendsto_fst.atBot_add ht).eventually hp,
    tendsto_snd.eventually (hw.eventually (nh hx)),
    ht.eventually (ge_mem_nhds (lt_add_one _))] with z hz hx hle
  refine (bound _ _ hx _ (exp_pos _) (hz _ hx).1 (hz _ hx).2).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by rarith [mul_le_mul_of_nonneg_left hle hs.le])

omit p in
lemma limit_zero {r : Radial} {z : Phase} (hz : z.2 ≤ 0) : r.pulse.gas z = 0 := by
  simp [Radial.pulse, Real.sqrt_eq_zero_of_nonpos hz]

include h

lemma gas_fast {E : Type} [NormedAddCommGroup E]
    {x : E} {w : E → Phase} (hw : ContinuousAt w x) (hx : (w x).1.2 ∈ c.J) :
    Fast x (fun a z => |(w z).2| * ‖c.G a (w z) - r.pulse.gas (w z)‖) := by
  refine p.fast hw.fst hx (fun a z hz δ hd _ hf => ?_)
  rcases le_or_gt (w z).2 0 with hn|hu
  · rw [limit_zero hn, show c.G a (w z) = 0 from by_contra fun hne =>
      hn.not_gt (h.positive hz hne), sub_zero, norm_zero, mul_zero]
    exact hd.le
  specialize hf (√(w z).2)
  rw [Pulse.f, Pulse.f, ite_eq_left (sqrt_pos.mpr hu), ite_eq_left (sqrt_pos.mpr hu),
    sq_sqrt hu.le, ← mul_sub, abs_mul] at hf
  exact hf

lemma positive_limit {z : Phase} (hz : z.1.2 ∈ c.J) (hu : 0 < z.2) :
    Tendsto (fun x => c.G x.1 x.2) (atBot ×ˢ 𝓝 z) (𝓝 (r.pulse.gas z)) := by
  obtain ⟨σ, hs, hb⟩ := (p.gas_fast h continuousAt_id hz).get
  have ht : Tendsto Prod.snd ((atBot : Filter ℝ) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hd := ((Fast.decays hs).comp tendsto_fst).div ht.snd_nhds hu.ne'
  rw [zero_div] at hd
  have he : Tendsto (fun x => c.G x.1 x.2 - r.pulse.gas x.2) (atBot ×ˢ 𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [hb, ht.snd_nhds.eventually (lt_mem_nhds hu)] with x hb hp
    rw [id_eq, abs_of_pos hp, mul_comm] at hb
    exact (le_div_iff₀ hp).mpr hb
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    he.add (((p.regular _ _ hz).cd_gas _).continuousAt.tendsto.comp ht)

lemma pointwise (z : Phase) (hz : z.1.2 ∈ c.J) :
    Tendsto (fun a => c.G a z) atBot (𝓝 (r.pulse.gas z)) := by
  rcases lt_or_ge 0 z.2 with hu | hu
  · exact (p.positive_limit h hz hu).comp (tendsto_id.prodMk tendsto_const_nhds)
  · rw [limit_zero hu]
    exact tendsto_const_nhds.congr (fun _ => (by_contra fun hne =>
      hu.not_gt (h.positive hz hne)).symm)

omit h in lemma nice : Nice v := p.good

lemma low_conv (x : ℝ × ℝ) :
    TendsCAt (0:ℕ) atBot (coords ∘ c.V) (coords v) x := by
  rw [Nat.cast_zero]
  refine .zero ?_ (.of_forall fun _ => (h.niceV _).coords_cont.continuousAt)
    (.of_forall fun _ => p.nice.coords_cont.continuousAt)
  rcases x with ⟨s,b⟩
  rw [p.stationary]
  exact (p.low _).comp
    ((tendsto_fst.atBot_add tendsto_snd.fst_nhds).prodMk tendsto_snd.snd_nhds)

lemma transport (z : Phase) (hz : z.1.2 ∈ c.J) (hu : 0 < z.2)
    (t : ℝ) (he : v.Y z t = 0) :
    r.pulse.gas z = v.factor 1 z t * r.pulse.gas (v.fly z t) := by
  obtain ⟨_, hv⟩ := p.nice
  have ht := travel_conv (z := z) (t := t) (.of_forall h.niceV) p.nice
    (fun _ _ => p.low_conv h _)
  have hm := (Window.cost_conv ht).tendsto_apply tendsto_const_nhds
  have ht' : Tendsto (fun a => (c.V a).fly z t) atBot (𝓝 (v.fly z t)) :=
    ((tendsCAt_snd.prodMk ht.fst.fst).prodMk ht.fst.snd).tendsto_apply tendsto_const_nhds
  have hg := p.positive_limit h (z := v.fly z t) (by show v.Y z t ∈ c.J; rw [he]; exact h.zero)
    ((hv.U_pos ..).mpr hu)
  exact tendsto_nhds_unique_of_eventuallyEq (p.pointwise h z hz)
    (hm.mul (hg.comp (tendsto_id.prodMk ht'))) (.of_forall fun _ => h.transport ..)

lemma trace_limit (x : ℝ × ℝ) :
    TendsCAt (n+1 : ℕ) atBot (trace ∘ c.G) (trace r.pulse.gas) x := by
  let w (z : ℝ × ℝ) : Phase := ((z.1,0),z.2)
  have cdw : ContDiffAt ℝ (n+2 : ℕ) w x :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have cd : ContDiffAt ℝ (n+2 : ℕ) (trace r.pulse.gas) x :=
    ((p.regular _ _ h.zero).cd_gas _).comp (f := w) x cdw
  have hc : Fast.Controls x (n+2) (trace ∘ c.G) := by
    have e : trace ∘ c.G = fun a z => trace c.p.gas ((a,0) + z) := by
      funext a z
      simp only [trace, G, stamp, shift, Function.comp_apply, Prod.fst_add, Prod.snd_add, zero_add]
    rw [e]
    exact (bounded_move h.traces.gas (fun a => (a,0)) x).of_le (by omega)
  have hd := hc.sub (Fast.Controls.of_tends cd.tendsCAt)
  exact Fast.tends hc cd (Fast.unweight (hd.of_le (by omega))
    (p.gas_fast h cdw.continuousAt h.zero))

lemma gain (hj : j ≤ n) (hc : c.Fields j atBot v)
    (reg : ∀ z : Phase, z.1.2 ∈ c.J → ContDiffAt ℝ (j+1 : ℕ) c.p.gas z)
    (z : Phase) (hz : z.1.2 ∈ c.J) :
    TendsCAt (j+1 : ℕ) atBot c.G r.pulse.gas z := by
  have le : j+1 ≤ n+1 := by omega
  have w : c.Window n j atBot v r.pulse.gas (fun _ => y) :=
    ⟨h, p.nice, fun _ => p.horizon.comp (tendsto_fst.atBot_add tendsto_snd),
      p.pointwise h, p.transport h, p.low_conv h, hc,
      fun _ => (p.trace_limit h _).of_le (Nat.cast_le.mpr le)⟩
  have rt : Root v y (-r.k y) :=
    ⟨p.nice,
      fun s => ((p.match_pot s _ p.inside).1).trans p.root,
      fun s => by rw [neg_neg]; exact (p.match_pot s _ p.inside).2⟩
  have cd s : ContDiffAt ℝ (j+1 : ℕ) r.pulse.gas (point s y) :=
    ((p.regular s y p.inside).cd_gas 0).of_le (Nat.cast_le.mpr (by omega))
  refine w.gain reg cd ?_ rt p.rate.1 ?_ z hz
  · intro s i hi
    have ht : Tendsto (fun a => ((s,y),a)) (𝓝[<] (0:ℝ)) (𝓝 (point s y)) :=
      tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq
      (((cd s).continuousAt_iteratedFDeriv (Nat.cast_le.mpr hi)).tendsto.comp ht)
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have e : r.pulse.gas =ᶠ[𝓝 ((s,y),a)] 0 :=
      (continuous_snd.continuousAt.eventually (ge_mem_nhds ha)).mono fun _ hn => limit_zero hn
    rw [Function.comp_apply, (e.iteratedFDeriv ℝ i).self_of_nhds, iteratedFDeriv_zero]
    rfl
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ p.rate.1.le) p.rate.2
    have : (j:ℝ) ≤ n := by exact_mod_cast hj
    push_cast
    linarith

end Past

end PRS.Seam.Finish.Cap
end

/-!
## Bootstrap the strip and interpolate

Here we gain the metric fields by integration in y (also for the
convergence of translates). This is a parameter-dependent Volterra
equation with inputs of the **new** order, as we do gas first.
Then we close the induction, and use interpolation for rates.
-/

section
namespace PRS.Seam.Finish.Cap

open Sphere Sphere.Adia

variable {c : Cap} {j n : ℕ} {l : Filter ℝ} [l.NeBot]

lemma seg {y t : ℝ} (h0 : 0 ∈ c.J) (hy : y ∈ c.J) (ht : t ∈ uIcc 0 y) : t ∈ c.J :=
  ordConnected_Ioo.uIcc_subset h0 hy ht

/-! ### Integration through limits -/

section

open scoped unitInterval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local irreducible] pathTrack pathResidual

/-- Solve radially for smoothness through limits. We already know low order
convergence. The limiting radial path also solves the Volterra equation. -/
lemma radial_gain {g : ℝ → ℝ × ℝ → E} {g₀ : ℝ × ℝ → E}
    {f : ℝ → ℝ → ℝ × E → E} {f₀ : ℝ → ℝ × E → E}
    (h0 : 0 ∈ c.J)
    (init : ∀ s, TendsCAt (j+1 : ℕ) l (fun a t => g a (t,0)) (fun t => g₀ (t,0)) s)
    (low : ∀ s y, y ∈ c.J → TendsCAt 0 l g g₀ (s,y))
    (field : ∀ s y, y ∈ c.J → ∀ z, TendsCAt (j+1 : ℕ) l
      (fun a => Function.uncurry (f a)) (Function.uncurry f₀) (s,y,z))
    (actual : ∀ a s y, y ∈ c.J →
      ContinuousAt (g a) (s,y) ∧ (∀ z, ContinuousAt (f a s) (y,z)) ∧
      HasDerivAt (fun t => g a (s,t)) (f a s (y,g a (s,y))) y)
    (s y : ℝ) (hy : y ∈ c.J) :
    TendsCAt (j+1 : ℕ) l g g₀ (s,y) := by
  let P (x : ℝ × ℝ) : C(I, ℝ × ℝ) := pathProdL (pathConstL I x.1,pathTime 0 x.2)
  let γ a x := nem (g a) (P x)
  let γ₀ x := nem g₀ (P x)
  have mem {t} (ht : t ∈ c.J) u : pathTime 0 t u ∈ c.J := seg h0 ht (pathTime_mem ..)
  have read a b t (ht : t ∈ c.J) u : γ a (b,t) u = g a (b,pathTime 0 t u) :=
    nem_apply_of_continuousAt (γ := P (b,t)) (fun v => (actual _ _ _ (mem ht v)).1) u
  have read₀ b t (ht : t ∈ c.J) u : γ₀ (b,t) u = g₀ (b,pathTime 0 t u) :=
    nem_apply_of_continuousAt (γ := P (b,t))
      (fun v => (low _ _ (mem ht v)).contDiffAt.continuousAt) u
  have lo b t (ht : t ∈ c.J) : TendsCAt 0 l γ γ₀ (b,t) := by
    have hp : TendsCAt 0 l (fun _ => P) P (b,t) :=
      (((tendsCAt_fst (p := (b,t))).clm (G := C(I, ℝ)) (pathConstL I)).prodMk
        (((tendsCAt_fixed (c := (0:ℝ))).prodMk tendsCAt_snd).clm pathTimeL)).clm
        (G := C(I, ℝ × ℝ)) pathProdL
    exact hp.andThen (.nem (fun u => low _ _ (mem ht u)) (by simp))
  let R a (p : (ℝ × ℝ) × C(I, E)) :=
    pathResidual (f a p.1.1) ((0,g a (p.1.1,0),p.1.2),p.2)
  let R₀ (p : (ℝ × ℝ) × C(I, E)) :=
    pathResidual (f₀ p.1.1) ((0,g₀ (p.1.1,0),p.1.2),p.2)
  have eq a b t (ht : t ∈ c.J) : R a ((b,t),γ a (b,t)) = 0 := by
    unfold R
    dsimp only
    rw [pathResidual_eq_zero]
    · simp only [read a b t ht, pathTime_zero]
      exact ⟨pathDeriv_rescale (g' := fun u => f a b (u,g a (b,u)))
        (fun _ hu => (actual a b _ (seg h0 ht hu)).2.2.hasDerivWithinAt)
        (read a b t ht), trivial⟩
    · intro u
      rw [pathTrack_apply]
      exact (actual _ _ _ (mem ht u)).2.1 _
  have high b t (ht : t ∈ c.J) : TendsCAt (j+1 : ℕ) l R R₀ ((b,t),γ₀ (b,t)) := by
    have ix := tendsCAt_fst (p := ((b,t),γ₀ (b,t))) (n := (j+1 : ℕ)) (l := l)
    have hp := (ix.fst.prodMk ((tendsCAt_fixed (c := (0:ℝ))).prodMk
      ((ix.fst.andThen (init b)).prodMk ix.snd))).prodMk tendsCAt_snd
    exact hp.andThen (tendsCAt_pathResidual_param (v := f₀) (w := f) (by simp)
      (fun u => by rw [pathTrack_apply]; exact field _ _ (mem ht u) _))
  have eq₀ b t (ht : t ∈ c.J) : R₀ ((b,t),γ₀ (b,t)) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq ((high _ _ ht).tendsto_apply
      (tendsto_const_nhds.prodMk_nhds ((lo _ _ ht).tendsto_apply tendsto_const_nhds)))
      tendsto_const_nhds (.of_forall fun _ => eq _ _ _ ht)
  have ev := nh (x := (s,y)) hy
  have out : TendsCAt (j+1 : ℕ) l γ γ₀ (s,y) := by
    refine (high s y hy).implicit (by simp) ?_ (lo _ _ hy).tendsto
      (lo _ _ hy).contDiffAt.continuousAt
      ((tendsto_snd.eventually ev).mono fun _ h => eq _ _ _ h)
      (ev.mono fun _ h => eq₀ _ _ h)
    dsimp only [R₀]
    apply isInvertible_pathResidual
    intro u
    rw [pathTrack_apply]
    exact ((field s _ (mem hy u) _).contDiffAt.of_le (show 1 ≤ _ by simp)).comp
      (f := fun z => (s,z)) _ (contDiffAt_const.prodMk contDiffAt_id)
  exact (out.clm (G := E) (ContinuousMap.evalCLM ℝ 1)).congr
    ((tendsto_snd.eventually ev).mono fun _ h => by simpa [pathTime_one] using read _ _ _ h 1)
    (ev.mono fun _ h => by simpa [pathTime_one] using read₀ _ _ h 1)

end

lemma fill {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    HasDerivAt f (g x) x := by
  let S := {y | HasDerivAt f (g y) y}
  have h : DifferentiableOn ℝ f S := fun _ hy => hy.differentiableAt.differentiableWithinAt
  have ht : Tendsto (deriv f) (𝓝[≠] x) (𝓝 (g x)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hd.mono fun _ hy => hy.deriv.symm)
  simpa using (hasDerivWithinAt_Iic_of_tendsto_deriv h hf.continuousWithinAt
    (nhdsLT_le_nhdsNE _ hd) (ht.mono_left (nhdsLT_le_nhdsNE _))).union
    (hasDerivWithinAt_Ici_of_tendsto_deriv h hf.continuousWithinAt
      (nhdsGT_le_nhdsNE _ hd) (ht.mono_left (nhdsGT_le_nhdsNE _)))

/-! ### Radial system -/

abbrev State := (ℝ × ℝ) × ℝ × ℝ × ℝ

def pack (p : Pulse) (x : ℝ × ℝ) : State :=
  ((p.q x,p.k x),p.R x,p.l x,p.P x)

def S (c : Cap) (a : ℝ) := pack c.p ∘ shift a

def rhs (w : (ℝ × ℝ) × State) : State :=
  let k := w.2.1.2
  let R := w.2.2.1
  let L := w.2.2.2.1
  let A := 2 * L * w.2.2.2.2
  let D := R^2 * w.1.1
  let C := R^2 * w.1.2
  ((-k,-2+3*A+3*C), -L*R, L^2-D, (1-2*A-C)/2)

def moments (g : Phase → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let f u := g (x,u)
  (Pulse.moment 0 f, Pulse.moment 1 f)

lemma rhs_cd {m : ℕ∞ω} : ContDiff ℝ m rhs := by unfold rhs; fun_prop

abbrev GasSmooth (c : Cap) (j : ℕ) : Prop :=
  ∀ z : Phase, z.1.2 ∈ c.J → ContDiffAt ℝ j c.p.gas z

namespace Basic

variable (h : c.Basic n)
include h

lemma cont_pack (x : ℝ × ℝ) (hx : x.2 ∈ c.J) : ContinuousAt (pack c.p) x := by
  obtain ⟨_, hv⟩ := h.good
  obtain ⟨hR,hL,hP⟩ := h.ck _ _ hx
  have hq : Continuous c.p.q := h.q.symm ▸ hv.cont_q
  have hk : Continuous c.p.k := h.k.symm ▸ hv.cont_k
  exact (hq.prodMk hk).continuousAt.prodMk (hR.prodMk (hL.prodMk hP))

lemma cont_m (hg : GasSmooth c j) (x : ℝ × ℝ) (hx : x.2 ∈ c.J) :
    ContinuousAt (moments c.p.gas) x := by
  obtain ⟨Z, hZ⟩ := h.support
  have hcd := Pulse.cd_moment (fun u => hg (x,u) hx)
    ⟨Z, (nh hx).mono fun _ hy => hZ _ _ hy⟩
  exact ((hcd 0).prodMk (hcd 1)).continuousAt

lemma dy (hg : GasSmooth c j) (s y : ℝ) (hy : y ∈ c.J) :
    HasDerivAt (fun t => pack c.p (s,t))
      (rhs (moments c.p.gas (s,y),pack c.p (s,y))) y := by
  obtain ⟨_, hv⟩ := h.good
  let b t := rhs (moments c.p.gas (s,t),pack c.p (s,t))
  have ok t (ht : t ∈ c.J) (hne : t ≠ c.H s) :
      HasDerivAt (fun x => pack c.p (s,x)) (b t) t := by
    obtain ⟨he, hR,hL,hP⟩ := h.radial s t ht hne
    have dq := hv.dq s t
    have dk := hv.dk s t
    rw [he, ← h.k] at dk
    rw [← h.q, ← h.k] at dq
    exact (dq.prodMk dk).prodMk (hR.prodMk (hL.prodMk hP))
  by_cases he : y = c.H s
  · have ht := continuousAt_const (y := s) |>.prodMk (continuousAt_id (x := y))
    refine fill (g := b) ?_ ((h.cont_pack (s,y) hy).comp ht)
      ((((rhs_cd (m := 0)).continuous.continuousAt).comp
        ((h.cont_m hg (s,y) hy).prodMk (h.cont_pack (s,y) hy))).comp ht)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hy)] with t hne hJ
      using ok t hJ (he ▸ hne)
  · exact ok y hy he

lemma ky (hg : GasSmooth c j) (x : ℝ × ℝ) (hx : x.2 ∈ c.J) :
    c.v.ky x = (rhs (moments c.p.gas x,pack c.p x)).1.2 := by
  obtain ⟨_, hv⟩ := h.good
  have dk := hv.dk x.1 x.2
  rw [← h.k] at dk
  exact dk.unique (h.dy hg _ _ hx).fst.snd

end Basic

variable {v : Pot}

section
variable {p : Pulse}

def GasOrder (c : Cap) (j : ℕ) (l : Filter ℝ) (p : Pulse) : Prop :=
  ∀ z : Phase, z.1.2 ∈ c.J → TendsCAt j l c.G p.gas z

def Packed (c : Cap) (j : ℕ) (l : Filter ℝ) (p : Pulse) : Prop :=
  ∀ x : ℝ × ℝ, x.2 ∈ c.J → TendsCAt j l c.S (pack p) x

def Initial (c : Cap) (j : ℕ) (l : Filter ℝ) (p : Pulse) : Prop :=
  ∀ s, TendsCAt j l (fun a t => c.S a (t,0)) (fun t => pack p (t,0)) s

lemma GasOrder.support (hg : c.GasOrder j l p)
    {Z : ℝ} (hZ : ∀ s y, y ∈ c.J → c.p.Support Z (s,y))
    (x : ℝ × ℝ) (hx : x.2 ∈ c.J) :
    p.Support Z x := by
  intro u hu
  obtain ⟨a, ha⟩ := (((hg (x,u) hx).tendsto_apply tendsto_const_nhds).eventually
    (compl_singleton_mem_nhds hu)).exists
  exact hZ (a+x.1) _ hx u ha

lemma GasOrder.moments_conv (hg : c.GasOrder j l p) (h : c.Basic n)
    (x : ℝ × ℝ) (hx : x.2 ∈ c.J) :
    TendsCAt j l (moments ∘ c.G) (moments p.gas) x := by
  obtain ⟨Z, hZ⟩ := h.support
  have one (i : ℕ) : TendsCAt j l
      (fun a y => Pulse.moment i (fun u => c.G a (y,u))) (p.μ i) x := by
    have hi := TendsCAt.integral (tendsCAt_fixed (c := 0)) (tendsCAt_fixed (c := max 0 Z))
      (fun t _ => (tendsCAt_snd.pow i).mul ((hg (x,t) hx).pow 2)) (by simp)
    exact (hi.div (tendsCAt_fixed (c := 2)) (by norm_num)).congr
      ((tendsto_snd.eventually (nh hx)).mono fun ⟨a,y⟩ hy =>
        (Pulse.moment_eq_interval _ _ (le_max_left ..) (fun u hu => by
          obtain ⟨hu1, hu2⟩ := hZ (a+y.1) _ hy u hu
          exact ⟨hu1, hu2.trans_le (le_max_right ..)⟩)).symm)
      ((nh hx).mono fun _ hy =>
        (Pulse.moment_eq_interval _ _ (le_max_left ..) (fun u hu => by
          obtain ⟨hu1, hu2⟩ := hg.support hZ _ hy u hu
          exact ⟨hu1, hu2.trans_le (le_max_right ..)⟩)).symm)
  exact (one _).prodMk (one _)

lemma boost_pack (h : c.Basic n) (hg : c.GasOrder (j+1) l p) (cd : GasSmooth c (j+1))
    (lo : c.Packed 0 l p) (start : c.Initial (j+1) l p) :
    c.Packed (j+1) l p := by
  let f (g : Phase → ℝ) s (w : ℝ × State) := rhs (moments g (s,w.1),w.2)
  rintro ⟨s,y⟩ hy
  refine radial_gain (f := fun a => f (c.G a)) (f₀ := f p.gas) h.zero start
    (fun b t ht => by simpa only [Nat.cast_zero] using lo (b,t) ht) ?_ ?_ s y hy
  · intro b t ht z
    have hm := ((tendsCAt_fst (p := (b,t,z))).prodMk tendsCAt_snd.fst).andThen
      (hg.moments_conv h (b,t) ht)
    exact (hm.prodMk tendsCAt_snd.snd).post rhs_cd.contDiffAt
  · intro a b t ht
    have hs : Continuous (shift a) := (continuous_const.add continuous_fst).prodMk continuous_snd
    exact ⟨(h.cont_pack (shift a (b,t)) ht).comp hs.continuousAt,
      fun z => ((rhs_cd (m := 0)).continuous.continuousAt.comp
        (((h.cont_m cd (a+b,t) ht).comp (f := fun w : ℝ × State => (a+b,w.1)) (x := (t,z))
          (continuousAt_const.prodMk continuousAt_fst)).prodMk continuousAt_snd)),
      h.dy cd (a+b) t ht⟩

lemma boost_fields (h : c.Basic n) (hg : c.GasOrder j l p) (cd : GasSmooth c j)
    (pack_ok : c.Packed j l p) (lo : c.Fields 0 l v) :
    c.Fields j l v := by
  let b (g : Phase → ℝ) (u : ℝ × ℝ → State) x :=
    ((u x).1.1,(u x).1.2,(rhs (moments g x,u x)).1.2)
  have eq a (x : ℝ × ℝ) (hx : x.2 ∈ c.J) :
      b (c.G a) (c.S a) x = coords (c.V a) x :=
    Prod.ext (congrFun h.q (shift a x)) (Prod.ext (congrFun h.k (shift a x))
      (h.ky cd (shift a x) hx).symm)
  have conv (x : ℝ × ℝ) (hx : x.2 ∈ c.J) :
      TendsCAt j l (fun a => b (c.G a) (c.S a)) (b p.gas (pack p)) x := by
    have hm := hg.moments_conv h x hx
    have hu := pack_ok x hx
    exact hu.fst.fst.prodMk (hu.fst.snd.prodMk ((hm.prodMk hu).post rhs_cd.contDiffAt).fst.snd)
  intro x hx
  exact (conv x hx).congr
    ((tendsto_snd.eventually (nh hx)).mono fun _ hy => eq _ _ hy)
    ((nh hx).mono fun y hy =>
      tendsto_nhds_unique_of_eventuallyEq
        ((conv y hy).tendsto_apply tendsto_const_nhds)
        ((lo y hy).tendsto_apply tendsto_const_nhds)
        (.of_forall fun _ => eq _ _ hy))

end

/-! ### On a single strip -/

lemma S_zero (c : Cap) : c.S 0 = pack c.p := funext fun x => congrArg (pack c.p) (shift_zero x)

namespace Basic

variable (h : c.Basic n)
include h

lemma fields_zero : c.Fields 0 (pure 0) c.v := by
  intro x _
  exact stationary (congrArg coords c.V_zero)
    (by rw [Nat.cast_zero]; exact (contDiff_zero.mpr h.nice.coords_cont).contDiffAt)

lemma packed_zero : c.Packed 0 (pure 0) c.p := by
  intro x hx
  apply stationary c.S_zero
  rw [Nat.cast_zero]
  rw [contDiffAt_zero]
  exact ⟨_, nh hx, fun y hy => (h.cont_pack y hy).continuousWithinAt⟩

lemma initial (hj : j ≤ n+3) : c.Initial j (pure 0) c.p := by
  intro s
  apply stationary (by rw [c.S_zero])
  exact (((h.traces.q.cd.prodMk h.traces.k.cd).prodMk
    (h.traces.R.cd.prodMk (h.traces.l.cd.prodMk h.traces.P.cd))).of_le
      (Nat.cast_le.mpr hj)).contDiffAt

lemma step (hj : j ≤ n) (hc : c.Fields j (pure 0) c.v) :
    GasSmooth c (j+1) ∧ c.Packed (j+1) (pure 0) c.p ∧ c.Fields (j+1) (pure 0) c.v := by
  have hg : c.GasOrder (j+1) (pure 0) c.p := h.local_gain hj hc
  have cd : GasSmooth c (j+1) := fun z hz => (hg z hz).contDiffAt
  have ok := boost_pack h hg cd h.packed_zero (h.initial (by omega))
  exact ⟨cd, ok, boost_fields h hg cd ok h.fields_zero⟩

lemma fields (hj : j ≤ n) : c.Fields j (pure 0) c.v := by
  induction j with
  | zero => exact h.fields_zero
  | succ j ih =>
    have hj' : j ≤ n := by omega
    exact (h.step hj' (ih hj')).2.2

lemma gas_cd (hj : j ≤ n) : GasSmooth c (j+1) :=
  (h.step hj (h.fields hj)).1

lemma law (s y : ℝ) (hy : y ∈ c.J) (u : ℝ) :
    fderiv ℝ c.p.gas ((s,y),u) ((1, c.p.q (s,y) + u/2), -2 * c.p.k (s,y) * u) =
      (1+2*c.p.k (s,y))*c.p.gas ((s,y),u) := by
  rw [h.q, h.k]
  let z : Phase := ((s,y),u)
  obtain ⟨_, hv⟩ := h.good
  have hf := hv.deriv_factor 1 z z.1.1
  have de := (h.gas_cd le_rfl z hy).differentiableAt (by simp)
  have dg : HasDerivAt (c.p.gas ∘ c.v.fly z)
      (fderiv ℝ c.p.gas z (c.v.field z)) z.1.1 := by
    have dat : DifferentiableAt ℝ c.p.gas (c.v.fly z z.1.1) := by
      rwa [Pot.fly_self]
    have := dat.hasFDerivAt.comp_hasDerivAt _ (hv.deriv_fly z z.1.1)
    rwa [Pot.fly_self] at this
  have eq := (hf.mul dg).unique ((hasDerivAt_const _ (c.p.gas z)).congr_of_eventuallyEq
    (.of_forall fun _ => (h.trans z _).symm))
  simp only [Function.comp_apply, Pot.fly_self, Pot.factor_self, Pot.Y_self,
    one_mul, neg_mul] at eq
  exact neg_add_eq_zero.mp eq |>.symm

lemma regular (s y : ℝ) (hy : y ∈ c.J) :
    c.p.Regular n (s,y) ∧ c.p.Along 1 (s,y) := by
  obtain ⟨cg,pk,-⟩ := h.step le_rfl (h.fields le_rfl)
  have cd := (pk (s,y) hy).contDiffAt
  constructor
  · have cl := cd.of_le (Nat.cast_le.mpr n.le_succ)
    obtain ⟨Z,hZ⟩ := h.support
    exact ⟨⟨cl.fst.fst, cl.fst.snd, cl.snd.fst,
          fun _ => (cg _ hy).of_le (Nat.cast_le.mpr n.le_succ),
          Z, (nh hy).mono fun _ => hZ _ _⟩,
      cl.snd.snd.fst, cl.snd.snd.snd⟩
  · have read {f : ℝ × ℝ → ℝ} {b}
        (hc : ContDiffAt ℝ (n+1 : ℕ) f (s,y))
        (hd : HasDerivAt (fun t => f (s,t)) b y) :
        Pulse.dy f (s,y) = b :=
      ((hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun t => (s,t)) y
        (show HasDerivAt _ (0,1) y from
          (hasDerivAt_const y s).prodMk (hasDerivAt_id' y))).unique hd
    have hd := h.dy cg s y hy
    exact ⟨⟨read cd.fst.fst hd.fst.fst, h.law s y hy⟩,
      read cd.fst.snd hd.fst.snd, read cd.snd.fst hd.snd.fst,
      read cd.snd.snd.fst hd.snd.snd.fst, read cd.snd.snd.snd hd.snd.snd.snd⟩

end Basic

/-! ### The past end -/

open Real

namespace Past

variable {r : Radial} {y : ℝ} (p : c.Past n r v y) (h : c.Basic n)
include p h

lemma packed_zero : c.Packed 0 atBot r.pulse := by
  intro x hx
  have hfast : Fast x (fun a z => ‖c.S a z - pack r.pulse z‖) := by
    apply p.fast continuousAt_id hx
    intro a z _ δ _ low _
    exact max_le (max_le low.q low.k) (max_le low.R (max_le low.l low.P))
  obtain ⟨σ,hs,hb⟩ := hfast.get
  have cm (u : ℝ × ℝ) (hu : u.2 ∈ c.J) : ContinuousAt (pack r.pulse) u :=
    let hc := p.regular _ _ hu
    ((hc.cd_q.prodMk hc.cd_k).prodMk (hc.cd_R.prodMk
      (hc.cd_l.prodMk hc.cd_P))).continuousAt
  rw [Nat.cast_zero]
  refine .zero ?_ ((tendsto_snd.eventually (nh hx)).mono ?_) ((nh hx).mono cm)
  · simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (squeeze_zero_norm' hb ((Fast.decays hs).comp tendsto_fst)).add
        ((cm x hx).tendsto.comp tendsto_snd)
  · rintro ⟨a,z⟩ hz
    have hc : Continuous (shift a) := (continuous_const.add continuous_fst).prodMk continuous_snd
    exact (h.cont_pack (shift a z) hz).comp hc.continuousAt

lemma initial (hj : j ≤ n+1) : c.Initial j atBot r.pulse := by
  intro s
  have one {f : ℝ → ℝ} {d : ℝ} (hf : BoundedJet (n+3) f)
      (low : ∀ a δ, Low c.p r a 0 δ → ‖f a - d‖ ≤ δ) :
      TendsCAt j atBot (fun a t => f (a+t)) (fun _ => d) s :=
    Fast.tends ((bounded_move hf id s).of_le (by omega)) contDiffAt_const
      (p.fast (w := fun t => (t,0)) (continuousAt_id.prodMk continuousAt_const)
        h.zero (fun _ _ _ _ _ L _ => low _ _ L))
  exact ((one h.traces.q (fun _ _ L => L.q)).prodMk
    (one h.traces.k (fun _ _ L => L.k))).prodMk
    ((one h.traces.R (fun _ _ L => L.R)).prodMk
      ((one h.traces.l (fun _ _ L => L.l)).prodMk (one h.traces.P (fun _ _ L => L.P))))

lemma step (hj : j ≤ n) (hc : c.Fields j atBot v) :
    c.GasOrder (j+1) atBot r.pulse ∧ c.Packed (j+1) atBot r.pulse ∧
      c.Fields (j+1) atBot v := by
  have cd := h.gas_cd hj
  have hg := p.gain h hj hc cd
  have ok := boost_pack h hg cd (p.packed_zero h) (p.initial h (by omega))
  exact ⟨hg, ok, boost_fields h hg cd ok (fun x _ => p.low_conv h x)⟩

lemma fields (hj : j ≤ n) : c.Fields j atBot v := by
  induction j with
  | zero => exact fun x _ => p.low_conv h x
  | succ j ih =>
    have hj' : j ≤ n := by omega
    exact (p.step h hj' (ih hj')).2.2

end Past

/-! ### Rates -/

/-- Interpolate through the compact set, and remove the translation inside jets. -/
lemma read_rates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f g : E → ℝ} {m : ℝ → E → E}
    (hk : IsCompact K)
    (hm : ∀ a, ∃ t, ∀ z, m a z = t+z) (fixed : ∀ a z, g (m a z) = g z)
    (conv : ∀ z ∈ K, TendsCAt (n+1 : ℕ) atBot (fun a => f ∘ m a) g z)
    (fast : ∀ z ∈ K, Fast z (fun a x => ‖f (m a x) - g x‖)) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ a in atBot, ∀ z ∈ K, NearJet n f g (m a z) (exp (σ*a)) := by
  let D i x := ‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x‖
  have hi (i) (hi : i ∈ Iic n) :
      ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ a in atBot, ∀ z ∈ K, D i (m a z) ≤ exp (σ*a) := by
    refine Fast.uniform hk (A := fun a z => D i (m a z)) (fun z hz => ?_)
    have h := conv z hz
    filter_upwards [Fast.jet (.of_tends h) h.contDiffAt (fast z hz)] with σ hs
    filter_upwards [hs] with ⟨a,x⟩ hx
    specialize hx i hi
    obtain ⟨t,e⟩ := hm a
    rw [← show g ∘ m a = g from funext (fixed a)] at hx
    simp only [Function.comp_def, e, iteratedFDeriv_comp_add_left] at hx
    change D i (m a x) ≤ _
    rwa [e]
  filter_upwards [(eventually_all_finite (finite_Iic n)).mpr hi] with _ hs
  filter_upwards [(eventually_all_finite (finite_Iic n)).mpr hs] with _ ha
    using fun z hz i hi => ha i hi z hz

lemma far_zero {p : Pulse} {Z : ℝ}
    (hp : ∀ s y, y ∈ c.J → p.Support Z (s,y))
    (s y : ℝ) (hy : y ∈ c.J) (u : ℝ) (hu : u ∉ Icc 0 Z) (i : ℕ) :
    iteratedFDeriv ℝ i p.gas ((s,y),u) = 0 := by
  have e : p.gas =ᶠ[𝓝 ((s,y),u)] 0 := by
    filter_upwards [nhG hy, continuous_snd.continuousAt.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds hu)] with z hz hu
    exact by_contra fun h => hu (Ioo_subset_Icc_self (hp _ _ hz _ h))
  rw [(e.iteratedFDeriv ℝ i).self_of_nhds, iteratedFDeriv_zero]
  rfl

namespace Past

variable {r : Radial} {b : ℝ} (p : c.Past n r v b) (h : c.Basic n)
include p h

lemma gas_rate (hg : c.GasOrder (n+1) atBot r.pulse)
    {K : Set ℝ} (sub : K ⊆ c.J) (hk : IsCompact K) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ s in atBot, ∀ y ∈ K, ∀ u,
      NearJet n c.p.gas r.pulse.gas ((s,y),u) (exp (σ*s)) := by
  obtain ⟨Z,hZ⟩ := h.support
  have fast (z : Phase) (hz : z.1.2 ∈ c.J) :
      Fast z (fun a x => ‖c.G a x - r.pulse.gas x‖) := by
    have cd := hg z hz
    exact Fast.unweight
      (((Fast.Controls.of_tends cd).sub (.of_tends cd.contDiffAt.tendsCAt)).of_le (by omega))
      (p.gas_fast h continuousAt_id hz)
  let K' : Set Phase := ({0} ×ˢ K) ×ˢ Icc 0 Z
  have hm a : ∃ t, ∀ z, stamp a z = t+z :=
    ⟨((a,0),0), fun z => Prod.ext (Prod.ext rfl (zero_add _).symm) (zero_add _).symm⟩
  have rate := read_rates (K := K') (f := c.p.gas) (g := r.pulse.gas)
    ((isCompact_singleton.prod hk).prod isCompact_Icc) hm (fun _ _ => rfl)
    (fun z hz => hg z (sub hz.1.2)) (fun z hz => fast z (sub hz.1.2))
  filter_upwards [rate] with σ hs
  filter_upwards [hs] with s hs
  intro y hy u
  by_cases hu : u ∈ Icc 0 Z
  · simpa only [stamp, shift, add_zero] using hs ((0,y),u) ⟨⟨rfl,hy⟩,hu⟩
  · intro i _
    rw [far_zero hZ s y (sub hy) u hu,
      far_zero (fun t x => hg.support hZ (t,x)) s y (sub hy) u hu,
      sub_zero, norm_zero]
    exact exp_nonneg _

lemma high {K : Set ℝ} (sub : K ⊆ c.J) (hk : IsCompact K) :
    ∃ σ, 0 < σ ∧ ∀ᶠ s in atBot, ∀ y ∈ K,
      High n c.p r.pulse s y (exp (σ*s)) := by
  obtain ⟨hg, pk, -⟩ := p.step h le_rfl (p.fields h le_rfl)
  have one (f g : ℝ × ℝ → ℝ) (fixed : ∀ a z, g (shift a z) = g z)
      (low : ∀ s y δ, Low c.p r s y δ → |f (s,y) - g (s,y)| ≤ δ)
      (conv : ∀ x : ℝ × ℝ, x.2 ∈ c.J →
        TendsCAt (n+1 : ℕ) atBot (fun a => f ∘ shift a) g x) :
      ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᶠ s in atBot, ∀ y ∈ K, NearJet n f g (s,y) (exp (σ*s)) := by
    have rate := read_rates (K := {0} ×ˢ K) (f := f) (m := shift)
      (isCompact_singleton.prod hk)
      (fun a => ⟨(a,0), fun _ => Prod.ext rfl (zero_add _).symm⟩) fixed
      (fun z hz => conv z (sub hz.2))
      (fun _ hz => p.fast continuousAt_id (sub hz.2) (fun a z _ _ _ L _ =>
        calc
          _ = |f (shift a z) - g (shift a z)| := by rw [fixed]; rfl
          _ ≤ _ := low _ _ _ L))
    exact rate.mono fun _ hs => hs.mono fun _ h y hy => by
      simpa only [shift, add_zero] using h (0,y) ⟨rfl, hy⟩
  apply ((show ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ from self_mem_nhdsWithin).and ?_).exists
  have hq := one c.p.q r.pulse.q (fun _ _ => rfl) (fun _ _ _ L => L.q)
    (fun _ hx => (pk _ hx).fst.fst)
  have hk' := one c.p.k r.pulse.k (fun _ _ => rfl) (fun _ _ _ L => L.k)
    (fun _ hx => (pk _ hx).fst.snd)
  have hR := one c.p.R r.pulse.R (fun _ _ => rfl) (fun _ _ _ L => L.R)
    (fun _ hx => (pk _ hx).snd.fst)
  have hl := one c.p.l r.pulse.l (fun _ _ => rfl) (fun _ _ _ L => L.l)
    (fun _ hx => (pk _ hx).snd.snd.fst)
  have hP := one c.p.P r.pulse.P (fun _ _ => rfl) (fun _ _ _ L => L.P)
    (fun _ hx => (pk _ hx).snd.snd.snd)
  filter_upwards [hq, hk', hR, hl, hP, p.gas_rate h hg sub hk] with σ q k R L P G
  filter_upwards [q, k, R, L, P, G] with s q k R L P G using
    fun y hy => ⟨q y hy, k y hy, R y hy, L y hy, P y hy, G y hy⟩

end Past

end PRS.Seam.Finish.Cap
end

namespace PRS.Seam.Finish

public theorem boot : BootAPI where
  regular := Cap.Basic.regular
  high h p _ sub hk := p.high h sub hk

end PRS.Seam.Finish

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Seam.Finish.boot
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Seam.Finish.makeFlow

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreApparatus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Tier

/-!
# A Taylor estimate with parameters

Factor out small coordinates from functions vanishing to an order.
Used to compare near-vertex maps, jointly in position and bearing.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open scoped SmoothBranching.Ultra.Grow Vec

open MeasureTheory

variable {A E X Y : Type}
variable [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {β : Budget} {p : Hy A} {a r : Hy ℝ}

/-- Jets on a plot through the parameter, with small coordinates at rate `r`. -/
def Hold (β : Budget) (a r : Hy ℝ) (p : Hy A) (f : Hy (A → X → Y)) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Hy E} {u : Hy (E → A)} {v : Hy (E → X)},
    ‖z‖ ≲[β] 1 → Ev (u z = p) → AllJetAt β 1 u z → AllJetAt β r v z →
      AllJetAt β a (fun t => f (u t) (v t)) z

/-- Unscaled bounds through parameter and any small coordinate. -/
def Full (β : Budget) (a r : Hy ℝ) (p : Hy A) (f : Hy (A → X → Y)) : Prop :=
  ∀ ⦃x : Hy X⦄, ‖x‖ ≲[β] r →
    AllJetAt β a (Function.uncurry f) (p,x)

variable {f : Hy (A → X → Y)}

lemma Full.hit (h : Full β a r p f) {u : Hy A} {x : Hy X}
    (e : Ev (u = p)) (g : ‖x‖ ≲[β] r) :
    AllJetAt β a (Function.uncurry f) (u,x) :=
  (h g).congr_point (e.mono fun e => Prod.ext e.symm rfl)

lemma Full.hold (h : Full β a r p f) (hr : r ≲[β] 1) :
    Hold β a r p f :=
  fun _ e ju jv => (ju.prodMk (jv.mono hr)).comp_left (h.hit e jv.val)

open ContinuousLinearMap in
lemma right_diff {x : Hy X} (h : AllJetAt β a (Function.uncurry f) (p,x)) :
    AllJetAt β a (fun t : A × X => fderiv ℝ (f t.1) t.2) (p,x) := by
  let L := (compL ℝ X (A × X) Y).flip (inr ℝ A X)
  have j : AllJetAt β a (fun t => L (fderiv ℝ (Function.uncurry f) t)) (p,x) := by
    simpa only [one_mul] using! h.fderiv.clm_comp (L:=L) (B:=1) (by ugrow [])
  apply j.congr
  filter_upwards [(h 1).cd] with _ h
  filter_upwards [h.eventually (by simp)] with t ht
  exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp (f:=fun x => (t.1,x)) t.2
    ((hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id _))).fderiv

lemma Full.der (h : Full β a r p f) :
    Full β a r p (fun u => fderiv ℝ (f u)) :=
  by intro x hx; exact right_diff (f:=f) (x:=x) (p:=p) (h hx)

variable [CompleteSpace Y]

lemma fold {f : X → Y} {x : X} (e : f 0 = 0)
    (s : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (t • x)) :
    f x = ∫ t in Icc (0 : ℝ) 1, fderiv ℝ f (t • x) x := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => f (t • x))]
  · simp [e]
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    exact ((s t ht).differentiableAt_one).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id' t).smul_const x)
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (fun t ht => ?_)
    exact ((((s t ht).fderiv_right (m:=0) le_rfl).continuousAt.comp (f:=fun t : ℝ => t • x)
      (continuousAt_id.smul continuousAt_const)).clm_apply continuousAt_const).continuousWithinAt

lemma Full.step (h : Full β a r p f)
    (zero : Ev (∀ᶠ q in 𝓝 p, f q 0 = 0))
    {b : Hy ℝ} (k : Hold β b r p (fun q => fderiv ℝ (f q))) :
    Hold β (b * r) r p f := by
  intro E _ _ z u v gz e ju jv
  let F : Hy (E → ℝ → Y) := fun w t => fderiv ℝ (f (u w)) (t • v w) (v w)
  have i : AllJetAt β (b * r) (fun w => ∫ t in Icc (0 : ℝ) 1, F w t) z := by
    have j {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
        AllJetAt β (b * r) (Function.uncurry F) (z,t) := by
      have g : t ≲[β] 1 := by ugrow [ht.left,ht.right]
      exact (k (z:=(z,t)) (u:=fun w => u w.1) (v:=fun w => w.2 • v w.1)
        (by rigrow [gz,g]) e (by rijet [ju,gz,g]) (by rijet [jv,gz,g])).clm_apply
        (g:=fun w => v w.1) (B:=r) (by rijet [jv,gz,g])
    simpa using AllJetAt.setIntegral_compact (μ:=volume) (K:=Icc (0:ℝ) 1) (f:=F)
      (.of_forall (by intro; exact isCompact_Icc)) (fun _ => j)
  have s : Ev (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry f) (u z, t • v z)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    simpa using (h.hit (x:=t • v z) e (by rigrow [ht.left,ht.right,jv.val]) 1).cd
  apply i.congr
  filter_upwards [s,zero,e,(ju 0).cd,(jv 0).cd] with _ s zero e du dv
  rw [← e] at zero
  have l : ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ 1 (Function.uncurry f) (u w,t • v w) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => ?_)
    have c : ContinuousAt (fun a : E × ℝ => (u a.1,a.2 • v a.1)) (z,t) :=
      (du.continuousAt.comp (x:=(z,t)) (f:=Prod.fst) continuousAt_fst).prodMk
        (continuousAt_snd.smul (dv.continuousAt.comp (x:=(z,t)) (f:=Prod.fst) continuousAt_fst))
    exact c.eventually ((s t ht).eventually (by simp))
  filter_upwards [l,du.continuousAt.eventually zero] with w hw e
  refine fold e (fun t ht => ?_)
  exact (hw t ht).comp (f:=fun x => (u w,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma Full.second (h : Full β a r p f) (hr : r ≲[β] 1)
    (val : Ev (∀ᶠ q in 𝓝 p, f q 0 = 0))
    (first : Ev (∀ᶠ q in 𝓝 p, fderiv ℝ (f q) 0 = 0)) :
    Hold β ((a * r) * r) r p f :=
  h.step val (h.der.step first (h.der.der.hold hr))

lemma Full.third (h : Full β a r p f) (hr : r ≲[β] 1)
    (val : Ev (∀ᶠ q in 𝓝 p, f q 0 = 0))
    (first : Ev (∀ᶠ q in 𝓝 p, fderiv ℝ (f q) 0 = 0))
    (second : Ev (∀ᶠ q in 𝓝 p, fderiv ℝ (fderiv ℝ (f q)) 0 = 0)) :
    Hold β (((a * r) * r) * r) r p f :=
  h.step val (h.der.second hr first second)

lemma second {f : Hy (X → Y)} (hr : r ≲[β] 1)
    (h : ∀ {x : Hy X}, ‖x‖ ≲[β] r → AllJetAt β a f x)
    (val : Ev (f 0 = 0)) (first : Ev (fderiv ℝ f 0 = 0))
    {z : Hy E} {u : Hy (E → X)} (gz : ‖z‖ ≲[β] 1) (ju : AllJetAt β r u z) :
    AllJetAt β (a * r * r) (fun t => f (u t)) z := by
  have k : Full β a r (0 : Hy ℝ) (fun _ => f) := by
    intro x hx
    exact .comp_left (f:=Prod.snd) (by rijet [hx,hr]) (h hx)
  exact k.second hr (val.mono fun e => .of_forall fun _ => e)
    (first.mono fun e => .of_forall fun _ => e)
    (u:=fun _ => 0) gz (.of_forall rfl) (by rijet []) ju

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Tier

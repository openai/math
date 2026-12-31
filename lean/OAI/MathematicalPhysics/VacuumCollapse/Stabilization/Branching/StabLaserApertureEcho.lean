module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Echoes

Some translation rules at the level of jet estimates. Transfer of far
profiles under echo translation.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching

open Filter Set
open scoped Topology

noncomputable section

namespace Ultra
open SmoothBranching.Ultra

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (X → E)} {v x y : Hy X}

variable {k : Hy ℕ} {b : Budget} {A : Hy ℝ}

lemma cd_slide (h : Ev (ContDiffAt ℝ k f y))
    (e : Ev (x - v = y)) (l : Ev (g =ᶠ[𝓝 x] fun z => f (z-v))) :
    Ev (ContDiffAt ℝ k g x) := by
  filter_upwards [h,e,l] with _ h e l
  rw [← e] at h
  exact (h.comp x (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq l

lemma jnorm_slide (e : Ev (x - v = y)) (l : Ev (g =ᶠ[𝓝 x] fun z => f (z-v))) :
    Ev (jnorm k g x = jnorm k f y) := by
  filter_upwards [e,l] with _ e l
  rw [← e, jnorm_congr l]
  simp only [sub_eq_add_neg]
  exact jnorm_comp_add_right ..

lemma JetAt.slide (h : JetAt b k A f y)
    (e : Ev (x - v = y)) (l : Ev (g =ᶠ[𝓝 x] fun z => f (z-v))) :
    JetAt b k A g x :=
  ⟨cd_slide h.cd e l, .trans (.of_ev_eq (jnorm_slide e l)) h.bound⟩

lemma AllJetAt.slide (h : AllJetAt b A f y)
    (e : Ev (x - v = y)) (l : Ev (g =ᶠ[𝓝 x] fun z => f (z-v))) :
    AllJetAt b A g x :=
  fun k => (h k).slide e l

open Branching.Stab.Laser SmoothBranching.Stab.Laser Stab.Laser.Far

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far.FadesAt.slide {ω : Scale} (h : FadesAt ω f y)
    (e : Ev (x - v = y)) (l : Ev (g =ᶠ[𝓝 x] fun z => f (z-v))) :
    FadesAt ω g x :=
  fun n => ⟨cd_slide (h n).1 e l,
    fun b => (h n).2 (b.trans (.of_ev_eq (jnorm_slide e l)))⟩

end Ultra

namespace WJ
open SmoothBranching.WJ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma pd_slide (i : Fin 4) (f : V 4 → E) (v : V 4) :
    pd i (fun y => f (y-v)) = fun x => pd i f (x-v) := by
  funext x
  unfold pd
  simp only [sub_eq_add_neg, fderiv_comp_add_right]

lemma j2_slide (f : V 4 → E) (v x : V 4) : j2 (fun y => f (y-v)) x = j2 f (x-v) := by
  unfold j2 j1 grad hess
  simp only [pd_slide]

lemma jCov_slide (f : V 4 → ℝ) (v x : V 4) :
    jCov (fun y => f (y-v)) x = jCov f (x-v) := by
  unfold jCov grad hess
  simp only [pd_slide]

lemma grad_slide (f : V 4 → E) (v x : V 4) :
    grad (fun y => f (y-v)) x = grad f (x-v) :=
  funext fun i => congrFun (pd_slide i f v) x

local notation "Z" => V 4 × ℝ

private lemma dTheta_slide (f : Z → E) (v : Z) :
    dTheta (fun y => f (y-v)) = fun x => dTheta f (x-v) := by
  funext x
  unfold dTheta
  simp only [sub_eq_add_neg, fderiv_comp_add_right]

private lemma dSpace_slide (i : Fin 4) (f : Z → E) (v : Z) :
    dSpace i (fun y => f (y-v)) = fun x => dSpace i f (x-v) := by
  funext x
  unfold dSpace
  simp only [sub_eq_add_neg, fderiv_comp_add_right]

lemma jFast_slide (f : Z → E) (v x : Z) :
    jFast (fun y => f (y-v)) x = jFast f (x-v) := by
  simp only [jFast, dSpace_slide, dTheta_slide]

end WJ

namespace Stab.Laser
open SmoothBranching.Stab SmoothBranching.Stab.Laser

open Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Ultra SmoothBranching.Ultra GlobalK
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Next.Rep
open SmoothBranching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next.Rep

/-- Shift a representative by translation. -/
def slide (r : Rep) (v : Sp) : Rep :=
  (fun x => r.g (x-v), fun z => r.amp (z - (v,0)), fun x => r.φ (x-v))

lemma slide_amp (r : Rep) (v x : Sp) (t : ℝ) :
    (r.slide v).amp (x,t) = r.amp (x-v,t) :=
  congrArg r.amp (Prod.ext rfl (sub_zero t))

lemma slide_eval (r : Rep) (v : Sp) (k : ℝ) (x : Sp) :
    (r.slide v).eval k x = r.eval k (x-v) := by
  simp only [eval, Pi.add_apply, Pi.smul_apply, Function.comp_apply, angle, slide_amp]
  rfl

variable (r : Rep) (v : Sp) (F : QForm E SymIx) (k : ℝ) {p q : Sp → E}

lemma slide_del (z : Pad) (h : q z.1 = p (z.1-v)) :
    ((r.slide v).defect F k q).1 z = (r.defect F k p).1 (z - (v,0)) := by
  simp only [defect, h, slide, g, amp, φ, j2_slide, jCov_slide, jFast_slide]
  rfl

lemma slide_eik (x : Sp) (h : q x = p (x-v)) :
    ((r.slide v).defect F k q).2 x = (r.defect F k p).2 (x-v) := by
  simp only [defect, h, slide, g, φ, grad_slide]

end Next.Rep

namespace Far

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

variable {K : Key}

private lemma rays_sub {x : Sp} {w} (h : x ∈ rays K w) (n : ℤ) :
    x - K.fleet.step n ∈ rays K w := by
  rw [sub_eq_add_neg, ← K.fleet.step_neg]
  exact ⟨Ray.Fleet.add_mem_lanes h.1 _, by rw [K.fleet.label_add]; exact h.2⟩

private lemma off_sub {x : Sp} (h : x ∉ spine K) (n : ℤ) :
    x - K.fleet.step n ∉ spine K := by
  intro hm
  apply h
  rw [← sub_add_cancel x (K.fleet.step n)]
  exact ⟨Ray.Fleet.add_mem_lanes hm.1 _, by rw [K.fleet.label_add]; exact hm.2⟩

variable {F : QForm E SymIx} {p q : Hy (Sp → E)} {u w : Hy TenField} {r : Hy Rep} {y : Sp}

private lemma tendsto_sub (x v : Sp) : Tendsto (fun z => z - v) (𝓝 x) (𝓝 (x-v)) :=
  (continuous_id.sub continuous_const).tendsto _

lemma At.slide {x : Hy Sp} (n : ℤ)
    (h : At K F p u r (y - K.fleet.step n) (x - K.fleet.step n))
    (base : ∀ z, K.base z = K.base (z - K.fleet.step n))
    (hq : Ev (q =ᶠ[𝓝 x] fun z => p (z - K.fleet.step n)))
    (hw : Ev (w =ᶠ[𝓝 x] fun z => u (z - K.fleet.step n))) :
    At K F q w (r.slide (K.fleet.step n)) y x := by
  let v := K.fleet.step n
  have e : Ev (x-v = x-v) := .of_forall rfl
  have ee (t : Hy ℝ) : Ev ((x,t) - (v,0) = (x-v,t)) :=
    .of_forall (Prod.ext rfl (sub_zero t))
  constructor
  · exact h.slow.slide e (.of_forall (.of_forall fun z => congrArg (_ - ·) (base z)))
  · intro hy
    refine (h.phase (rays_sub hy n)).slide e (.of_forall (.of_forall fun z => ?_))
    have ph := K.fleet.phase_add (z-v) n
    rw [show z-v + K.fleet.step n = z from sub_add_cancel ..] at ph
    exact congrArg (_ - ·) ph
  · exact fun t => (h.amp t).slide (ee t) (.of_forall (.of_forall fun _ => rfl))
  · filter_upwards [h.circular] with _ hc
    filter_upwards [(tendsto_sub x v).eventually hc] with z hz
    simpa only [Rep.slide_amp] using hz
  · intro hy
    filter_upwards [h.support (off_sub hy n)] with _ hs
    filter_upwards [(tendsto_sub x v).eventually hs] with z hz
    simpa only [Rep.slide_amp] using hz
  · intro t
    apply (h.del t).slide (ee t)
    filter_upwards [hq] with _ hq
    filter_upwards [(continuous_fst.tendsto (x,t)).eventually hq] with z hz
    exact r.slide_del _ _ _ z hz
  · intro hy
    exact (h.eik (rays_sub hy n)).slide e
      (hq.mono fun l => l.mono fun z hz => r.slide_eik _ _ _ z hz)
  · exact h.eval.slide e (hw.mono fun l =>
      l.mono fun z hz => congrArg₂ (· - ·) hz (r.slide_eval ..))

/-- Transfer a regular profile by echo translation, assuming agreement
on a neighborhood (named on the side of the original profile). -/
lemma Regular.slide (n : ℤ)
    (h : Regular K F p u r (y - K.fleet.step n))
    (base : Function.Periodic K.base (K.fleet.step n))
    {D : Set Sp} (op : IsOpen D) (hy : y - K.fleet.step n ∈ D)
    (hq : Ev (∀ z ∈ D, q (z + K.fleet.step n) = p z))
    (hw : Ev (∀ z ∈ D, w (z + K.fleet.step n) = u z)) :
    Regular K F q w (r.slide (K.fleet.step n)) y := by
  intro x hx
  have near := hx.map (tendsto_sub y (K.fleet.step n))
  apply At.slide n (h _ near)
  · intro z
    simpa only [sub_add_cancel] using base (z - K.fleet.step n)
  · filter_upwards [hq, near.ev (op.eventually_mem hy)] with _ hq hxD
    filter_upwards [(tendsto_sub ..).eventually (op.eventually_mem hxD)] with z hz
    simpa only [sub_add_cancel] using hq _ hz
  · filter_upwards [hw, near.ev (op.eventually_mem hy)] with _ hw hxD
    filter_upwards [(tendsto_sub ..).eventually (op.eventually_mem hxD)] with z hz
    simpa only [sub_add_cancel] using hw _ hz

end Far

end Stab.Laser

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

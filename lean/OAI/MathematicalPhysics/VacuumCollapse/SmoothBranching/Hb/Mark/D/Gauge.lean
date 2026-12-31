module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D.Transition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.SpinMapped
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Gauge motion, including phases

Part of `TransitionAPI.gauge`.

* `inverts_back`, `Make.warp` construct the two maps and metric motion.
* `Script` sets this up for a through-top reading experiment.
  Red and bridge covariances, and `shift` choice of offsets.
* `Replay` calculations: transport of the frames and red optical phase.
* After moving raw gate data and offsets the samples are `Aligned`.
* `Retouched.success`: if we further adjust the coordinate and quotient
  polynomials, and slide origin and lateral coordinates at links
  by common-level projection, this alignment preserves all the rows.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

open MarkKit
open SmoothBranching.Extensions

@[elab_without_expected_type] lemma post {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ∞ω} {f : E → A} {g : A → B} {x y}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g y)
    (e : f x = y := by rfl) :
    ContDiffAt ℝ n (fun z => g (f z)) x := by subst y; exact hg.comp x hf

section Back
variable {E : Type} [NormedAddCommGroup E]

def root (r : E → E) : E :=
  Classical.epsilon fun d => r d = 0 ∧ ∀ e, r e = 0 → ‖d‖ ≤ ‖e‖

lemma root_eq {r : E → E} {d : E} (he : r d = 0)
    (hu : ∀ e, ‖e‖ ≤ ‖d‖ → r e = 0 → e = d) : root r = d := by
  have hd e (h : r e = 0) : ‖d‖ ≤ ‖e‖ :=
    le_of_not_gt fun a => a.ne (congrArg norm (hu _ a.le h))
  have hs : r (root r) = 0 ∧ ∀ e, r e = 0 → ‖root r‖ ≤ ‖e‖ :=
    Classical.epsilon_spec (p := fun d => r d = 0 ∧ ∀ e, r e = 0 → ‖d‖ ≤ ‖e‖)
      ⟨d,he,hd⟩
  exact hu _ (hs.2 d he) hs.1

/-- Local inverse, chosen equivariantly under echoes. -/
def back (F : E → E) (y : E) : E := y + root fun d => F (y+d) - y

lemma back_fixed {F : E → E} {x} (h : F x = x) : back F x = x := by
  unfold back
  rw [root_eq (d := 0) (by simp [h]) (by simp), add_zero]

lemma back_echo {F : E → E} {q} (h : ∀ y, F (y+q) = F y + q) (y) :
    back F (y+q) = back F y + q := by
  unfold back
  rw [show (fun d => F (y+q+d) - (y+q)) = fun d => F (y+d)-y from
    funext fun d => by rw [add_right_comm,h,add_sub_add_right_eq_sub], add_right_comm]

variable [NormedSpace ℝ E]

structure Inverts (n : ℕ∞ω) (F H : ℝ → E → E) (x : E) : Prop where
  cdF : ContDiffAt ℝ n (fun y => F y.1 y.2) (0,x)
  cdH : ContDiffAt ℝ n (fun y => H y.1 y.2) (0,x)
  f0 : F 0 =ᶠ[𝓝 x] id
  h0 : H 0 =ᶠ[𝓝 x] id
  left : ∀ᶠ y in 𝓝 (0,x), H y.1 (F y.1 y.2) = y.2
  right : ∀ᶠ y in 𝓝 (0,x), F y.1 (H y.1 y.2) = y.2

variable {n : ℕ∞ω} {F H : ℝ → E → E} {x : E}

lemma Inverts.symm (h : Inverts n F H x) : Inverts n H F x :=
  ⟨h.cdH, h.cdF, h.h0, h.f0, h.right, h.left⟩

lemma Inverts.map (h : Inverts n F H x) :
    Tendsto (fun y => (y.1, F y.1 y.2)) (𝓝 (0,x)) (𝓝 (0,x)) :=
  continuousAt_fst.tendsto.prodMk_nhds (h.cdF.continuousAt.tendsto.trans_eq
    (congrArg nhds h.f0.self_of_nhds))

lemma inverts_back [CompleteSpace E] (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ n (fun y => F y.1 y.2) (0,x)) (hf0 : F 0 =ᶠ[𝓝 x] id) :
    Inverts n F (fun t => back (F t)) x := by
  let R (p : (ℝ × E) × E) := F p.1.1 (p.1.2 + p.2) - p.1.2
  have hc : ContDiffAt ℝ n R ((0,x),0) := by
    have cg := hf
    rw [← add_zero x] at cg
    exact (post (x := ((0,x),0)) (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.add contDiffAt_snd)) cg).sub contDiffAt_fst.snd
  have he : (fun d => R ((0,x),d)) =ᶠ[𝓝 0] id := by
    have ht : Tendsto (fun d => x+d) (𝓝 0) (𝓝 x) := by
      simpa using! (continuousAt_const (y := x)).add (continuousAt_id (x := 0)) |>.tendsto
    exact (ht.eventually hf0).mono fun d hd =>
      show F 0 (x+d)-x = d by rw [hd,id_eq,add_sub_cancel_left]
  obtain ⟨_,r,hr,h0,_,heq,_,hu⟩ := (hc.tendsCAt (l := (⊥ : Filter Unit))).exists_implicit hn
    he.self_of_nhds (by rw [he.fderiv_eq, fderiv_id]; exact ⟨.refl .., rfl⟩)
  have hb : ∀ᶠ y in 𝓝 (0,x), back (F y.1) y.2 = y.2 + r y := by
    obtain ⟨u,um,v,vm,hu'⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨ε,hε,hv⟩ := Metric.mem_nhds_iff.mp vm
    have hr0 := hr.contDiffAt.continuousAt.tendsto
    rw [h0] at hr0
    filter_upwards [um,heq,hr0.eventually (Metric.ball_mem_nhds _ hε)] with y hy hy' hyn
    unfold back
    refine congrArg _ (root_eq ?_ fun e le => ?_)
    · exact hy'
    exact hu' (a := (y,e)) ⟨hy,hv (mem_ball_zero_iff.mpr
      (le.trans_lt (mem_ball_zero_iff.mp hyn)))⟩
  refine ⟨hf,(contDiffAt_snd.add hr.contDiffAt).congr_of_eventuallyEq hb,hf0,
    hf0.mono fun _ => back_fixed,?_, (hb.and heq).mono fun y h => ?_⟩
  · have ht := hf.continuousAt.tendsto
    rw [hf0.self_of_nhds,id_eq] at ht
    have ht' := continuousAt_fst.tendsto.prodMk_nhds ht
    have hd := continuousAt_snd.tendsto.sub ht
    rw [sub_self] at hd
    filter_upwards [ht'.eventually hb,(ht'.prodMk_nhds hd).eventually hu] with y he hy
    have e : y.2 - F y.1 y.2 = r (y.1,F y.1 y.2) := hy (by simp [R])
    exact he.trans (by rw [← e]; simp)
  · rw [h.1]
    exact sub_eq_zero.mp h.2

end Back

section
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ∞ω}

lemma sliced_tends {f : ℝ → E → Y} {t x}
    (h : ContDiffAt ℝ n (fun y => f y.1 y.2) (t,x)) :
    TendsCAt n (𝓝 t) f (f t) x :=
  ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen h.tendsCAt

lemma slice {f : ℝ → E → Y} {t x}
    (h : ContDiffAt ℝ n (fun y => f y.1 y.2) (t,x)) :
    ContDiffAt ℝ n (f t) x :=
  (sliced_tends h).contDiffAt

lemma cd_jac {f : ℝ → V 4 → V 4} {t x}
    (h : ContDiffAt ℝ (n+1) (fun y => f y.1 y.2) (t,x)) :
    ContDiffAt ℝ n (fun y => jacmat (f y.1) y.2) (t,x) := by
  have hd : ContDiffAt ℝ n (fun y => fderiv ℝ (f y.1) y.2) (t,x) :=
    ContDiffAt.fderiv (f := fun y => f y.1)
      (post (contDiffAt_fst.fst.prodMk contDiffAt_snd) h) contDiffAt_snd le_rfl
  exact contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (hd.clm_apply contDiffAt_const) i

end

lemma echo_jac {F : V 4 → V 4} {q} (h : ∀ x, F (x+q) = F x + q) :
    Function.Periodic (jacmat F) q := fun x => ext_of_mulVec_single fun _ => by
  rw [jacmat_mulVec,jacmat_mulVec,← fderiv_comp_add_right,funext h,fderiv_add_const]

variable {j : Job} {k : MarkKit} {U : Set (V 4)} {g v : Met} {z : Knob → ℝ} {p : Program}
  {F : ℝ → V 4 → V 4} {H : ℝ → Change} {G : ℝ → Met} {x : V 4}

structure Warp (j : Job) (U) (g : Met) (F : ℝ → V 4 → V 4)
    (H : ℝ → Change) (G : ℝ → Met) : Prop where
  metricPath : MetricPath j (2+j.loss) (interior U) G 0
  g0 : G 0 = g
  id : (H 0).f = id
  sign t : (H t).σ = 1
  echo_f t x : (H t).f (x + tx j.P 0) = (H t).f x + tx j.P 0
  echo_w t : Function.Periodic (H t).w (tx j.P 0)
  inv {x : V 4} (hx : x ∈ interior U) :
    Inverts (3+j.loss : ℕ) F (fun t => (H t).f) x
  maps {x : V 4} (hx : x ∈ interior U) :
    ∀ᶠ y in 𝓝 (0,x), (H y.1).At g (G y.1) y.2 ∧
      (H y.1).w y.2 = Real.exp (y.2 0 - (H y.1).time y.2)

namespace Make
variable {X : V 4 → V 4}

def go (X : V 4 → V 4) (t : ℝ) : Change :=
  ⟨fun x => x + t • X x, fun x => Real.exp (- (t * X x 0)), 1⟩

def undo (X : V 4 → V 4) (t : ℝ) : Change :=
  (go X t).inverse (back (go X t).f)

lemma f0 : (go X 0).f = id := funext fun _ => by simp [go]

lemma w0 : (go X 0).w = fun _ => 1 := funext fun _ => by simp [go]

lemma jac0 : (go X 0).jac x = 1 := by rw [Change.jac,f0,jacmat_id]

lemma frame0 : (go X 0).frame x = 1 := by rw [Change.frame,w0,jac0,one_smul]

lemma metric0 : (go X 0).metric g = g :=
  funext fun _ => by rw [Change.metric,f0,frame0,pull_one,id_eq]

lemma ready (hx : Regular g x) : (go X 0).Ready g x := by
  obtain ⟨u,hu⟩ := hx.sliced.good.exists_time
  refine ⟨by rwa [f0], by rw [f0]; exact contDiffAt_id, by rw [w0]; exact contDiffAt_const,
    by rw [w0]; exact one_pos, one_pow _, metric0.symm ▸ hx.sliced, ?_⟩
  rw [metric0]
  exact ⟨u, hu, by rw [jac0,one_mulVec]; exact mul_pos one_pos ((Cone.ofSlice_time ..).mp hu).2⟩

lemma jac_t (hx : DifferentiableAt ℝ X x) (t : ℝ) :
    (go X t).jac x = 1 + t • jacmat X x := by
  refine ext_of_mulVec_single fun i => ?_
  rw [add_mulVec,one_mulVec,smul_mulVec,jacmat_mulVec,Change.jac,jacmat_mulVec,
    show (go X t).f = id + t • X from rfl,
    fderiv_add differentiableAt_id (hx.const_smul t),fderiv_id,fderiv_const_smul_field]
  rfl

lemma deriv (hx : DifferentiableAt ℝ X x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t => (go X t).metric g x)
      (fderiv ℝ g x (X x) + ((jacmat X x)ᵀ * g x + g x * jacmat X x) -
        (2 * X x 0) • g x) 0 := by
  have df : HasDerivAt (fun t => (go X t).f x) (X x) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const (X x)).const_add x)
  have dw : HasDerivAt (fun t => (go X t).w x) (-X x 0) 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).mul_const (X x 0)).neg.exp
  have dj : HasDerivAt (fun t => (go X t).jac x) (jacmat X x) 0 := by
    simpa [jac_t hx] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (jacmat X x)).const_add 1)
  have d : HasDerivAt (fun t => (go X t).frame x) (jacmat X x + (-X x 0) • 1) 0 := by
    simpa only [w0,jac0,one_smul] using! dw.smul dj
  have dg := HasFDerivAt.comp_hasDerivAt 0 (l := _) (by rw [f0]; exact hg.hasFDerivAt) df
  convert! ((d.matrix_transpose.matrix_mul dg).matrix_mul d) using 1
  simp only [frame0,Function.comp_apply,f0,id_eq,transpose_add,transpose_one,transpose_smul,one_mul,mul_one,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  rw [two_mul, add_smul, neg_smul]
  abel

local macro "orders" : tactic => `(tactic| ((try unfold Job.loss); norm_cast; omega))

lemma warp [ChangeAPI] (hg : MetricOn (3+j.loss) (interior U) g)
    (gp : Function.Periodic g (tx j.P 0))
    (xp : Function.Periodic X (tx j.P 0))
    (xc : ∀ x ∈ interior U, ContDiffAt ℝ (3+j.loss : ℕ) X x) :
    Warp j U g (fun t => (go X t).f) (undo X) (fun t => (go X t).metric g) := by
  let q := tx j.P (0 : V 3)
  have ep t y : (go X t).f (y+q) = (go X t).f y + q :=
    show y+q + t • X (y+q) = _ by rw [xp y,add_right_comm]; rfl
  have wp t : Function.Periodic (go X t).w q :=
    fun y => by simp only [go, q, xp y]
  have iv x hx : Inverts (3+j.loss : ℕ) (fun t => (go X t).f)
      (fun t => (undo X t).f) x :=
    inverts_back (by orders)
      (contDiffAt_snd.add (contDiffAt_fst.smul (post contDiffAt_snd (xc x hx))))
      (by rw [f0])
  have wc x hx : ContDiffAt ℝ (3+j.loss : ℕ) (fun y => (go X y.1).w y.2) (0,x) :=
    (contDiffAt_fst.mul (contDiffAt_pi.mp (post contDiffAt_snd (xc x hx)) 0)).neg.exp
  have bl : BaseLimit (𝓝 (0:ℝ)) (fun _ => g) g (interior U) :=
    ⟨isOpen_interior, fun x hx => (hg x hx).1,
      fun x hx => tendsto_snd.eventually (hg x hx).1.eventually,
      fun x hx => ((hg x hx).2.of_le bot_le).tendsCAt⟩
  have near x (hx : x ∈ interior U) : ∀ᶠ y in 𝓝 (0,x), (go X y.1).Ready g y.2 := by
    rw [nhds_prod_eq]
    exact (ready (X := X) (hg x hx).1).stable
      ⟨(sliced_tends (iv x hx).cdF).of_le (by orders),
       (sliced_tends (wc x hx)).of_le (by orders), .of_forall fun _ => rfl⟩ bl
      (by rwa [f0])
  refine ⟨⟨?_,fun x hx => (near x hx).mono fun _ a => a.sliced, ?_⟩, metric0,
    funext (fun _ => back_fixed (by rw [f0]; rfl)), fun _ => rfl,
    fun t => back_echo (ep t), ?_, fun hx => iv _ hx, ?_⟩
  · intro x hx
    have c := (iv x hx).cdF
    exact ((post c (hg x hx).2 (by rw [f0]; rfl)).of_le (by orders)).pull
      (((wc x hx).of_le (by orders)).smul (cd_jac (f := fun t => (go X t).f) (c.of_le (by orders))))
  · exact .of_forall fun t y => by
      unfold Change.metric Change.frame Change.jac
      rw [ep t, gp _, wp t y, echo_jac (ep t) y]
  · exact fun t y => by
      unfold undo Change.inverse
      dsimp
      rw [back_echo (ep t) y, wp t _]
  · intro x hx
    have i := iv x hx
    have m := i.symm.map
    filter_upwards [m.eventually (near x hx), m.eventually i.left.eventually_nhds, i.right,
      (i.cdH.of_le (show 2 ≤ _ from by orders)).eventually (by decide)]
      with y hy he e c
    constructor
    · have c' := slice (f := fun t => (undo X t).f) (x := y.2) (t := y.1) c
      rw [← e] at c' ⊢
      exact hy.toAt.inverse c' ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he)
    · let b := (undo X y.1).f y.2
      have eq : b 0 + y.1 * X b 0 = y.2 0 := congrFun e 0
      change (Real.exp (- (y.1 * X b 0)))⁻¹ = Real.exp (y.2 0 - b 0)
      rw [← Real.exp_neg,neg_neg,← eq,add_sub_cancel_left]

end Make

lemma Warp.velocity (w : Warp j U g F H G) (vp : Function.Periodic v (tx j.P 0))
    (hd : ∀ x ∈ interior U, HasDerivAt (fun t => G t x) (v x) 0) :
    Variation j U v := by
  refine ⟨fun x hx => (Stab.MR.tendsC_path ((w.metricPath.cd x hx).of_le (by norm_cast; omega))
    ((isOpen_interior.eventually_mem hx).mono hd)).contDiffAt, ?_,vp⟩
  intro x hx
  have he : (fun t => G t x) =ᶠ[𝓝 0] (fun t => (G t x)ᵀ) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (w.metricPath.sliced x hx)).mono fun _ h => h.isSymm.eq.symm
  exact ((hd x hx).matrix_transpose.congr_of_eventuallyEq he).unique (hd x hx)

lemma regular_echo {q} (h : Regular g x) (gp : Function.Periodic g q) :
    Regular g (x+q) := by
  have hc := post (x := x+q) (contDiffAt_id.sub contDiffAt_const) h.cd (add_sub_cancel_right x q)
  have ht : Tendsto (fun y => y-q) (𝓝 (x+q)) (𝓝 x) := by
    exact (continuousAt_id.tendsto.sub_const q).trans_eq (by simp)
  exact ⟨hc.congr_of_eventuallyEq (.of_forall fun y => (gp.sub_eq y).symm),
    (ht.eventually h.sliced_near).mono fun y hy => gp.sub_eq y ▸ hy⟩

lemma maps_echo {q} {C : Change} {g' : Met} (h : C.At g g' x)
    (gp : Function.Periodic g q) (gp' : Function.Periodic g' q)
    (fp : ∀ y, C.f (y+q) = C.f y + q) (wp : Function.Periodic C.w q) :
    C.At g g' (x+q) := by
  have jp : Function.Periodic C.jac q := echo_jac fp
  have mp : Function.Periodic (C.metric g') q := fun y => by
    unfold Change.metric Change.frame
    rw [fp,gp' _,wp y,jp y]
  refine ⟨regular_echo h.source gp, by rw [fp]; exact regular_echo h.target gp', ?_, ?_,
    by rw [wp x]; exact h.pos, h.sign, ?_,
    by unfold Change.Positive; rw [gp x, jp x]; exact h.positive⟩
  · have c := post (contDiffAt_id.sub contDiffAt_const) h.cd (add_sub_cancel_right x q)
    exact (c.add (contDiffAt_const (c := q))).congr_of_eventuallyEq
      (.of_forall fun y => by simpa using! fp (y-q))
  · have c := post (contDiffAt_id.sub contDiffAt_const) h.cd_w (add_sub_cancel_right x q)
    exact c.congr_of_eventuallyEq (.of_forall fun y => (wp.sub_eq y).symm)
  · have ht : Tendsto (fun y => y-q) (𝓝 (x+q)) (𝓝 x) :=
      (continuousAt_id.tendsto.sub_const q).trans_eq (by simp)
    exact (ht.eventually h.eqn).mono fun y e =>
      (gp.sub_eq y).symm.trans (e.trans (mp.sub_eq y))

namespace Warp
variable (w : Warp j U g F H G)
include w

lemma echo t (n : ℤ) (x) :
    (H t).f (x + tx (n*j.P) 0) = (H t).f x + tx (n*j.P) 0 := by
  have h : Function.Periodic (fun y => (H t).f y - y) (tx j.P 0) :=
    fun y => by dsimp; rw [w.echo_f, add_sub_add_right_eq_sub]
  have e := period_zsmul h n x
  rw [sub_add_eq_sub_sub, sub_right_comm] at e
  exact sub_eq_iff_eq_add.mp (sub_left_inj.mp e)

lemma cd_echo (hx : x ∈ echoes j.P (interior U)) :
    ContDiffAt ℝ (3+j.loss : ℕ) (fun y => (H y.1).f y.2) (0,x) := by
  obtain ⟨n,x,hx,rfl⟩ := hx
  let q := tx (n*j.P) (0 : V 3)
  have h := post (x := (0,x+q)) (contDiffAt_fst.prodMk
    (contDiffAt_snd.sub (contDiffAt_const (c := q)))) (w.inv hx).cdH (by simp)
  exact (h.add (contDiffAt_const (c := q))).congr_of_eventuallyEq
    (.of_forall fun y => by simpa [q] using! w.echo y.1 n (y.2-q))

lemma full (K) (hc : IsCompact K) (hi : K ⊆ interior U) :
    ∀ᶠ t in 𝓝 0, ∀ x ∈ echoes j.P K, (H t).At g (G t) x := by
  have near : ∀ᶠ t in 𝓝 0, ∀ x ∈ K, (H t).At g (G t) x :=
    hc.eventually_forall_of_forall_eventually fun _ hx =>
      (w.maps (hi hx)).mono fun _ h => h.1
  have p := w.metricPath.periodic
  have gp := p.self_of_nhds
  rw [w.g0] at gp
  filter_upwards [near,p] with t h hp
  rintro _ ⟨n,x,hx,rfl⟩
  exact maps_echo (h _ hx) (period_zsmul gp n) (period_zsmul hp n) (w.echo t n)
    (period_zsmul (w.echo_w t) n)

end Warp

structure Script (k : MarkKit) (j) (U) (g) (z) (p) (F) (H) (G : ℝ → Met)
    : Prop extends Tape k j U g z p G, Warp j U g F H G where
  top : j.tier = .top

namespace Script
variable (r : Script k j U g z p F H G)
include r
local notation "S" => k.sample j g z 0
local notation "M" => k.source j g

lemma depth : j.depth = j.d.J := by rw [Job.depth,r.top]; rfl

section
variable [Frame.ReadingAPI]

lemma ready : Prep k j U g z 0 := prep r.base.works r.mount.accepts

lemma mem {a} (ha : a ∈ j.c.cords) : p.event a ∈ interior U :=
  center_mem_eq r.mount ha ▸ r.ready.center_mem ha

omit [Frame.ReadingAPI] in
lemma through : Through g (interior U) 0 M j.P := r.mount.accepts.safe.through

lemma ray_mem {K} (h : Through g K 0 M j.P) (t) :
    Frame.point g M t ∈ echoes j.P K :=
  (loop_through r.job.1 r.mount.accepts.periodic echo_repeats (h.mono subset_echo)
    r.ready.red.fixed t).mem t right_mem_uIcc

lemma mapOn : ∀ᶠ t in 𝓝 0, Frame.MapOn j.P (H t) g M (G t) := by
  obtain ⟨K,hc,hi,h⟩ := through_one_fit r.through
  exact (r.full K hc hi).mono fun t m => ⟨r.sign _, r.echo_f t, r.echo_w t,
    fun u => m _ (r.ray_mem h u)⟩

lemma covariant [Frame.IntrinsicAPI] :
    ∀ᶠ t in 𝓝 0, Frame.Covariant j.a j.P (H t) g M (k.red j g) (G t) (k.source j (G t)) := by
  have hm u hu := r.through.mem u (Icc_subset_uIcc hu)
  have b : 2*j.a + 6 ≤ 2+j.loss := by unfold Job.loss; rw [ite_eq_left r.top]; omega
  have m := r.path.motion r.base (stay z) ⊥
  apply Frame.covariant r.ready.red
  · filter_upwards [r.mapOn,r.metricPath.periodic,(m.follows.facts m.two).present_near]
      using fun _ a b c => ⟨b,c.toFixed,a⟩
  · simpa [r.g0] using m.follows.continuous.tendsto
  · intro u hu
    simpa only [r.g0] using! (sliced_tends (r.metricPath.cd _ (hm u hu))).of_le (by exact_mod_cast b)
  · intro u hu
    rw [← nhds_prod_eq]; exact (r.plot4 _ (hm u hu)).regular
  · intro u hu
    have h := sliced_tends (f := fun t => (H t).f) (r.inv (hm u hu)).cdH
    rw [r.id] at h; exact h.of_le (by norm_cast; omega)

end

section
variable [GaugeAPI] {n : Node}

lemma push (hn : n ∈ j.c.nodes) : GaugePush j.P (spool k G n) G H (interior U) :=
  GaugeAPI.gaugePush isOpen_interior r.plot4 (r.cell hn)
    ((r.valid hn).and r.path.metric.periodic) (r.detune hn) (r.through_wide hn)
    r.id (.of_forall fun t => ⟨r.sign t, r.echo_f t⟩)
    (fun _ hx => (r.inv hx).cdH.of_le (by unfold Job.loss; norm_cast; omega))
    (fun _ hx => by rw [r.g0]; exact (r.maps hx).mono fun _ h => h.1)

lemma pinned (hn : n ∈ j.c.nodes) : ∀ᶠ t in 𝓝 0,
    k.detune j (G t) n = 0 ∧ ∀ w, (k.sample j (G t) w 0).rate n = (S).rate n := by
  filter_upwards [(r.push hn).pinned] with t h
  rw [← r.g0]
  exact ⟨h.1.zero, fun _ => congrArg (· / j.P) h.2⟩

lemma phases (hn : n ∈ j.c.nodes) (s : End) :
    ∃ δ : ℝ → ℝ, ∀ a, OnSide j.c n s a → ∀ᶠ y in 𝓝 (0,p.event a.cord),
      plain k j (G y.1) a ((H y.1).f y.2) = plain k j g a y.2 + δ y.1 := by
  obtain ⟨δ,h⟩ := (r.push hn).phases
  refine ⟨δ, ?_⟩
  rintro a ⟨ha,rfl,rfl⟩
  rw [← r.g0]
  exact h (r.pass ha) (r.mount₀.accepts.within a ha)

lemma shift [Frame.ReadingAPI] [CellAPI] :
    ∃ O : ℝ → Knob → ℝ, Curve z O ∧ (∀ t, ByOffset j z (O t)) ∧ ∀ a ∈ j.c.sockets,
      ∀ᶠ y in 𝓝 (0,p.event a.cord), ∀ w : Knob → ℝ,
        (∀ n, w (.speed n) = z (.speed n)) →
        (∀ n s, w (.offset n s) = O y.1 (.offset n s)) →
        (k.sample j (G y.1) w 0).U a y.2 = (S).U a (F y.1 y.2) := by
  let d a t x := z (.offset (a.bridge j.c) a.side) +
    (plain k j g a x - plain k j (G t) a ((H t).f x))/j.P
  have cd a (ha : a ∈ j.c.sockets) :
      ContDiffAt ℝ 1 (fun t => d a t (p.event a.cord)) 0 := by
    have m := r.inv (r.mem (cord ha))
    have c := post (x := (0,p.event a.cord))
      (contDiffAt_fst.prodMk (m.cdH.of_le (by norm_cast; omega))) (r.plain_cd ha)
      (Prod.ext rfl m.h0.self_of_nhds)
    exact contDiffAt_const.add ((contDiffAt_const.sub
      (post (contDiffAt_id.prodMk contDiffAt_const) c)).div_const _)
  have hb n s (hs : Socked j.c n s) :
      d hs.one 0 (p.event hs.one.cord) = z (.offset n s) := by
    simp only [id_eq,sub_self,zero_div,add_zero,d,r.g0,r.id,hs.spec.node,hs.spec.side]
  obtain ⟨O, co, fix, eq⟩ := offset r.job (stay z) p (fun _ => True) d cd hb (by
    intro n hn s
    obtain ⟨δ,h⟩ := r.phases hn s
    refine ⟨fun t => z (.offset n s) + -δ t / j.P, fun a ha => ?_⟩
    filter_upwards [h a ha] with y hy _
    dsimp only [d]
    rw [ha.node,ha.side,hy,sub_add_cancel_left])
  refine ⟨O,co,fix,fun a ha => ?_⟩
  have i := r.inv (r.mem (cord ha))
  filter_upwards [i.map.eventually (eq a ha),i.left] with y e h w ws wo
  rw [sample_U,sample_U,ws,wo,← e trivial]
  dsimp only [d]
  rw [h,mul_add j.P,mul_div_cancel₀ _ r.job.1.ne']
  congr 1
  abel

end

end Script

/-! ## Gate frame naturality -/

lemma pull_forward [ChangeAPI] {C : Change} {g' : Met} (h : C.At g g' x) :
    pull (g' (C.f x)) (C.jac x) = (C.w x)⁻¹ ^ 2 • g x := by
  rw [inv_pow,h.pull_jac,inv_smul_smul₀ (pow_ne_zero 2 h.pos.ne')]

lemma jac_factor {C : Change} (h : 0 < C.w x) (v : V 4) :
    C.jac x *ᵥ v = (C.w x)⁻¹ • (C.frame x *ᵥ v) := by
  rw [Change.frame,smul_mulVec,inv_smul_smul₀ h.ne']

structure GateShift (j : Job) (g : Met) (e : Bichar.Phase) (z z' : Knob → ℝ)
    (C : Change) : Prop where
  time (a) (ha : a ∈ j.c.gates) : z' (.gateTime a) = C.time (gateAt g z e a)
  pos (a) (ha : a ∈ j.c.emitters) :
    (fun i => z' (.gatePos a i)) = sp (C.f (gateAt g z e a))
  raw (a) (ha : a ∈ j.c.gates) :
    rawFrame z' a = C.jac (gateAt g z e a) * rawFrame z a
  init_time : z' .initTime = C.time (Frame.point g e (z .initTime))
  init (i) : rawInit z' i = C.jac (Frame.point g e (z .initTime)) *ᵥ rawInit z i

structure Replay (j : Job) (g g' : Met) (e e' : Bichar.Phase)
    (z z' : Knob → ℝ) (C : Change) : Prop extends GateShift j g e z z' C where
  frames : FramesOK j g z e
  red : Frame.Present j.a j.P g e
  cov : Frame.Covariant j.a j.P C g e (Frame.read j.a j.P g e) g' e'
  maps (a) (ha : a ∈ j.c.gates) : C.At g g' (gateAt g z e a)
  diff (t) : DifferentiableAt ℝ (redOptical j g' e') (Frame.point g' e' t)

namespace Replay
variable {g' : Met} {e e' : Bichar.Phase} {C : Change} {z' : Knob → ℝ} {a : Gate}
variable (h : Replay j g g' e e' z z' C)
include h
local notation "τ" => C.time ∘ Frame.point g e
local notation "xₐ" => gateAt g z e a

lemma gate (ha : a ∈ j.c.gates) : gateAt g' z' e' a = C.f xₐ := by
  by_cases w : a.kind = .write
  · rw [gateAt_write w, h.time a ha, gateAt_write w,h.cov.point_maps]
  · rw [gateAt,ite_eq_right w,logicEvent,h.pos a (emitter ha w),h.time a ha,Change.time]
    simp

lemma raw_col (ha : a ∈ j.c.gates) :
    (rawFrame z' a).col 0 = C.jac xₐ *ᵥ (rawFrame z a).col 0 := by rw [h.raw a ha]; rfl

lemma scale [ChangeAPI] (ha : a ∈ j.c.gates) :
    gateScale g' z' e' a = (C.w xₐ)⁻¹ * gateScale g z e a := by
  rw [gateScale,h.gate ha,h.raw_col ha]
  exact Spin.size_map (by have := (h.maps a ha).pos; positivity) (pull_forward (h.maps a ha)) _

lemma v_map (ha : a ∈ j.c.writes) :
    writePhase j g' z' e' a ∘ C.f =ᶠ[𝓝 xₐ] writePhase j g z e a := by
  obtain ⟨c,hc,eq⟩ := h.cov.optical_map Frame.unitNorms_OK Frame.unitNorms_OK
  have e : redOptical j g' e' ∘ C.f =ᶠ[𝓝 xₐ] c • redOptical j g e := by
    rw [gateAt_write (is_write ha), redOptical, h.cov.read_eq]
    exact eq _
  have A := at_write ha
  have d : DifferentiableAt ℝ (redOptical j g' e') (C.f xₐ) := by
    rw [← h.gate A, gateAt_write (is_write ha)]
    exact h.diff _
  have f := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ d ((h.maps a A).cd.differentiableAt (by decide)),
    fderiv_const_smul_field] at f
  filter_upwards [e] with y hy
  rw [Function.comp_apply,writePhase,writePhase,h.gate A,h.raw_col A,grad_dot,grad_dot,
    Change.jac,jacmat_mulVec, ← ContinuousLinearMap.comp_apply, f,
    Pi.smul_apply, _root_.smul_apply]
  change redOptical j g' e' (C.f y) = c * redOptical j g _ y at hy
  rw [hy,smul_eq_mul,mul_div_mul_left _ _ hc.ne']

variable [Frame.ReadingAPI]

local notation:max "send" t:arg => Spin.sent (g' (Frame.point g' e' (τ t)))
  (Prod.snd (ray g' 0 e' (τ t))) (C.frame (Frame.point g e t))

lemma seed : seedScreen g' z' e' = send (z .initTime) (seedScreen g z e) := by
  let q := h.cov.link h.red h.cov.red (z .initTime)
  have pos := (h.cov.valid (z .initTime)).pos
  unfold seedScreen
  rw [h.init_time]
  dsimp only
  rw [h.init,h.init,h.init,jac_factor pos,jac_factor pos,jac_factor pos,
    Spin.init_resize (inv_pos.mpr pos)]
  exact (q.sent_init h.frames.seed.1 _ _).symm

variable [CurvatureAPI] [ConformalAPI]

lemma screen (t) : redScreen g' z' e' (τ t) = send t (redScreen g z e t) := by
  rw [redScreen,h.seed,h.init_time]
  have ss := (h.cov.valid (z .initTime)).source.sliced
  exact funext fun i => h.cov.move_map h.red ((h.frames.seed.2.pos ss h.frames.seed.1).trans i) t

lemma frame [ChangeAPI] (ha : a ∈ j.c.gates) :
    gateFrame g' z' e' a = C.jac xₐ * gateFrame g z e a := by
  have pos := inv_pos.mpr (h.maps a ha).pos
  by_cases w : a.kind = .write
  · let t := z (.gateTime a)
    have tw : z' (.gateTime a) = τ t := by rw [h.time a ha,gateAt_write w]; rfl
    have ht := h.frames.write a (j.c.mem_writes.mpr ⟨ha,w⟩)
    simp only [gateFrame,w,↓reduceIte]
    rw [h.raw_col ha,jac_factor (h.maps a ha).pos,Spin.frame_resize pos]
    rw [gateAt_write w] at ht
    rw [gateAt_write w,gateAt_write w,tw,h.screen,
      ← (h.cov.link h.red h.cov.red t).mul_frame ht,
      Change.frame,smul_mul_assoc,inv_smul_smul₀ (h.cov.valid t).pos.ne']
  · simp only [gateFrame,ite_eq_right w, h.gate ha,h.raw a ha]
    exact Spin.repair_map pos (pull_forward (h.maps a ha)) _

end Replay

/-! ## Single-event covariance -/

structure Relate (m : ℕ) (g g' : Met) (F H : V 4 → V 4) (x : V 4) : Prop where
  left : ∀ᶠ y in 𝓝 (H x), H (F y) = y
  right : ∀ᶠ y in 𝓝 x, F (H y) = y
  cdF : ContDiffAt ℝ m F (H x)
  cdH : ContDiffAt ℝ m H x
  pull : ∀ᶠ y in 𝓝 x, SmoothBranching.pull (physical g' (H y)) (jacmat H y) = physical g y

def norming (s : Sample) (a : Gate) : ℝ := Real.exp (-2 * s.gate a 0) * s.scale a ^ 2

/-- Sample identities *before* imposing any rules on how to slide
the links or pick coordinate and quotient polynomials. -/
structure Aligned (j : Job) (s s' : Sample) (F H : V 4 → V 4) : Prop where
  job : j.Good
  top : j.tier = .top
  regular : s.Regular j
  regular' : s'.Regular j
  zero : s.ZeroRows j 0
  fixed (a) (ha : a ∉ j.knobs) : s'.z a = s.z a
  rate {n} (hn : n ∈ j.c.nodes) : s'.rate n = s.rate n
  phase {a} (ha : a ∈ j.c.sockets) :
    s'.U a =ᶠ[𝓝 (s'.event a.cord)] s.U a ∘ F
  gate {a} (ha : a ∈ j.c.gates) : s'.gate a = H (s.gate a)
  frame {a} (ha : a ∈ j.c.gates) :
    s'.frame a = jacmat H (s.gate a) * s.frame a
  scale {a} (ha : a ∈ j.c.gates) : norming s' a = norming s a
  near {a} (ha : a ∈ j.c.gates) : Relate (j.d.J+1) s.g s'.g F H (s.gate a)
  red {a} (ha : a ∈ j.c.writes) : s'.v a ∘ H =ᶠ[𝓝 (s.gate a)] s.v a

lemma normalize (a b : ℝ) :
    Real.exp (-2 * b) * (Real.exp (a-b))⁻¹ ^ 2 = Real.exp (-2 * a) := by
  rw [← Real.exp_neg,sq,← Real.exp_add,← Real.exp_add]
  congr 1; ring

lemma physical_pull [ChangeAPI] {C : Change} {g' : Met} (h : C.At g g' x)
    (w : C.w x = Real.exp (x 0 - C.f x 0)) :
    pull (physical g' (C.f x)) (jacmat C.f x) = physical g x := by
  rw [physical,smul_pull,← Change.jac,pull_forward h, w,smul_smul,normalize]; rfl

lemma germ {E : Type} [TopologicalSpace E] {x : E} {a : ℝ → E} {p : ℝ × E → Prop}
    (h : ∀ᶠ y in 𝓝 ((0:ℝ),x), p y) (ha : Tendsto a (𝓝 0) (𝓝 x)) :
    ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 (a t), p (t,y) :=
  ((tendsto_id.prodMk_nhds ha).eventually h.eventually_nhds).mono fun _ ht =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ht

namespace Script
variable (r : Script k j U g z p F H G)
include r
local notation "S" => k.sample j g z 0
local notation "M" => k.source j g

lemma related [ChangeAPI] (hx : x ∈ interior U) : ∀ᶠ t in 𝓝 0,
    Relate (j.d.J+1) g (G t) (F t) (H t).f x ∧
    (H t).At g (G t) x ∧ (H t).w x = Real.exp (x 0 - (H t).time x) := by
  have i := r.inv hx
  have le : j.d.J+1 ≤ 3+j.loss := by unfold Job.loss; rw [r.depth]; omega
  have tf : Tendsto (fun t => (t,x)) (𝓝 (0:ℝ)) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have tt := i.symm.map.comp tf
  have fin (n : ℕ) : (n : ℕ∞ω) ≠ ∞ := by simp
  filter_upwards [germ i.left tt.snd_nhds, germ i.right tendsto_const_nhds,
    tt.eventually (i.cdF.eventually (fin _)),tf.eventually (i.cdH.eventually (fin _)),
    germ (r.maps hx) tendsto_const_nhds]
    with t l s c d h
  exact ⟨⟨l,s,(slice c).of_le (lower le),
    (slice (f := fun t => (H t).f) d).of_le (lower le),
    h.mono fun _ a => physical_pull a.1 a.2⟩, h.self_of_nhds⟩

lemma base_metric : MetricOn j.loss (interior U) g :=
  fun x hx => ⟨(r.base.metric x hx).1, (r.base.metric x hx).2.of_le (lower (by omega))⟩

lemma gate_mem [Frame.ReadingAPI] {a} (ha : a ∈ j.c.gates) :
    (S).gate a ∈ interior U := r.ready.center_mem (gate_cord ha)

variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma regular : (S).Regular j :=
  regular_kit r.base.works r.mount.accepts r.base_metric

variable [GaugeAPI] [Frame.IntrinsicAPI] [ChangeAPI] [CurvatureAPI] [ConformalAPI]

/-- Choose the offsets. Then any ancillary motion respecting this choice,
the presets and the raw frame/gate rules gives alignment. -/
lemma align :
    ∃ O : ℝ → Knob → ℝ, Curve z O ∧ (∀ t, ByOffset j z (O t)) ∧
      ∀ Z : ℝ → Knob → ℝ, Curve z Z → (∀ t a, a ∉ j.knobs → Z t a = z a) →
      (∀ t n s, Z t (.offset n s) = O t (.offset n s)) →
      (∀ t, GateShift j g M z (Z t) (H t)) →
      ∀ᶠ t in 𝓝 0, Aligned j (S) (k.sample j (G t) (Z t) 0) (F t) (H t).f := by
  obtain ⟨O,co,byOff,ph⟩ := r.shift
  refine ⟨O,co,byOff,fun Z c fixed offsets gate => ?_⟩
  let s t := k.sample j (G t) (Z t) 0
  have phase : ∀ᶠ t in 𝓝 0, ∀ a ∈ j.c.sockets,
      (s t).U a =ᶠ[𝓝 ((s t).event a.cord)] (S).U a ∘ F t := by
    refine (eventually_all_finset _).mpr fun a ha => ?_
    simp only [s,event_center]
    exact (germ (ph a ha) (r.moving c ha)).mono fun t h =>
      h.mono fun _ hy => hy _ (fun _ => fixed t _ (fun hw => mem_knobs.mp hw)) (offsets t)
  filter_upwards [phase,r.covariant,r.path.reg r.base,
    (eventually_all_finset _).mpr (fun a ha => r.related (r.gate_mem (a := a) ha)),
    (eventually_all_finset _).mpr (fun n hn => r.pinned (n := n) hn),
    ((r.path.motion r.base c ⊥).lift zeroTilt).1]
    with t u cv reg h pin ready
  have b : Replay j g (G t) M (k.source j (G t)) z (Z t) (H t) :=
    ⟨gate t,r.ready.frames,r.ready.red,cv,fun a ha => (h a ha).2.1, fun _ =>
      (cd_redOptical le_rfl cv.red.facts.present (reg.mono (by
        unfold Job.loss; rw [ite_eq_left r.top]; norm_cast; omega)) _).differentiableAt (by simp)⟩
  refine ⟨r.job,r.top,r.regular,ready.2,r.mount.calibrated.rows,fixed t,
    fun hn => (pin _ hn).2 _, fun ha => u _ ha, fun ha => b.gate ha, fun ha => b.frame ha,
    ?_,fun ha => (h _ ha).1, fun ha => b.v_map ha⟩
  intro a ha
  change norming (s t) a = _
  have gmove : (s t).gate a = (H t).f ((S).gate a) := b.gate ha
  have scale : (s t).scale a = ((H t).w ((S).gate a))⁻¹ * (S).scale a := b.scale ha
  rw [norming,norming,gmove,scale,(h a ha).2.2,mul_pow,← mul_assoc,Change.time,normalize]

end Script

/-! ## Polynomials and jets -/

open Taylor

/-- Affine part of the moved gate chart. -/
def tangent (s : Sample) (H : V 4 → V 4) (a) (y) :=
  H (s.gate a) + (jacmat H (s.gate a) * s.frame a) *ᵥ y

/-- Nonlinear part to be approximated at logic gates. -/
def bend (j : Job) (s : Sample) (H : V 4 → V 4) (a) (y) :=
  H (s.chart j.d a y) - tangent s H a y

/-- Argument substitution from new write chart to old. -/
def translate (s : Sample) (F H : V 4 → V 4) (a) (y) :=
  (s.frame a)⁻¹ *ᵥ (F (tangent s H a y) - s.gate a)

def rewriteQ (j : Job) (s : Sample) (F H : V 4 → V 4) (a) :=
  quotient j.d s.z a ∘ translate s F H a

structure Retouched (j : Job) (s s' : Sample) (F H : V 4 → V 4) : Prop
    extends Aligned j s s' F H where
  chart {a} (ha : a ∈ j.c.emitters) {m : DKey 4}
    (lo : 2 ≤ m.card) (hi : m.card ≤ j.d.J+1) (i) :
    s'.z (.chart a i m) = coeff (bend j s H a) m i
  quot {a} (ha : a ∈ j.c.writes) {m : DKey 4} (hm : m.card ≤ j.d.J-2) :
    s'.z (.quotient a m) = coeff (rewriteQ j s F H a) m

lemma jet_square {n : ℕ} {f g v : V 4 → ℝ} (hf : ContDiffAt ℝ n f 0)
    (hg : ContDiffAt ℝ n g 0) (hv : ContDiffAt ℝ n v 0) (hz : v 0 = 0)
    (hn : 2 ≤ n) (h : EqJet (n-2) f g 0) :
    EqJet n (fun x => v x ^ 2 * f x) (fun x => v x ^ 2 * g x) 0 := by
  refine EqJet.of_tendsto_scale ((hv.pow 2).mul hf) ((hv.pow 2).mul hg) fun w => ?_
  have ht : Tendsto (fun t : ℝ => t⁻¹ * v (0 + t • w)) (𝓝[>] 0) (𝓝 (fderiv ℝ v 0 w)) := by
    simpa only [hz,sub_zero,inv_inv] using!
      (hv.differentiableAt (by norm_cast; omega)).hasFDerivAt.lim w
        (tendsto_norm_atTop_atTop.comp tendsto_inv_nhdsGT_zero)
  have hu := (ht.pow 2).mul (h.tendsto_scale w)
  rw [mul_zero] at hu
  refine hu.congr (fun t => ?_)
  rw [smul_eq_mul,smul_eq_mul,mul_pow,← mul_sub]
  nth_rw 2 [← Nat.sub_add_cancel hn]
  rw [pow_add,mul_inv,inv_pow]
  ring

lemma cd_tangent {s H a y} {n : ℕ∞ω} :
    ContDiffAt ℝ n (tangent s H a) y :=
  contDiffAt_const.add (contDiffAt_const.matrix_mulVec contDiffAt_id)

lemma tangent_zero (s H a) : tangent s H a 0 = H (s.gate a) := by simp [tangent]

lemma jet_jac {f g : V 4 → V 4} {n} (h : EqJet (n+1) f g 0) :
    EqJet n (jacmat f) (jacmat g) 0 := by
  let encode (D : V 4 →L[ℝ] V 4) : Mat 4 4 := of fun i j => D (Pi.single j 1) i
  exact h.fderiv.post (g := encode) (contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (contDiffAt_id.clm_apply contDiffAt_const) i)

lemma jet_entry {f g : V 4 → Mat 4 4} {n} (h : EqJet n f g 0) (i j) :
    EqJet n (fun y => f y i j) (fun y => g y i j) 0 :=
  h.post (contDiffAt_matrix.mp contDiffAt_id i j)

variable {s s' : Sample} {B D : V 4 → V 4} {a : Gate}

namespace Aligned
variable (h : Aligned j s s' B D)
include h

lemma depth : j.depth = j.d.J := by rw [Job.depth,h.top]; rfl

section
variable (ha : a ∈ j.c.gates)
include ha

lemma moved_cd : ContDiffAt ℝ (j.d.J+1 : ℕ) (D ∘ s.chart j.d a) 0 :=
  post (x := 0) ((cd_chart ..).contDiffAt.of_le nat_inf) (h.near ha).cdH (chart_zero ..)

lemma jac_chart_eq : jacmat (s'.chart j.d a) 0 = jacmat (D ∘ s.chart j.d a) 0 := by
  rw [jacmat_comp,chart_zero,jac_chart,jac_chart,h.frame ha]
  · rw [chart_zero]; exact (h.near ha).cdH.differentiableAt (by norm_cast)
  · exact (cd_chart ..).differentiable (by simp) _

lemma chart_one {m : DKey 4} (hm : m.card ≤ 1) :
    coeff (s'.chart j.d a) m = coeff (D ∘ s.chart j.d a) m := by
  rcases card_cases hm with rfl | ⟨i,rfl⟩
  · simp only [coeff_empty,Function.comp_apply,chart_zero,h.gate ha]
  · rw [coeff_singleton,coeff_singleton]
    exact funext fun k => congrArg (fun A => A k i) (h.jac_chart_eq ha)

lemma write_chart (hw : a.kind = .write) : s'.chart j.d a = tangent s D a := by
  rw [chart_write _ _ hw,h.gate ha,h.frame ha]
  rfl

lemma translate_zero : translate s B D a 0 = 0 := by
  rw [translate,tangent_zero,(h.near ha).right.self_of_nhds,sub_self,mulVec_zero]

lemma translate_cd : ContDiffAt ℝ j.depth (translate s B D a) 0 :=
  (contDiffAt_const.matrix_mulVec (((post cd_tangent (h.near ha).cdF
    (tangent_zero ..)).sub contDiffAt_const))).of_le (lower (by rw [h.depth]; omega))

lemma unit : IsUnit (s.frame a).det := isUnit_iff_ne_zero.mpr (h.regular.tetrad a ha).orient.ne'

lemma translate_chart (hw : a.kind = .write) (y) :
    B (s'.chart j.d a y) = s.chart j.d a (translate s B D a y) := by
  rw [h.write_chart ha hw,chart_write _ _ hw, translate]
  dsimp only
  rw [mulVec_mulVec,
    mul_nonsing_inv _ (h.unit ha),one_mulVec,add_sub_cancel]

end
end Aligned

namespace Retouched
variable (h : Retouched j s s' B D)
include h

lemma jet_chart (ha : a ∈ j.c.gates) {n : ℕ} (le : n ≤ j.d.J+1)
    (lo : a.kind = .write → n ≤ 1) :
    EqJet n (s'.chart j.d a) (D ∘ s.chart j.d a) 0 := by
  refine EqJet.of_coeff_eq ((cd_chart ..).contDiffAt.of_le nat_inf)
    ((h.moved_cd ha).of_le (lower le)) fun m hi => ?_
  by_cases small : m.card ≤ 1
  · exact h.chart_one ha small
  have nw : a.kind ≠ .write := fun w => small (hi.trans (lo w))
  have low : 2 ≤ m.card := Nat.not_le.mp small
  have top := hi.trans le
  have eq : coeff (nonlinear j.d s'.z a) m = coeff (bend j s D a) m := by
    rw [nonlinear,coeff_poly,ite_eq_left (Finset.mem_filter.mpr ⟨mem_through.mpr top,low⟩)]
    exact funext (h.chart (emitter ha nw) low top)
  change _ = coeff (fun y => (D ∘ s.chart j.d a) y - tangent s D a y) m at eq
  rw [coeff_sub ((h.moved_cd ha).of_le (lower top)) cd_tangent] at eq
  rw [chart_logic _ _ nw,h.gate ha,h.frame ha]
  change coeff (fun y => tangent s D a y + nonlinear _ _ _ y) m = _
  rw [coeff_add cd_tangent ((cd_nonlinear ..).contDiffAt.of_le nat_inf), eq, add_sub_cancel]

lemma chart_tend (ha : a ∈ j.c.gates) :
    Tendsto (D ∘ s.chart j.d a) (𝓝 0) (𝓝 (s'.gate a)) := by
  simpa only [h.gate ha,Function.comp_apply,chart_zero] using
    (h.moved_cd ha).continuousAt.tendsto

lemma jet_phase {b : Arm} (hb : b ∈ j.c.arms) :
    EqJet (phaseDepth j.d j.tier b) (s'.phase j.d b) (s.phase j.d b) 0 := by
  have ha := at_arm hb
  have le := phase_high h.job b
  have hu := (h.regular'.cd_U _ (arm_socket hb)).of_le (lower le)
  have hj := h.jet_chart ha (le.trans (by rw [h.depth]; omega))
    (fun w => by rw [phaseDepth,ite_eq_left w])
  refine ((EqJet.refl hu).comp_of_eq hj (chart_zero ..)).congr_right ?_
  have t := (cd_chart s j.d b.gate).continuous.tendsto 0
  rw [chart_zero] at t
  filter_upwards [(h.chart_tend ha).eventually (h.phase (arm_socket hb)),
    t.eventually (h.near ha).right] with y e a
  exact (e.trans (congrArg (s.U (.arm b)) a)).symm

lemma eval_phase {b : Arm} (hb : b ∈ j.c.arms) {m : DKey 3}
    (hm : m.card ≤ phaseDepth j.d j.tier b) : s'.eval j.d 0 (.phase b m) = 0 := by
  rw [← h.zero (.phase b m) (mem_rows.mpr ⟨hb,hm⟩), Sample.eval,Sample.eval]
  have ht : targetPhase j.d s'.z b = targetPhase j.d s.z b := by
    unfold targetPhase
    rw [h.fixed (.special _) (fun hk => mem_knobs.mp hk)]
  unfold Sample.phaseError
  rw [ht]
  exact (((h.jet_phase hb).sub (.refl ((cd_targetPhase j.d s.z b).of_le nat_inf))).comp_of_eq
    (.refl cd_tx) tx_zero_zero).coeff_eq hm

lemma jet_metric (ha : a ∈ j.c.emitters) :
    EqJet j.d.J (s'.metric j.d a) (s.metric j.d a) 0 := by
  have nr := h.near (at_logic ha)
  have c : ContDiffAt ℝ j.d.J (physical s'.g) (s'.gate a) := by
    rw [← h.depth]; exact cd_physical (h.regular'.cd _ (gate_cord (at_logic ha)))
  have b := h.jet_chart (at_logic ha) le_rfl
    (fun w => ((j.c.mem_emitters.mp ha).2 w).elim)
  have v := (EqJet.refl c).comp_of_eq (b.of_le (by omega)) (chart_zero ..)
  change EqJet _ (fun y => (norming s' a)⁻¹ • _) _ _
  rw [h.scale (at_logic ha)]
  have cp : ContDiff ℝ j.d.J (fun p : Mat 4 4 × Mat 4 4 => pull p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_fst.pull contDiffAt_snd
  refine ((EqJet.const _).smul ((v.prodMk (jet_jac b)).post cp.contDiffAt)).congr_right ?_
  have t := (cd_chart s j.d a).continuous.tendsto 0
  rw [chart_zero] at t
  have fin (n : ℕ) : (n : ℕ∞ω) ≠ ∞ := by simp
  filter_upwards [t.eventually nr.pull,t.eventually (nr.cdH.eventually (fin _))]
    with y hy cy
  change (norming s a)⁻¹ • _ =
    (norming s a)⁻¹ • pull (physical s'.g _) (jacmat (D ∘ s.chart j.d a) y)
  rw [jacmat_comp (cy.differentiableAt (by norm_cast)) ((cd_chart ..).differentiable (by simp) _),
    pull_mul,Function.comp_apply,hy]

section
variable (ha : a ∈ j.c.writes)
include ha
local notation "v'" => s'.v a ∘ s'.chart j.d a
local notation "move" => translate s B D a

lemma rewrite_jet :
    EqJet j.depth (fun y => v' y ^ 2 * rewriteQ j s B D a y)
      (fun y => v' y ^ 2 * quotient j.d s'.z a y) 0 := by
  have cq : ContDiffAt ℝ j.depth (rewriteQ j s B D a) 0 :=
    ((cd_quotient ..).contDiffAt.of_le nat_inf).comp _ (h.translate_cd (at_write ha))
  have cq' : ContDiffAt ℝ j.depth (quotient j.d s'.z a) 0 :=
    (cd_quotient ..).contDiffAt.of_le nat_inf
  have hv := h.regular'.red h.top _ ha
  refine jet_square cq cq' (cd_chart_comp _ hv.1)
    (by rw [Function.comp_apply,chart_zero,hv.2.1]) (by rw [h.depth]; exact h.job.J) ?_
  refine EqJet.of_coeff_eq (cq.of_le (lower (by omega))) (cq'.of_le (lower (by omega)))
    fun m hi => ?_
  rw [h.depth] at hi
  rw [quotient,coeff_poly,ite_eq_left (mem_through.mpr hi)]
  exact (h.quot ha hi).symm

lemma write_jet : EqJet j.d.J (s'.writeError j.d a) (fun _ => 0) 0 := by
  have a' := at_write ha
  have tr := h.translate_chart a' (is_write ha)
  have n := h.near a'
  rw [← h.depth]
  have old := EqJet.of_coeff_eq (cd_writeError h.regular h.top ha)
    (contDiffAt_const (c := 0)) fun m hm =>
      (writeError_coeff h.job h.top h.regular h.zero ha (by rwa [← h.depth])).trans
        coeff_zero.symm
  have v := old.comp_of_eq (EqJet.refl (h.translate_cd a')) (h.translate_zero a')
  have q := h.rewrite_jet ha
  refine ((v.add q).sub (.refl q.right)).congr ?_ (.of_forall fun _ => by simp)
  have t := (cd_chart s' j.d a).continuous.tendsto 0
  rw [chart_zero] at t
  have u (i) := t.eventually (h.phase (arm_socket (into a' i)))
  rw [h.gate a'] at t
  have td := n.cdF.continuousAt.tendsto.comp t
  rw [n.right.self_of_nhds] at td
  filter_upwards [eventually_all.mpr u, t.eventually n.left, td.eventually (h.red ha)]
    with y uy e vy
  have he (i) : s.phase j.d (.into ⟨a,i⟩) (move y) = s'.phase j.d (.into ⟨a,i⟩) y := by
    change s.U _ (s.chart j.d a _) = _
    rw [← tr]; exact (uy i).symm
  dsimp only [Function.comp_apply] at vy
  rw [e,tr] at vy
  simp only [Sample.writeError, he, ← vy, rewriteQ, Function.comp_apply, sub_add_cancel]

end
end Retouched

structure Slid (j : Job) (s s' : Sample) (B : V 4 → V 4) (l : Link)
    (u : V 3 → V 3) : Prop where
  cd : ContDiffAt ℝ j.depth u 0
  zero : u 0 = 0
  project b : ∀ᶠ y in 𝓝 0, s.U (.link l b) (B (linkCut s'.z l y)) = s.cutPhase l b (u y)
  lateral {m : DKey 3} (lo : 1 ≤ m.card) (hi : m.card ≤ j.d.J) (i) :
    s'.z (.x l i m) = coeff (linkLat j.d s.z l ∘ u) m i

namespace Aligned
variable (h : Aligned j s s' B D)
  {l : Link} {u : V 3 → V 3} (hl : l ∈ j.c.links) (t : Slid j s s' B l u)
include h hl t

lemma slide_phase (b) :
    EqJet j.depth (s'.cutPhase l b) (s.cutPhase l b ∘ u) 0 := by
  refine .of_eventuallyEq (cd_cutPhase h.regular' hl b) ?_
  have ht : Tendsto (linkCut s'.z l) (𝓝 0) (𝓝 (s'.event (.link l))) := by
    have c : ContDiffAt ℝ 1 (linkCut s'.z l) 0 := contDiffAt_const.add cd_tx
    simpa only [linkCut,tx_zero_zero,add_zero] using! c.continuousAt.tendsto
  exact ((ht.eventually (h.phase (link_socket hl b))).and (t.project b)).mono
    fun _ a => a.1.trans a.2

lemma slide_root : s'.cutPhase l .stable 0 = 0 :=
  (h.slide_phase hl t _).value.trans (by rw [Function.comp_apply,t.zero]; exact h.zero (.root l) (mem_rows.mpr hl))

lemma slide_coords :
    EqJet j.depth (s'.linkCoords j.d l) (s.linkCoords j.d l ∘ u) 0 := by
  have p := h.slide_phase hl t .stable
  have base : s'.cutPhase l .stable 0 = s.cutPhase l .stable 0 := by
    simpa only [Function.comp_apply,t.zero] using p.value
  unfold Sample.linkCoords
  rw [base]
  have q : EqJet j.depth (linkLat j.d s'.z l) (linkLat j.d s.z l ∘ u) 0 := by
    refine EqJet.of_coeff_eq ((cd_linkLat ..).contDiffAt.of_le nat_inf)
      (((cd_linkLat ..).contDiffAt.of_le nat_inf).comp _ t.cd) (fun m hi => ?_)
    by_cases lo : 1 ≤ m.card
    · rw [h.depth] at hi
      rw [linkLat,coeff_poly,ite_eq_left (Finset.mem_filter.mpr ⟨mem_through.mpr hi,lo⟩)]
      exact funext (t.lateral lo hi)
    · rw [Multiset.card_eq_zero.mp (by omega : m.card = 0),coeff_empty,
        coeff_empty,Function.comp_apply,t.zero,linkLat_zero,linkLat_zero]
  exact ((p.sub (.const (s.cutPhase _ _ 0))).prodMk q).post (contDiffAt_fst.tx contDiffAt_snd)

lemma slide_error :
    EqJet j.depth (s'.linkError j.d l (targetLink j.d 0 l)) (fun _ => 0) 0 := by
  have c {x} : ContDiffAt ℝ j.depth (targetLink j.d 0 l) x :=
    (cd_targetLink ..).contDiffAt.of_le nat_inf
  have old : EqJet j.depth (s.linkError j.d l (targetLink j.d 0 l)) (fun _ => 0) 0 :=
    .of_coeff_eq (((cd_cutPhase h.regular hl _).sub (cd_cutPhase h.regular hl _)).sub
      (post (cd_linkCoords h.regular hl) c)) contDiffAt_const fun m hi =>
        (h.zero (.link l m) (mem_rows.mpr ⟨hl,hi⟩)).trans coeff_zero.symm
  refine EqJet.trans ?_ (old.comp_of_eq (.refl t.cd) t.zero)
  exact ((h.slide_phase hl t _).sub (h.slide_phase hl t _)).sub ((h.slide_coords hl t).post c)

end Aligned

lemma Retouched.success (h : Retouched j s s' B D)
    (hl : ∀ l ∈ j.c.links, ∃ u, Slid j s s' B l u) :
    s'.ZeroRows j 0 := by
  intro r hr
  have a := mem_rows.mp hr
  cases r with
  | rate n => rw [Sample.eval,h.rate a.2]; exact h.zero (.rate _) hr
  | root l => exact h.slide_root a (hl _ a).choose_spec
  | link l m =>
    exact ((h.slide_error a.1 (hl _ a.1).choose_spec).coeff_eq a.2).trans coeff_zero
  | phase => exact h.eval_phase a.1 a.2
  | write => exact ((h.write_jet a.2.1).coeff_eq a.2.2.2).trans coeff_zero
  | metric =>
    exact ((jet_entry (h.jet_metric a.2.1) _ _).coeff_eq a.2.2.2.1).trans (h.zero (.metric ..) hr)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D

module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine.Pilot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine

/-!
# Low transport estimates

We commute the phase-shift equation through two derivatives, using the
stretched norm from Pilot. Fields and equations are classical, and even
the twice-commuted equation has zero bottom data.

* `Driven`: commutation identities.
* `Gain`: a way of passing to the integrated estimate via divergence;
  `recover` for pure transport.
* `Flight.low`: the shift Y obeys weighted L² estimates for first derivatives
  (and second derivatives divided by K).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.SmoothAt
  SmoothBranching.TangentTactic SmoothBranching.TensorLinear SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open _root_.Filter _root_.Set SmoothBranching.WJ SmoothBranching.Ultra

sb_fix_matrix

variable {ι : Type} [Fintype ι]

structure Driven (X : Vf) (t f Y : Rf) (x : Vt) : Prop where
  cx : ContDiffAt ℝ 2 X x
  ct : ContDiffAt ℝ 2 t x
  cf : ContDiffAt ℝ 2 f x
  cy : ContDiffAt ℝ 3 Y x
  law : adv X Y =ᶠ[𝓝 x] f - t * Y

section

variable {X : Vf} {t f Y : Rf} {x : Vt}

lemma he_cd (c : ContDiffAt ℝ 3 Y x) : ContDiffAt ℝ 1 (he Y) x :=
  hess_cd c le_rfl

lemma he_symm (c : ContDiffAt ℝ 2 Y x) : (he Y x)ᵀ = he Y x := by
  ext i j; exact pd_comm c j i

lemma he_grad (c : ContDiffAt ℝ 2 Y x) :
    Matrix.of (grad (grad Y) x) = he Y x := by
  ext i j
  exact (pd_apply ((c.grad (k:=1) le_rfl).differentiableAt (by decide)) j).symm

lemma he_jac (c : ContDiffAt ℝ 2 Y x) : jacmat (grad Y) x = he Y x := by
  change (Matrix.of (grad (grad Y) x))ᵀ = _
  rw [he_grad c,he_symm c]

lemma he_vec (c : ContDiffAt ℝ 2 Y x) (v : Vt) :
    fderiv ℝ (grad Y) x v = he Y x *ᵥ v := by
  rw [← he_jac c,jacmat_mulVec]

lemma third (c : ContDiffAt ℝ 3 Y x) (i j : Fin 4) :
    hess (grad Y) x i j = grad (fun y => he Y y i j) x := by
  funext k
  exact (pds_apply (l:=[i,j]) (c.grad le_rfl) k).symm.trans
    (pds_pd_comm (l:=[i,j]) c k)

lemma third_vec (c : ContDiffAt ℝ 3 Y x) (v : Vt) :
    contracted (hess (grad Y) x) v = fderiv ℝ (he Y) x v := by
  ext i j
  change hess (grad Y) x i j ⬝ᵥ v = _
  rw [third c,grad_dot]
  tangent_deriv
  · rfl
  · exact (he_cd c).differentiableAt (by decide)

def push1 (t f Y : Rf) (x : Vt) : Vt :=
  grad f x - Y x • grad t x

/-- Lower terms accompanying the forcing Hessian in the
transport of the Hessian. -/
def drift (X : Vf) (t Y : Rf) (x : Vt) : M :=
  Y x • he t x +
    Matrix.vecMulVec (grad t x) (grad Y x) +
    Matrix.vecMulVec (grad Y x) (grad t x) +
    contracted (hess X x) (grad Y x)

lemma as_shear : Matrix.of (grad X x) = -shear X x := (neg_neg _).symm

namespace Driven

variable (q : Driven X t f Y x)
include q

lemma dotting : (fun y => X y ⬝ᵥ grad Y y) =ᶠ[𝓝 x] f - t * Y :=
  EventuallyEq.trans (.of_forall fun _ => by dsimp; rw [dotProduct_comm,grad_dot]; rfl) q.law

lemma move : adv X Y x = f x - t x * Y x := q.law.eq_of_nhds

lemma smooth : ContDiffAt ℝ 2 Y x := q.cy.of_le (by decide)
lemma g_cd : ContDiffAt ℝ 2 (grad Y) x := q.cy.grad le_rfl

lemma dg : DifferentiableAt ℝ (grad Y) x := q.g_cd.differentiableAt (by decide)
lemma dh : DifferentiableAt ℝ (he Y) x := (he_cd q.cy).differentiableAt (by decide)
lemma symm : (he Y x)ᵀ = he Y x := he_symm q.smooth

lemma push :
    he Y x *ᵥ X x = push1 t f Y x - t x • grad Y x + shear X x *ᵥ grad Y x := by
  have dx := q.cx.differentiableAt (by decide)
  have dt := q.ct.differentiableAt (by decide)
  have df := q.cf.differentiableAt (by decide)
  have dy := q.cy.differentiableAt (by decide)
  have e : grad (fun y => X y ⬝ᵥ grad Y y) x =
      grad f x - (Y x • grad t x + t x • grad Y x) := by
    funext i
    rw [grad,q.dotting.pd_eq,pd_sub df (dt.mul dy),pd_mul dt dy]
    simp [grad,mul_comm]
  rw [grad_dotting dx q.dg,he_grad q.smooth,as_shear,Matrix.neg_mulVec] at e
  unfold push1
  rw [← sub_add_cancel (he Y x *ᵥ X x) (shear X x *ᵥ grad Y x),
    sub_eq_neg_add,e,sub_add_eq_sub_sub]

lemma adv_g :
    adv X (grad Y) x = push1 t f Y x - t x • grad Y x + shear X x *ᵥ grad Y x := by
  rw [adv,he_vec q.smooth,q.push]

lemma adv_h :
    adv X (he Y) x = (he f x - drift X t Y x) - t x • he Y x +
      shear X x * he Y x + he Y x * (shear X x)ᵀ := by
  have e : he (fun y => X y ⬝ᵥ grad Y y) x =
      he f x - (Y x • he t x +
        Matrix.vecMulVec (grad t x) (grad Y x) +
        Matrix.vecMulVec (grad Y x) (grad t x) + t x • he Y x) := by
    ext i j
    refine (q.dotting.pds_eq (l:=[i,j])).trans
      ((pds_sub (l:=[i,j]) q.cf (q.ct.mul q.smooth)).trans ?_)
    change he f x i j - hess (t • Y) x i j = _
    rw [hess_smul q.ct q.smooth]
    simp only [he,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.vecMulVec_apply,Matrix.of_apply]
    ring
  have c : crossed (grad X x) (grad (grad Y) x) = (-shear X x) * he Y x := by
    change Matrix.of (grad X x) * (Matrix.of (grad (grad Y) x))ᵀ = _
    rw [as_shear,he_grad q.smooth,q.symm]
  rw [he_dotting q.cx q.g_cd,third_vec q.cy,lower,c,neg_mul,
    Matrix.transpose_neg,Matrix.transpose_mul,q.symm] at e
  unfold adv drift
  rw [eq_sub_iff_add_eq.mpr ((add_comm ..).trans e)]
  abel

lemma adv_gp :
    adv X (grad Y) x + t x • grad Y x = push1 t f Y x + shear X x *ᵥ grad Y x := by
  rw [q.adv_g]
  abel

lemma adv_hp :
    adv X (he Y) x + t x • he Y x = (he f x - drift X t Y x) +
      shear X x * he Y x + he Y x * (shear X x)ᵀ := by
  rw [q.adv_h]
  abel

end Driven

lemma pd_plane {u : Rf} (d : DifferentiableAt ℝ u x)
    (h : ∀ y, y 0 = x 0 → u y = 0) (i : Fin 3) : pd i.succ u x = 0 := by
  have e : (fun z => u (tx (x 0) z)) = 0 := funext fun _ => h _ rfl
  have β := pd_tx_right (t:=x 0) (x:=sp x) (f:=u) (by rwa [tx_sp]) i
  rw [e,pd_zero,tx_sp] at β
  exact β.symm

lemma step_kill {v w : Vt} (s : v 0 = 1) (e : w ⬝ᵥ v = 0)
    (p : ∀ i : Fin 3, w i.succ = 0) : w = 0 := by
  rw [dot_split,s,mul_one,show sp w = 0 from funext p,zero_dotProduct,add_zero] at e
  exact funext (Fin.forall_fin_succ.mpr ⟨e,p⟩)

lemma Driven.init (q : Driven X t f Y x) (s : X x 0 = 1) (c : Differentiable ℝ Y)
    (h : ∀ y, y 0 = x 0 → Y y = 0) (a : j1 f x = 0) :
    Y x = 0 ∧ grad Y x = 0 ∧ he Y x = 0 := by
  have z := h x rfl
  have b : grad Y x = 0 :=
    step_kill s (by
      rw [dotProduct_comm,q.dotting.eq_of_nhds]
      change f x - t x * Y x = 0
      rw [z,mul_zero,sub_zero]
      exact congrArg Prod.fst a) (pd_plane (c x) h)
  refine ⟨z,b,?_⟩
  have l : grad f x = 0 := congrArg Prod.snd a
  have e : he Y x *ᵥ X x = 0 := by simp [q.push,push1,b,z,l]
  have p (i : Fin 3) : he Y x i.succ = 0 := by
    refine step_kill s (congrFun e i.succ) (fun j => ?_)
    exact pd_plane ((q.cy.pd j.succ (m:=2) le_rfl).differentiableAt (by decide))
      (fun y ey => pd_plane (c y) (fun w ew => h w (ew.trans ey)) j) i
  ext i j
  exact congrFun (step_kill s (congrFun e i) (fun k => by
    rw [← q.symm]; exact congrFun (p k) i)) j

end

/-! ## From divergence to integrated estimates -/
variable {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)} {x : Hy Vt}
variable {fast : Bool}

section
variable {J : Hy Vf} {B : Hy ℝ} {q : Hy Rf}

structure Safe (z : Zone) (δ : ℝ) (d : Hy (Engine ι)) (J : Hy Vf) : Prop where
  per : Ev (z.repeats J)
  cd (x : Hy Vt) : Ev (x ∈ d.here z) → Ev (ContDiffAt ℝ 1 J x)
  bot (x : Hy Vt) : Ev (x ∈ d.here z) → Ev (x 0 = d.a) → Ev (J x = 0)
  top (x : Hy Vt) : Ev (x ∈ d.here z) → Ev (x 0 = d.b) → Ev (0 ≤ J x 0)
  wall (x : Hy Vt) : Ev (x ∈ d.here z) → Ev (z.collar δ x) →
    Ev (0 ≤ grad Phase.outer x ⬝ᵥ J x)

def Plus (a b : Hy ℝ) := Ev (a ≤ 0) ∨ a ≲ b

/-- Pointwise target: gain `q` for current `J` with source of size `b`. -/
def Gain (s : Scale) (d : Hy (Engine ι)) (J : Hy Vf) (x : Hy Vt) (q b : Hy ℝ) : Prop :=
  Ev (0 ≤ q) ∧ Plus (divergence J x + d.W x * (H s)⁻¹ * q) (d.W x * b^2)

lemma Safe.flux (r : Ready s z δ d) (c : Safe z δ d J) : Ev (Flux z d.a d.b δ J) := by
  have g : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 1 J x ∧
      (x 0 = d.b → 0 ≤ J x 0) ∧
      (z.collar δ x → 0 ≤ grad Phase.outer x ⬝ᵥ J x)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (c.cd x hx).and
      ((ev_imp.mpr (c.top x hx)).and (ev_imp.mpr (c.wall x hx)))
  filter_upwards [g,c.per,r.lt] with _ g p l
  exact ⟨fun x hx => (g x (z.box_sub _ _ hx)).1, p,
    fun x hx => (g x (z.box_sub _ _ hx)).2.2,
    fun _ hy => (g _ (z.box_sub _ _ (tx_slab.mpr ⟨⟨l.le,le_rfl⟩,hy⟩))).2.1 rfl⟩

omit [Fintype ι] in
lemma Safe.div (c : Safe z δ d J) (hx : Ev (x ∈ d.here z)) :
    Ev (Gate.currentDiv J x = divergence J x) :=
  (c.cd x hx).mono fun i => div_gate (i.differentiableAt one_ne_zero)

omit [Fintype ι] in
lemma amplitude_eq {A : Hy ℝ} :
    Ev (0 < w d.ε x ∧ amplitude d.ε x A = A / w d.ε x) :=
  .of_forall ⟨w_pos ..,rfl⟩

omit [Fintype ι] in
lemma weight_pos : Ev (0 < d.W x) := .of_forall (W_pos ..)

theorem collect (r : Ready s z δ d) (c : Safe z δ d J)
    (g : Often z d (fun x A => Gain s d J x (q x) (B * amplitude d.ε x A))) :
    Often z d (fun x A => q x ≲ (H s ^ 13 * B * amplitude d.ε x A)^2) := by
  have t : Often z d (fun x A => Gate.currentDiv J x ≲ (H s ^ 6 * B * A)^2) := by
    refine (flux_major (r.lt.mono fun l => l.le) (.of_forall r.width) (c.flux r) ?_ ?_).1
    · majorize [g,often z d] with x A m hx
      unfold Gain Plus at m
      ugrow [m,c.div hx,(r.point hx).W_size.1,weight_pos (d:=d) (x:=x),h_pos s,
        amplitude_eq (d:=d) (x:=x) (A:=A), max_rule (Gate.currentDiv J x)]
    · majorize [z.onCell] with y A hy
      have i := c.bot (tx d.a y) (filter_all _ => z.box_sub _ _
        (tx_slab.mpr ⟨⟨le_rfl,(¡r.lt).le⟩,¡hy⟩)) (.of_forall rfl)
      have e : Ev (top J d.a y = 0) := i.mono fun e => congrFun e 0
      ugrow [e]
  majorize [g,often z d,t] with x A m hx j
  unfold Gain Plus at m
  ugrow [m,j,c.div hx,(r.point hx).W_size.2,weight_pos (d:=d) (x:=x),hLarge s,h_pos s,
    amplitude_eq (d:=d) (x:=x) (A:=A)]

lemma div_smul {q : Rf} {X : Vf} {x : Vt}
    (dq : DifferentiableAt ℝ q x) (dx : DifferentiableAt ℝ X x) :
    divergence (fun y => q y • X y) x = q x * divergence X x + adv X q x := by
  change divergence (q • X) x = _
  rw [div_sum,div_sum,Finset.mul_sum,adv,← grad_dot,dotProduct,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [pd_smul dq dx]; exact add_comm ..

lemma div_add {X Y : Vf} {x : Vt} (dx : DifferentiableAt ℝ X x)
    (dy : DifferentiableAt ℝ Y x) :
    divergence (X + Y) x = divergence X x + divergence Y x := by
  simp [div_sum,pd_add dx dy,Finset.sum_add_distrib]

def carry (d : Engine ι) (h : ℝ) (q : Rf) (x : Vt) : Vt :=
  (d.W x * q x) • d.wind h x

def prodRate (d : Engine ι) (h : ℝ) (fast : Bool) (q : Rf) (x : Vt) :=
  adv (d.wind h) q x + 2*d.stop h fast x*q x

omit [Fintype ι] in
lemma Repeats.carry_per {d : Engine ι} {q : Rf} (r : d.Repeats) (p : Periodic q) (h : ℝ) :
    Periodic (d.carry h q) :=
  periodic_iff.mpr fun _ _ => by simp only [carry,grid r.W_per,grid p,grid (r.wind_per h)]

namespace Point

variable (p : Point s z δ d x) (c : Ev (ContDiffAt ℝ 1 q x))
include p c

lemma carry_cd : Ev (ContDiffAt ℝ 1 (d.carry (H s) q) x) :=
  filter_all _ => (((¡p.W_cd).of_le (by decide)).mul ¡c).smul ((¡p.wind_cd).of_le (by decide))

lemma carry_div (fast : Bool) : Ev (divergence (d.carry (H s) q) x =
    d.W x * (d.prodRate (H s) fast q x - d.loss (H s) fast x * q x)) := by
  filter_upwards [p.W_cd,p.wind_cd,c,p.adv_W] with _ i j k e
  have a := i.differentiableAt (by decide)
  have b := k.differentiableAt one_ne_zero
  unfold carry
  rw [div_smul (a.fun_mul b) (j.differentiableAt (by decide)),adv_mul _ a b,e,loss,prodRate]
  ring

end Point

structure Dry (z : Zone) (d : Hy (Engine ι)) (q : Hy Rf) : Prop where
  per : Ev (z.repeats q)
  cd (x : Hy Vt) : Ev (x ∈ d.here z) → Ev (ContDiffAt ℝ 1 q x)
  nn (x : Hy Vt) : Ev (0 ≤ q x)
  bot (x : Hy Vt) : Ev (x ∈ d.here z) → Ev (x 0 = d.a) → Ev (q x = 0)

lemma Dry.safe (c : Dry z d q) (r : Ready s z δ d) : Safe z δ d (d.carry (H s) q) where
  per := filter_all _ => fun t => ((¡r.repeats) t).carry_per ((¡c.per) t) _
  cd x hx := (r.point hx).carry_cd (c.cd x hx)
  bot x hx i := (c.bot x hx i).mono fun e => by rw [carry,e,mul_zero,zero_smul]
  top x _ _ := (c.nn x).mono fun n => by
    rw [carry,Pi.smul_apply,step,smul_eq_mul,mul_one]
    exact mul_nonneg (W_pos ..).le n
  wall x hx i := by
    filter_upwards [c.nn x,((r.point hx).wind_outer i).1] with _ n b
    rw [carry,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (mul_nonneg (W_pos ..).le n) b.le

def Cheap (s : Scale) (d : Hy (Engine ι)) (fast : Bool) (q : Hy Rf) (x : Hy Vt) (b : Hy ℝ) :=
  d.prodRate (H s) fast q x ≺₀ d.loss (H s) fast x * q x + b^2

lemma recover (fast : Bool) (r : Ready s z δ d) (c : Dry z d q)
    (g : Often z d (fun x A => Cheap s d fast q x (B * amplitude d.ε x A))) :
    Often z d (fun x A => q x ≲ (H s ^ 13 * B * amplitude d.ε x A)^2) := by
  apply collect r (c.safe r)
  majorize [often z d,g] with x A hx i
  have p := r.point hx
  unfold Gain Plus
  unfold Cheap at i
  ugrow [i,c.nn x,p.carry_div (c.cd x hx) fast,p.loss_large fast,hLarge s,
    weight_pos (d:=d) (x:=x)]

end

/-! ## Squares -/

def vSq (u : Vf) (x : Vt) := u x ⬝ᵥ u x

def mSq (u : Mf) (x : Vt) := u x ⋈ u x

section
variable {u : Vf} {F G : Mf} {x : Vt}

lemma cross_cd (a : ContDiffAt ℝ 1 F x) (b : ContDiffAt ℝ 1 G x) :
    ContDiffAt ℝ 1 (fun y => F y ⋈ G y) x := by
  unfold cross; smooth_at

lemma adv_cross (X : Vf) (a : DifferentiableAt ℝ F x) (b : DifferentiableAt ℝ G x) :
    adv X (fun y => F y ⋈ G y) x = adv X F x ⋈ G x + F x ⋈ adv X G x := by
  unfold adv cross
  tangent_deriv (disch := assumption)
  simp only [Finset.sum_add_distrib]

omit [Fintype ι] in
lemma vSq_rate (d : Engine ι) (h : ℝ) (fast : Bool) (i : DifferentiableAt ℝ u x) :
    d.prodRate h fast (vSq u) x =
      2 * (u x ⬝ᵥ (adv (d.wind h) u x + d.stop h fast x • u x)) := by
  unfold prodRate vSq adv
  tangent_deriv (disch := assumption)
  tensor_linear

omit [Fintype ι] in
lemma mSq_rate (d : Engine ι) (h : ℝ) (fast : Bool) (i : DifferentiableAt ℝ F x) :
    d.prodRate h fast (mSq F) x =
      2 * (F x ⋈ (adv (d.wind h) F x + d.stop h fast x • F x)) := by
  unfold prodRate mSq
  rw [adv_cross _ i i]
  tensor_linear unfolding [cross]

end

/-! ## Gluing energies

In the core our energies use the frame, which needn't be well defined
beyond. Transition to the ordinary norm squared in the overlap where
the exterior damping is at full strength.
-/

def glue (d : Engine ι) (q f : Rf) (x : Vt) :=
  (1 - d.gate x)*q x + d.gate x*f x

omit [Fintype ι] in
lemma glue_nn (d : Engine ι) {q f : Rf} {x : Vt} (n : 0 ≤ q x) (m : 0 ≤ f x) :
    0 ≤ d.glue q f x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (d.gate_le x)) n) (mul_nonneg (d.gate_nn x) m)

omit [Fintype ι] in
lemma glue_rate (d : Engine ι) (h : ℝ) (fast : Bool) {q f : Rf} {x : Vt}
    (g : DifferentiableAt ℝ d.gate x) (a : DifferentiableAt ℝ q x)
    (b : DifferentiableAt ℝ f x) :
    d.prodRate h fast (d.glue q f) x =
      (1 - d.gate x)*d.prodRate h fast q x + d.gate x*d.prodRate h fast f x +
      adv (d.wind h) d.gate x * (f x - q x) := by
  unfold prodRate glue adv
  tangent_deriv (disch := assumption)
  ring

omit [Fintype ι] in
lemma glue_zero {q f : Hy Rf} (e : Ev (d.gate =ᶠ[𝓝 x] 0)) :
    Ev (d.glue q f =ᶠ[𝓝 x] q) :=
  e.mono fun g => g.mono fun _ i => by simp [glue,i]

omit [Fintype ι] in
lemma Cheap.congr {q f : Hy Rf} {a : Hy ℝ} (c : Cheap s d fast q x a)
    (e : Ev (f =ᶠ[𝓝 x] q)) : Cheap s d fast f x a := by
  intro C pos
  filter_upwards [e,c pos] with _ g b
  simpa only [prodRate,adv,g.eq_of_nhds,g.fderiv_eq] using b

structure Layer (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι)) (x : Hy Vt)
    (q f : Hy Rf) : Prop extends Point s z δ d x where
  plain : Ev (ContDiffAt ℝ 1 q x)
  nn : Ev (0 ≤ q x ∧ 0 ≤ f x)
  frame : Deep d x → Ev (ContDiffAt ℝ 1 f x)
  close : Deep d x → (q x ≲ f x) ∧ (f x ≲ H s ^ 48 * q x)

namespace Layer

variable {q f : Hy Rf} (l : Layer s z δ d x q f)
include l

lemma cd : Ev (ContDiffAt ℝ 1 (d.glue q f) x) := by
  rcases l.gate_zone with i|e
  · filter_upwards [l.gate_mint.cd,l.plain,l.frame i] with _ c a b
    have c' : ContDiffAt ℝ 1 d.gate x := c.of_le (by decide)
    exact ((contDiffAt_const.sub c').mul a).add (c'.mul b)
  · exact filter_all _ => (¡l.plain).congr_of_eventuallyEq ¡(glue_zero (q:=q) (f:=f) e)

omit [Fintype ι] l in
lemma eqn (d : Hy (Engine ι)) (x : Hy Vt) (q f : Hy Rf) : Ev (0 ≤ d.gate x ∧ d.gate x ≤ 1 ∧
    d.glue q f x = (1-d.gate x)*q x + d.gate x*f x) :=
  .of_forall ⟨gate_nn ..,gate_le ..,rfl⟩

lemma control : q x ≲ d.glue q f x := by
  rcases l.gate_zone with i|e
  · ugrow [l.close i,eqn d x q f,l.nn]
  · have b := (glue_zero (q:=q) (f:=f) e).mono fun g => g.eq_of_nhds
    ugrow [b]

lemma cheap {a : Hy ℝ} (p : Ev (2 ≤ d.g.r x) → Cheap s d fast q x a)
    (c : Deep d x → Cheap s d fast f x a) :
    Cheap s d fast (d.glue q f) x a := by
  rcases cut 2 (d.g.r x) with k|k
  · rcases l.gate_zone with i|e
    · have r := ((l.gate_mint.diff.and l.plain).and (l.frame i)).mono fun h =>
        glue_rate d (H s) fast h.1.1 (h.1.2.differentiableAt one_ne_zero)
          (h.2.differentiableAt one_ne_zero)
      have b : adv (d.wind (H s)) d.gate x ≲ H s ^ 8 := by
        unfold adv
        mgrow [l.gate_mint.fd,l.wind_one i]
      unfold Cheap at *
      ugrow [r,b,p k,c i,l.close i,eqn d x q f,l.nn,l.control,l.full fast k,hLarge s]
    · exact Cheap.congr (p k) (glue_zero e)
  · refine Cheap.congr (c (k.mono fun h => h.trans (by norm_num))) ?_
    filter_upwards [l.radius_cd,k] with _ g k
    exact (g.continuousAt.eventually (gt_mem_nhds k)).mono fun _ h => by
      simp [glue,d.gate_one h.le]

end Layer

/-! ## Commuted equations -/

def tilt (d : Engine ι) (Y : Rf) (x : Vt) := d.meter.frame x *ᵥ grad Y x

def table (d : Engine ι) (Y : Rf) (x : Vt) :=
  d.meter.frame x * he Y x * (d.meter.frame x)ᵀ

section
omit [Fintype ι]
variable (d : Engine ι) (Y : Rf) (x : Vt)

lemma untilt (u : IsUnit (d.meter.frame x).det) :
    (d.meter.frame x)⁻¹ *ᵥ d.tilt Y x = grad Y x := by
  rw [tilt,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ u,Matrix.one_mulVec]

lemma untable (u : IsUnit (d.meter.frame x).det) :
    (d.meter.frame x)⁻¹ * d.table Y x * ((d.meter.frame x)⁻¹)ᵀ = he Y x := by
  rw [table,← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul,mul_assoc,
    ← Matrix.transpose_mul,Matrix.nonsing_inv_mul _ u,Matrix.transpose_one,mul_one]

end

namespace Driven

omit [Fintype ι]
variable {d : Engine ι} {h : ℝ} {f Y : Rf} {x : Vt}
  (q : Driven (d.wind h) (d.stop h fast) f Y x) (c : ContDiffAt ℝ 1 d.meter.frame x)

include q

lemma y_rate : d.prodRate h fast (fun y => Y y ^ 2) x = 2*Y x * f x := by
  unfold prodRate
  rw [adv_pow _ _ (q.cy.differentiableAt (by decide)),q.move]
  ring

include c

lemma tilt_cd : ContDiffAt ℝ 1 (d.tilt Y) x := by
  have := q.g_cd
  unfold tilt
  smooth_at; decide

lemma table_cd : ContDiffAt ℝ 1 (d.table Y) x := by
  have := he_cd q.cy
  unfold table
  smooth_at

variable (m : d.meter.conn d.X x * d.meter.frame x = thrust d.meter (d.wind h) x)
include m

lemma tilt_adv :
    adv (d.wind h) (d.tilt Y) x + d.stop h fast x • d.tilt Y x =
      d.meter.frame x *ᵥ push1 (d.stop h fast) f Y x + d.meter.conn d.X x *ᵥ d.tilt Y x := by
  have ds := c.differentiableAt (by decide)
  have dg := q.dg
  unfold tilt adv
  tangent_deriv (disch := assumption)
  rw [← adv,← adv,q.adv_g,Matrix.mulVec_mulVec,m]
  tensor_linear unfolding [thrust]

lemma table_adv :
    adv (d.wind h) (d.table Y) x + d.stop h fast x • d.table Y x =
      d.meter.frame x * (he f x - drift (d.wind h) (d.stop h fast) Y x) * (d.meter.frame x)ᵀ +
      d.meter.conn d.X x * d.table Y x + d.table Y x * (d.meter.conn d.X x)ᵀ := by
  have ds := c.differentiableAt (by decide)
  have dh := q.dh
  unfold table adv
  tangent_deriv (disch := assumption)
  rw [← adv,← adv,q.adv_h]
  unfold thrust at m
  tensor_linear [m]

end Driven

variable {f Y : Hy Rf} {a : Hy ℝ}

/-- Pointwise assumptions for a shift and its transport equation. -/
structure Track (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι))
    (fast : Bool) (f Y : Hy Rf) (x : Hy Vt) : Prop extends Point s z δ d x where
  driven : Ev (Driven (d.wind (H s)) (d.stop (H s) fast) f Y x)

/-- Updated pointwise budget (including low energies for Y). -/
structure Stow (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι))
    (fast : Bool) (f Y : Hy Rf) (x : Hy Vt) (a : Hy ℝ) : Prop extends Track s z δ d fast f Y x where
  load : Load s d f x a
  valY : Y x ≲ H s ^ 24 * a
  gradY : ‖grad Y x‖ ≲ H s ^ 122 * a
  hessY : ‖he Y x‖ ≲ s.K * H s ^ 122 * a

lemma vSq_nn (u : Vf) (x : Vt) : 0 ≤ vSq u x :=
  (sq_nonneg _).trans (MGrow.pdot _).1

lemma mSq_nn (F : Mf) (x : Vt) : 0 ≤ mSq F x :=
  (sq_nonneg _).trans (MGrow.px _).1

namespace Track

variable (k : Track s z δ d fast f Y x)
include k

lemma tilt_cd (t : Deep d x) : Ev (ContDiffAt ℝ 1 (d.tilt Y) x) :=
  filter_all _ => (¡k.driven).tilt_cd ¡(k.seat t).frame_cd

lemma table_cd (t : Deep d x) : Ev (ContDiffAt ℝ 1 (d.table Y) x) :=
  filter_all _ => (¡k.driven).table_cd ¡(k.seat t).frame_cd

lemma tilt_layer : Layer s z δ d x (vSq (grad Y)) (vSq (d.tilt Y)) where
  toPoint := k.toPoint
  plain := k.driven.mono fun q =>
    have c : ContDiffAt ℝ 1 (grad Y) x := q.g_cd.of_le (by decide)
    c.dotProduct c
  nn := .of_forall ⟨vSq_nn ..,vSq_nn ..⟩
  frame i := (k.tilt_cd i).mono fun c => c.dotProduct c
  close i := by
    have u := k.seat i
    have e := u.unit.mono (untilt d Y x)
    unfold vSq tilt at *
    mgrow [e,u.inv,u.size,hLarge s]

lemma table_layer : Layer s z δ d x (mSq (he Y)) (mSq (d.table Y)) where
  toPoint := k.toPoint
  plain := k.driven.mono fun q =>
    have c : ContDiffAt ℝ 1 (he Y) x := he_cd q.cy
    cross_cd c c
  nn := .of_forall ⟨mSq_nn ..,mSq_nn ..⟩
  frame i := (k.table_cd i).mono fun c => cross_cd c c
  close i := by
    have u := k.seat i
    have e := u.unit.mono (untable d Y x)
    unfold mSq table at *
    mgrow [e,u.inv,u.size,hLarge s]

variable (i : Load s d f x a)
include i

lemma y_cheap : Cheap s d fast (fun y => Y y ^ 2) x (H s^11 * a) := by
  unfold Cheap
  ugrow [k.driven.mono Driven.y_rate,i.val,k.loss_large fast,hLarge s]

variable (b : Y x ≲ H s ^ 24 * a)
include b

lemma push1_le : ‖push1 (d.stop (H s) fast) f Y x‖ ≲ H s ^ 96 * a := by
  unfold push1
  vgrow [b,i.grad,grad_of_jet (jet1 1 (k.stop_jet fast)),hLarge s]

lemma tilt_cheap :
    Cheap s d fast (d.glue (vSq (grad Y)) (vSq (d.tilt Y))) x (H s ^ 109 * a) := by
  apply k.tilt_layer.cheap
  · intro m
    have e := k.driven.mono fun q => vSq_rate d (H s) fast q.dg
    unfold Cheap
    simp only [vSq] at *
    mgrow [e,k.driven.mono Driven.adv_gp,k.push1_le i b,k.shear_size,k.full fast m,hLarge s]
  · intro m
    have e := (k.tilt_cd m).mono fun c =>
      vSq_rate d (H s) fast (c.differentiableAt one_ne_zero)
    have j := ((k.driven.and (k.seat m).frame_cd).and (k.conn_force m)).mono fun c =>
      c.1.1.tilt_adv c.1.2 c.2
    unfold Cheap
    simp only [vSq] at *
    mgrow [e,j,k.push1_le i b,(k.seat m).size,k.loss_large fast,k.conn_small fast m,hLarge s]

variable (g : ‖grad Y x‖ ≲ H s ^ 122 * a)
include g

omit i in
lemma drift_le : ‖drift (d.wind (H s)) (d.stop (H s) fast) Y x‖ ≲ H s ^ 194 * a := by
  have w := j2_of_jet k.wind_jet
  have t := j2_of_jet (k.stop_jet fast)
  unfold j2 j1 at w t
  unfold drift he
  mgrow [w,t,b,g,hLarge s,contracted_le (hess (d.wind (H s)) x) (grad Y x)]

lemma table_cheap :
    Cheap s d fast (d.glue (mSq (he Y)) (mSq (d.table Y))) x (s.K * H s ^ 109 * a) := by
  apply k.table_layer.cheap
  · intro m
    have e := k.driven.mono fun q => mSq_rate d (H s) fast q.dh
    unfold Cheap
    simp only [mSq] at *
    mgrow [e,k.driven.mono Driven.adv_hp,k.drift_le b g,i.he,k.shear_size,k.full fast m,hFacts s]
  · intro m
    have e := (k.table_cd m).mono fun c =>
      mSq_rate d (H s) fast (c.differentiableAt one_ne_zero)
    have j := ((k.driven.and (k.seat m).frame_cd).and (k.conn_force m)).mono fun c =>
      c.1.1.table_adv c.1.2 c.2
    unfold Cheap
    simp only [mSq] at *
    mgrow [e,j,k.drift_le b g,i.he,(k.seat m).size,k.loss_large fast,k.conn_small fast m,hFacts s]

end Track

lemma Stow.drift_le (k : Stow s z δ d fast f Y x a) :
    ‖drift (d.wind (H s)) (d.stop (H s) fast) Y x‖ ≲ H s ^ 194 * a :=
  k.toTrack.drift_le k.valY k.gradY

lemma Stow.wind_he (k : Stow s z δ d fast f Y x a) :
    ‖he Y x *ᵥ d.wind (H s) x‖ ≲ H s ^ 194 * a := by
  mgrow [k.push1_le k.load k.valY,k.driven.mono Driven.push,(k.stop_jet fast).val,
    k.shear_size,k.gradY,hLarge s]

lemma he_per {Y : Rf} (p : Periodic Y) : Periodic (he Y) := by
  rw [periodic_iff]
  intro x j
  ext i k
  exact congrFun (grid ((p.grad.comp (· k)).grad) x j) i

namespace Flight

variable (j : Flight s z δ d fast f Y)
include j

lemma track (hx : Ev (x ∈ d.here z)) : Track s z δ d fast f Y x :=
  have k := j.ready.point hx
  ⟨k,filter_all _ => ⟨(¡k.wind_cd).of_le (by decide),(¡(k.stop_cd fast)).of_le (by decide),
    ((¡j.fuel.cd) _ ¡hx).of_le (by decide),(¡j.shift).cd.contDiffAt,
    (¡j.shift).eqn _ ¡hx⟩⟩

lemma init (hx : Ev (x ∈ d.here z)) (t : Ev (x 0 = d.a)) :
    Ev (Y x = 0 ∧ grad Y x = 0 ∧ he Y x = 0) := by
  filter_upwards [hx,t,j.shift,j.fuel.cold,(j.track hx).driven] with _ h t b c k
  exact k.init (step ..) (b.cd.differentiable (by decide))
    (fun y e => b.bot y (e.trans t)) (c.init _ h t)

lemma y_dry : Dry z d (fun y => Y y ^ 2) where
  per := filter_all _ => fun t => ((¡j.shift).per t).comp (· ^ 2)
  cd _ _ := filter_all _ => ((¡j.shift).cd.contDiffAt.of_le (by decide)).pow _
  nn _ := .of_forall (sq_nonneg _)
  bot _ hx t := (j.init hx t).mono fun h => by simp [h.1]

lemma tilt_dry : Dry z d (d.glue (vSq (grad Y)) (vSq (d.tilt Y))) where
  per := by
    filter_upwards [j.shift,j.ready.repeats] with _ q r t
    exact periodic_iff.mpr fun _ _ => by
      simp only [glue,vSq,tilt,grid (r t).gate_per,grid (r t).frame,grid (q.per t).grad]
  cd _ hx := (j.track hx).tilt_layer.cd
  nn _ := .of_forall (glue_nn d (vSq_nn ..) (vSq_nn ..))
  bot _ hx t := (j.init hx t).mono fun h => by simp [glue,vSq,tilt,h.2.1]

lemma table_dry : Dry z d (d.glue (mSq (he Y)) (mSq (d.table Y))) where
  per := by
    filter_upwards [j.shift,j.ready.repeats] with _ q r t
    exact periodic_iff.mpr fun _ _ => by
      simp only [glue,mSq,table,grid (r t).gate_per,grid (r t).frame,grid (he_per (q.per t))]
  cd _ hx := (j.track hx).table_layer.cd
  nn _ := .of_forall (glue_nn d (mSq_nn ..) (mSq_nn ..))
  bot _ hx t := (j.init hx t).mono fun h => by simp [glue,mSq,table,h.2.2,cross]

lemma y_paid : Often z d (fun x A => Y x ≲ H s ^ 24 * amplitude d.ε x A) := by
  have g := recover fast j.ready j.y_dry (B := H s ^ 11) (by
    majorize [often z d,j.fuel.load] with x A hx i
    exact (j.track hx).y_cheap i)
  majorize [g] with x A b
  ugrow [b]

lemma g_paid : Often z d (fun x A => ‖grad Y x‖ ≲ H s ^ 122 * amplitude d.ε x A) := by
  have g := recover fast j.ready j.tilt_dry (B := H s ^ 109) (by
    majorize [often z d,j.fuel.load,j.y_paid] with x A hx i b
    exact (j.track hx).tilt_cheap i b)
  majorize [often z d,g] with x A hx b
  have e := (j.track hx).tilt_layer.control
  unfold vSq at e b
  mgrow [e,b]

theorem low : Often z d (fun x A => Stow s z δ d fast f Y x (amplitude d.ε x A)) := by
  have g := recover fast j.ready j.table_dry (B := s.K * H s ^ 109) (by
    majorize [often z d,j.fuel.load,j.y_paid,j.g_paid] with x A hx i b c
    exact (j.track hx).table_cheap i b c)
  majorize [often z d,j.fuel.load,j.y_paid,j.g_paid,g] with x A hx i y c b
  refine ⟨j.track hx,i,y,c,?_⟩
  have e := (j.track hx).table_layer.control
  unfold mSq at e b
  mgrow [e,b]

end Flight

/-! ## Null Lagrangian current

A current quadratic in the transported field Y, with divergence a sum
of minors of its Hessian, plus a low-order payment (`tax`). Here is
general-purpose calculus; later we use this together with a transport
current built from the wave operator on Y.
-/

abbrev Ribbon := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

def weave (E D : M) : Ribbon := fun i j k l =>
  (E i j * D k l - E k j * D i l - E i l * D k j + E k l * D i j) / 2

def Alternate (F : Ribbon) : Prop :=
  (∀ i j k l, F i j k l = -F k j i l) ∧ (∀ i j k l, F i j k l = -F i l k j)

def minors (F : Ribbon) (B : M) :=
  ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * B i j * B k l

def lead (F : Ribbon) (g : Vt) (B : M) (i : Fin 4) :=
  ∑ j, ∑ k, ∑ l, F i j k l * g j * B k l

def tail (F : Fin 4 → Ribbon) (g : Vt) (l : Fin 4) :=
  ∑ i, ∑ j, ∑ k, F i i j k l * g j * g k

def tax (F : Hess Ribbon) (g : Vt) :=
  ∑ i, ∑ j, ∑ k, ∑ l, F l i i j k l * g j * g k

def lap (F : Fn Ribbon) (Y : Rf) (x : Vt) : Vt :=
  lead (F x) (grad Y x) (he Y x) - tail (grad F x) (grad Y x)

lemma weave_alt (E D : M) (c : ℝ) : Alternate (c • weave E D) := by
  constructor <;> tensor_linear unfolding [weave]

lemma weave_minors (E D B : M) (c : ℝ) :
    minors (c • weave E D) B = c * ((E ⋈ B)*(D ⋈ B) - E ⋈ (B * Dᵀ * B)) := by
  tensor_linear unfolding [minors,weave,cross]

lemma lead_dot {E D : M} {v : Vt} (e : Eᵀ *ᵥ v = 0) (d : Dᵀ *ᵥ v = 0)
    (c : ℝ) (g : Vt) (B : M) :
    v ⬝ᵥ lead (c • weave E D) g B = 0 := by
  tensor_linear unfolding [lead,weave] [e,d]

section
variable {F : Fn Ribbon} {Y : Rf} {x : Vt}
  (c : ContDiffAt ℝ 2 F x) (b : ContDiffAt ℝ 3 Y x)

lemma tail_le (A : Hy (Fin 4 → Ribbon)) (g : Hy Vt) :
    ‖tail A g‖ ≲ ‖A‖ * ‖g‖^2 := by
  refine pi_bound fun l => ?_
  change ‖∑ i, ∑ j, ∑ k, A i i j k l * g j * g k‖ ≲ _
  simp only [Real.norm_eq_abs]
  -- unwrap
  have h : (∑ i, ∑ j, ∑ k, A i i j k l * g j * g k) ≲ ‖A‖ * ‖g‖^2 :=
    Bound.sum fun _ _ => Bound.sum fun _ _ => Bound.sum fun _ _ => by vgrow []
  ugrow [h]

lemma entry (B : Hy (Fin 4 → Ribbon)) (g : Hy Vt) (i j k l : Fin 4) :
    B i i j k l * g j * g k ≲ ‖B‖ * ‖g‖^2 := by vgrow []
lemma tax_le (A : Hy (Fin 4 → Fin 4 → Ribbon)) (g : Hy Vt) : tax A g ≲ ‖A‖ * ‖g‖^2 := by
  unfold tax
  refine Bound.sum fun i _ => Bound.sum fun j _ => Bound.sum fun k _ =>
    Bound.sum fun l _ => ?_
  have h : Ev (‖A l‖ ≤ ‖A‖) := .of_forall (by
    intro
    exact @norm_le_pi_norm _ _ _ (fun _ => inferInstance) A l)
  exact (entry (A l) g i j k l).trans (by ugrow [h])

lemma lap_per (q : Periodic F) (r : Periodic Y) : Periodic (lap F Y) :=
  periodic_iff.mpr fun _ _ => by simp only [lap,grid q,grid q.grad,grid r.grad,grid (he_per r)]

lemma lap_zero (h : grad Y x = 0) : lap F Y x = 0 := by
  funext i
  simp [lap,h,lead,tail]

include c

lemma d_alternate (a : ∀ y, Alternate (F y)) (i j k l r : Fin 4) :
    grad F x r i j k l = -grad F x r i l k j := by
  have g : (fun y => F y i j k l) =ᶠ[𝓝 x] (fun y => -F y i l k j) :=
    .of_forall fun _ => (a _).2 ..
  have e := g.pd_eq (i:=r)
  have d := c.differentiableAt (by decide)
  tangent_deriv (disch := assumption) at e
  exact e

include b

lemma lap_cd : ContDiffAt ℝ 1 (lap F Y) x := by
  have cf := c.grad (k:=1) le_rfl
  have cg := b.grad (k:=1) (by decide)
  have ch := he_cd b
  apply contDiffAt_pi.mpr
  intro i
  simp only [lap,Pi.sub_apply,lead,tail]
  smooth_at; decide

lemma lap_id (i r : Fin 4) :
    pd r (lap F Y) x i =
      (∑ j, ∑ k, ∑ l, (
        (grad F x r i j k l * grad Y x j + F x i j k l * he Y x r j) * he Y x k l +
          F x i j k l * grad Y x j * pd r (he Y) x k l))
      - (∑ m, ∑ j, ∑ k, (
        (hess F x r m m j k i * grad Y x j + grad F x m m j k i * he Y x r j) * grad Y x k +
          grad F x m m j k i * grad Y x j * he Y x r k)) := by
  rw [← pd_apply ((lap_cd c b).differentiableAt one_ne_zero)]
  simp only [lap,Pi.sub_apply,lead,tail]
  have d := c.differentiableAt (by decide)
  have e := (c.grad (k:=1) le_rfl).differentiableAt one_ne_zero
  have g := (b.grad (k:=2) le_rfl).differentiableAt (by decide)
  have t := (he_cd b).differentiableAt one_ne_zero
  tangent_deriv (disch := assumption)
  have h : pd r (grad F) x = hess F x r := funext fun _ => (pd_apply e _).symm
  have j : pd r (grad Y) x = he Y x r := funext fun _ => (pd_apply g _).symm
  rw [h,j]; rfl

omit c in
lemma thirds_symm (i k l : Fin 4) :
    pd i (he Y) x k l = pd k (he Y) x i l := by
  have d : DifferentiableAt ℝ (hess Y) x := (he_cd b).differentiableAt one_ne_zero
  have a (i k : Fin 4) : pd i (he Y) x k l = pd i (pd k (pd l Y)) x :=
    (congrFun (pd_apply d k).symm l).trans (pd_apply (differentiableAt_pi.mp d k) l).symm
  rw [a,a]
  exact pd_comm (b.pd l le_rfl) i k

lemma lap_div (a : ∀ y, Alternate (F y)) :
    divergence (lap F Y) x = minors (F x) (he Y x) - tax (hess F x) (grad Y x) := by
  simp only [div_sum,lap_id c b]
  tensor_linear unfolding [minors,tax] [(a x).1,d_alternate c a,
    thirds_symm b,he_symm (b.of_le (by decide))]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine

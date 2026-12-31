module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine.Flash
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine

/-!
# Angular gain on the full transport

Let Y solve the full transport; V its fast-damped version from Flash.
Transport the Hessian difference `tray` in the moving frame, projected
to the moving screen. In this frame the transformed phase gradient
`pole` is transported with the same connection as each Hessian index.
Hence the projected transport closes (is unaffected by components
carrying a normal covector factor), and at the level of squares the only
deformation remaining is that of our frame, dominated by damping. The
projected source for the difference is now controlled by the localized
angular estimate on V.

Thus we get the angular estimate on Y, hence the required estimate
on Z. This closes the argument without differentiating the forcing any
further, without assuming bounded transverse beam curvature on the long
continuation, and without paying for a strong time damping there.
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

/-! ## A transported projection -/

lemma Screen.right {P A : M} {n : Vt} (s : Screen P n) (k : A *ᵥ n = 0) :
    A * P = A := by
  rw [s.form]
  tensor_linear unfolding [screen] [k]

lemma send_send (A B C : M) : send A (send B C) = send (A*B) C := by
  simp only [send,Matrix.transpose_mul,mul_assoc]

lemma send_add (A B C : M) : send A (B+C) = send A B + send A C := by
  simp [send,mul_add,add_mul]

lemma send_sub (A B C : M) : send A (B-C) = send A B - send A C := by
  simp [send,mul_sub,sub_mul]

lemma send_smul (A B : M) (r : ℝ) : send A (r • B) = r • send A B := by
  simp [send]

lemma send_cd {P T : Mf} {x : Vt} (p : ContDiffAt ℝ 1 P x) (t : ContDiffAt ℝ 1 T x) :
    ContDiffAt ℝ 1 (fun y => send (P y) (T y)) x := by
  unfold send
  smooth_at

structure Rotor (X n : Vf) (P : Mf) (C : M) (x : Vt) : Prop where
  dn : DifferentiableAt ℝ n x
  cd : ContDiffAt ℝ 1 P x
  screen (y : Vt) : Screen (P y) (n y)
  steer : adv X n x = C *ᵥ n x

namespace Rotor

variable {X n : Vf} {P T : Mf} {C F : M} {x : Vt} {t : ℝ}
  (r : Rotor X n P C x)
include r

lemma dp : DifferentiableAt ℝ P x := r.cd.differentiableAt one_ne_zero

lemma tap :
    (adv X P x + P x * C) * P x = adv X P x + P x * C := by
  apply (r.screen x).right
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← r.steer]
  have e : (fun y => P y *ᵥ n y) =ᶠ[𝓝 x] (fun _ => 0) :=
    .of_forall fun y => (r.screen y).kill
  have g := derr e (X x)
  tangent_deriv at g
  · exact g
  · exact r.dp
  · exact r.dn

lemma orth : P x * adv X P x * P x = 0 := by
  have e : P =ᶠ[𝓝 x] (fun y => P y * P y) :=
    .of_forall fun y => (r.screen y).proj.symm
  have g := derr e (X x)
  tangent_deriv at g
  · tensor_linear unfolding [adv] [g,(r.screen x).proj]
  · exact r.dp

lemma square (d : DifferentiableAt ℝ T x)
    (h : adv X T x + t • T x = F + C * T x + T x * Cᵀ) :
    let R := fun y => send (P y) (T y)
    R x ⋈ (adv X R x + t • R x) =
      R x ⋈ (send (P x) F + C * R x + R x * Cᵀ) := by
  intro R
  let A := adv X P x + P x * C
  have k : A * P x = A := r.tap
  have eq : adv X R x + t • R x = send (P x) F + A * R x + R x * Aᵀ := by
    have i := r.dp
    unfold R adv send
    tangent_deriv (disch := assumption)
    rw [← adv,← adv]
    have a : A = adv X P x + P x * C := rfl
    tensor_linear [k,h,a]
  rw [eq]
  unfold A R
  tensor_linear unfolding [cross,send] [r.orth,(r.screen x).symm,(r.screen x).proj]

end Rotor

lemma screen_cd {u : Vf} {x : Vt} (c : ContDiffAt ℝ 1 u x) (n : u x ≠ 0) :
    ContDiffAt ℝ 1 (fun y => screen (u y)) x := by
  refine contDiffAt_const.sub (((c.dotProduct c).inv (dotProduct_self_eq_zero.not.mpr n)).smul ?_)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℝ 1 (fun y => u y i * u y j) x
  smooth_at

/-! ## The projected tray -/

section
omit [Fintype ι]
variable (d : Engine ι)

def pole (x : Vt) := d.meter.frame x *ᵥ d.p x

def lens (x : Vt) := screen (d.pole x)

def tray (Y V : Rf) : Mf := d.table Y - d.table V

def gap (Y V : Rf) (x : Vt) := send (d.lens x) (d.tray Y V x)

def pulse (z : Zone) (Y V : Rf) (x : Vt) := d.taper z x * mSq (d.gap Y V) x

lemma angular_send (Y : Rf) (x : Vt) : d.angularY Y x = send (d.L x) (he Y x) := by
  rw [send,L,(screen_screen _).symm]
  rfl

lemma forward (Y : Rf) (x : Vt) :
    send (d.lens x) (d.table Y x) = send (d.lens x * d.meter.frame x) (d.angularY Y x) := by
  have e : (d.lens x * d.meter.frame x) * d.L x = d.lens x * d.meter.frame x :=
    (screen_screen _).right (by rw [← Matrix.mulVec_mulVec]; exact screen_kill _)
  rw [angular_send,send_send,e,← send_send]
  rfl

lemma undo (Y V : Rf) (x : Vt) (u : IsUnit (d.meter.frame x).det) :
    d.angularY Y x = d.angularY V x +
      send (d.L x * (d.meter.frame x)⁻¹) (d.gap Y V x) := by
  have i := Matrix.nonsing_inv_mul _ u
  have e : (d.L x * (d.meter.frame x)⁻¹) * d.lens x = d.L x * (d.meter.frame x)⁻¹ := by
    apply (screen_screen _).right
    rw [pole,Matrix.mulVec_mulVec,mul_assoc,i,mul_one]
    exact screen_kill _
  rw [angular_send,angular_send,gap,send_send,e]
  change _ = _ + send _ (send _ (he Y x) - send _ (he V x))
  rw [send_sub,send_send,send_send,mul_assoc,i,mul_one]
  abel

def trayForce (h : ℝ) (Y V : Rf) (x : Vt) :=
  send (d.meter.frame x)
    (drift (d.wind h) (d.stop h true) V x - drift (d.wind h) (d.stop h false) Y x)
    + h^32 • d.table V x

end

namespace Driven

omit [Fintype ι]
variable {d : Engine ι} {h : ℝ} {f Y V : Rf} {x : Vt}
  (y : Driven (d.wind h) (d.stop h false) f Y x)
  (v : Driven (d.wind h) (d.stop h true) f V x)
  (c : ContDiffAt ℝ 1 d.meter.frame x)
  (m : d.meter.conn d.X x * d.meter.frame x = thrust d.meter (d.wind h) x)
  (r : Rotor (d.wind h) d.pole d.lens (d.meter.conn d.X x) x)
include y v c

lemma tray_cd : ContDiffAt ℝ 1 (d.tray Y V) x :=
  (y.table_cd c).sub (v.table_cd c)

include r in
lemma gap_cd : ContDiffAt ℝ 1 (d.gap Y V) x :=
  send_cd r.cd (y.tray_cd v c)

include m

lemma tray_adv :
    adv (d.wind h) (d.tray Y V) x + d.stop h false x • d.tray Y V x =
      d.trayForce h Y V x + d.meter.conn d.X x * d.tray Y V x +
        d.tray Y V x * (d.meter.conn d.X x)ᵀ := by
  have e : d.stop h true x = h^32 + d.stop h false x := by simp [stop,kick]
  have g := v.table_adv c m
  rw [e] at g
  unfold tray
  rw [Pi.sub_apply,adv,fderiv_sub ((y.table_cd c).differentiableAt one_ne_zero)
    ((v.table_cd c).differentiableAt one_ne_zero),sub_apply,← adv,← adv]
  unfold trayForce
  generalize h^32 = b at g ⊢
  tensor_linear unfolding [send] [y.table_adv c m,g]

include r

lemma gap_rate :
    d.prodRate h false (mSq (d.gap Y V)) x =
      2 * (d.gap Y V x ⋈ (send (d.lens x) (d.trayForce h Y V x) +
        d.meter.conn d.X x * d.gap Y V x + d.gap Y V x * (d.meter.conn d.X x)ᵀ)) := by
  rw [mSq_rate _ _ _ ((y.gap_cd v c r).differentiableAt one_ne_zero)]
  exact congrArg (2 * ·) (r.square ((y.tray_cd v c).differentiableAt one_ne_zero)
    (y.tray_adv v c m))

end Driven

/-! ## The moving projection rotates correctly -/

variable {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)}
variable {x : Hy Vt} {f Y V : Hy Rf} {a : Hy ℝ}

omit [Fintype ι] in
lemma lens_size : ‖d.lens x‖ ≲ 1 := by
  unfold lens screen
  mgrow []

namespace Point

variable (p : Point s z δ d x) (i : Deep d x)
include p i

lemma p_adv :
    Ev (adv (d.wind (H s)) d.p x = shear (d.wind (H s)) x *ᵥ d.p x) := by
  have l := p.live i
  filter_upwards [p.flown i,l.p_cd,l.optic,l.c_ne] with _ e c o n
  rw [adv,e.eq_of_nhds,shear_congr e]
  have g := o.push
  unfold q at g
  rw [adv,fderiv_fun_const_smul (c.differentiableAt (by decide)),smul_apply,
    Matrix.mulVec_smul] at g
  exact smul_right_injective _ n g

lemma pole_cd : Ev (ContDiffAt ℝ 1 d.pole x) := by
  filter_upwards [(p.live i).p_cd,(p.seat i).frame_cd] with _ c f
  unfold pole
  smooth_at; decide

lemma pole_ne : Ev (d.pole x ≠ 0) := by
  filter_upwards [(p.live i).c_ne,(p.seat i).unit] with _ n u g
  have b := congrArg ((d.meter.frame x)⁻¹ *ᵥ ·) g
  rw [pole,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ u,Matrix.one_mulVec,
    Matrix.mulVec_zero] at b
  exact n (by simp [c,b])

lemma pole_adv :
    Ev (adv (d.wind (H s)) d.pole x = d.meter.conn d.X x *ᵥ d.pole x) := by
  filter_upwards [(p.live i).p_cd,(p.seat i).frame_cd,p.conn_force i,p.p_adv i]
    with _ g c m a
  have g := g.differentiableAt (by decide)
  have c := c.differentiableAt one_ne_zero
  unfold pole adv
  tangent_deriv (disch := assumption)
  rw [← adv,← adv,a]
  unfold thrust at m
  tensor_linear [m]

lemma rotor :
    Ev (Rotor (d.wind (H s)) d.pole d.lens (d.meter.conn d.X x) x) := by
  filter_upwards [p.pole_cd i,p.pole_ne i,p.pole_adv i] with _ c n e
  exact ⟨c.differentiableAt one_ne_zero,screen_cd c n,fun _ => screen_screen _,e⟩

end Point

/-! ## Estimates -/

lemma Track.gap_cd (y : Track s z δ d false f Y x) (v : Track s z δ d true f V x)
    (i : Deep d x) : Ev (ContDiffAt ℝ 1 (mSq (d.gap Y V)) x) := by
  filter_upwards [y.driven,v.driven,(y.seat i).frame_cd,y.rotor i] with _ b f c r
  exact cross_cd (b.gap_cd f c r) (b.gap_cd f c r)

omit [Fintype ι] in
lemma pulse_off {d : Engine ι} {x : Vt} (Y V : Rf) (e : d.taper z =ᶠ[𝓝 x] 0) :
    d.pulse z Y V =ᶠ[𝓝 x] 0 :=
  e.mono fun _ g => by simp [pulse,g]

lemma Track.pulse_cd (y : Track s z δ d false f Y x) (v : Track s z δ d true f V x) :
    Ev (ContDiffAt ℝ 1 (d.pulse z Y V) x) := by
  rcases y.taper_zone with i|e
  · exact filter_all _ => ((¡y.taper_mint.cd).of_le (by decide)).mul ¡(y.gap_cd v i)
  · exact e.mono fun g => contDiffAt_const.congr_of_eventuallyEq (pulse_off Y V g)

omit [Fintype ι] in
lemma pulse_nn : Ev (0 ≤ d.pulse z Y V x) :=
  .of_forall (mul_nonneg (taper_nn ..) (mSq_nn ..))

structure Duo (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι))
    (f Y V : Hy Rf) (x : Hy Vt) (a : Hy ℝ) : Prop where
  y : Stow s z δ d false f Y x a
  v : Stow s z δ d true f V x a
  flash : d.exposure z V x ≲ (H s ^ 313 * a)^2

namespace Duo

variable (k : Duo s z δ d f Y V x a) (i : Deep d x)
include k i

lemma gap_crude : ‖d.gap Y V x‖ ≲ s.K * H s ^ 146 * a := by
  simp only [gap,tray,Pi.sub_apply,send,table]
  mgrow [k.y.hessY,k.v.hessY,(k.y.seat i).size,lens_size (d:=d) (x:=x)]

lemma force :
    d.taper z x * ‖send (d.lens x) (d.trayForce (H s) Y V x)‖^2 ≲ (H s ^ 369 * a)^2 := by
  have b := k.flash
  unfold exposure at b
  simp only [trayForce,send_add,send_send,send_smul,forward]
  unfold send
  mgrow [b,k.y.drift_le,k.v.drift_le,(k.y.seat i).size,lens_size (d:=d) (x:=x),
    k.y.taper_mint.val,hLarge s]

lemma local_rate :
    d.taper z x * d.prodRate (H s) false (mSq (d.gap Y V)) x ≺₀
      d.loss (H s) false x * d.pulse z Y V x + (H s ^ 370 * a)^2 := by
  have e : Ev (d.prodRate (H s) false (mSq (d.gap Y V)) x =
      2 * (d.gap Y V x ⋈ (send (d.lens x) (d.trayForce (H s) Y V x) +
        d.meter.conn d.X x * d.gap Y V x + d.gap Y V x * (d.meter.conn d.X x)ᵀ))) :=
    filter_all _ => (¡k.y.driven).gap_rate ¡k.v.driven ¡(k.y.seat i).frame_cd
      ¡(k.y.conn_force i) ¡(k.y.rotor i)
  have t : Ev (0 ≤ d.taper z x) := .of_forall (taper_nn ..)
  unfold pulse
  simp only [mSq] at *
  mgrow [t,e,k.force i,k.y.loss_large false,k.y.conn_small false i,hLarge s]

lemma leakage :
    max (adv (d.wind (H s)) (d.taper z) x) 0 * mSq (d.gap Y V) x ≺₀
      d.loss (H s) false x * d.pulse z Y V x + (H s ^ 370 * a)^2 := by
  have t : Ev (0 ≤ d.taper z x) := .of_forall (taper_nn ..)
  unfold pulse mSq
  mgrow [t,k.y.taper_adv false,k.y.loss_large false,k.gap_crude i,hFacts s]

lemma pulse_rate_eq : Ev (d.prodRate (H s) false (d.pulse z Y V) x =
    d.taper z x * d.prodRate (H s) false (mSq (d.gap Y V)) x +
      adv (d.wind (H s)) (d.taper z) x * mSq (d.gap Y V) x) := by
  filter_upwards [k.y.taper_mint.diff,k.y.gap_cd k.v.toTrack i] with _ t c
  unfold pulse prodRate
  rw [adv_mul _ t (c.differentiableAt one_ne_zero)]
  ring

omit i

lemma rate :
    Ev (d.prodRate (H s) false (d.pulse z Y V) x ≤ 0) ∨
    d.prodRate (H s) false (d.pulse z Y V) x ≺₀
      d.loss (H s) false x * d.pulse z Y V x + (H s ^ 370 * a)^2 := by
  rcases k.y.taper_zone with i|e
  · have t : Ev (0 ≤ mSq (d.gap Y V) x) := .of_forall (mSq_nn ..)
    ugrow [t,k.pulse_rate_eq i,k.local_rate i,k.leakage i,
      max_rule (adv (d.wind (H s)) (d.taper z) x)]
  · left
    refine e.mono fun g => ?_
    have u := pulse_off Y V g
    simp [prodRate,adv,u.eq_of_nhds,u.fderiv_eq]

lemma gain :
    Gain s d (d.carry (H s) (d.pulse z Y V)) x (d.pulse z Y V x) (H s ^ 370 * a) := by
  have t : Ev (0 ≤ d.pulse z Y V x) := pulse_nn
  unfold Gain Plus
  ugrow [t,k.y.carry_div (k.y.pulse_cd k.v.toTrack) false,k.rate,k.y.loss_large false,
    weight_pos (d:=d) (x:=x),hLarge s]

lemma exposure_paid (b : d.pulse z Y V x ≲ (H s ^ 383 * a)^2) :
    d.exposure z Y x ≲ (H s ^ 383 * a)^2 := by
  have f := k.flash
  unfold exposure at *
  unfold pulse mSq at b
  rcases k.y.taper_zone with i|e
  · have u := (k.y.seat i).unit.mono (d.undo Y V x)
    unfold send at u
    mgrow [u,f,b,(k.y.seat i).inv,(k.y.live i).screen_mint.val,hLarge s]
  · have z : Ev (d.taper z x = 0) := e.mono fun g => g.eq_of_nhds
    ugrow [z]

end Duo

namespace Flight

variable (y : Flight s z δ d false f Y)
include y

lemma dry (v : Flight s z δ d true f V) : Dry z d (d.pulse z Y V) where
  per := by
    filter_upwards [y.ready.repeats,y.shift,v.shift] with _ r y v t
    have r := r t
    exact periodic_iff.mpr fun _ _ => by
      simp only [pulse,mSq,gap,lens,pole,tray,Pi.sub_apply,table,grid r.frame,grid r.p_per,
        grid (r.taper_per z),grid (he_per (y.per t)),grid (he_per (v.per t))]
  cd _ hx := (y.track hx).pulse_cd (v.track hx)
  nn _ := pulse_nn
  bot _ hx t := by
    filter_upwards [y.init hx t,v.init hx t] with _ y v
    simp [pulse,mSq,gap,tray,table,y.2.2,v.2.2,send,cross]

theorem angular :
    Often z d (fun x A => d.exposure z Y x ≲ (H s ^ 383 * amplitude d.ε x A)^2) := by
  obtain ⟨V,v⟩ := y.ready.launch true y.fuel
  have h : Often z d (fun x A => Duo s z δ d f Y V x (amplitude d.ε x A)) := by
    majorize [y.low,v.low,v.flash] with x A l m b
    exact ⟨l,m,b⟩
  have g := collect y.ready ((y.dry v).safe y.ready)
    (q := d.pulse z Y V) (B := H s ^ 370) (by
      majorize [h] with x A k
      exact k.gain)
  majorize [h,g] with x A k b
  exact k.exposure_paid (by ugrow [b])

theorem gains :
    Often z d (fun x A =>
      d.taper z x * d.Z Y x ^ 2 ≲ (H s ^ 383 * amplitude d.ε x A)^2) := by
  majorize [y.low,y.angular] with x A k b
  rcases k.taper_zone with i|e
  · unfold exposure at b
    ugrow [b,k.via_angular i,k.taper_mint.val,hLarge s]
  · have z : Ev (d.taper z x = 0) := e.mono fun g => g.eq_of_nhds
    ugrow [z]

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine

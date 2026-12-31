module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine.Motion
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine

/-!
# Angular gain for an auxiliary phase shift

The remaining estimate on the transported field Y is weighted L²
control of angular Hessian (and hence of Z = G : Hess Y for G the
corrected metric), localized with `taper`.

Here we prove this for an auxiliary Y satisfying the same transport
equation but with ample additional damping. This lets us use a
local-in-time argument even though we can't afford strong damping in
the final estimate (rays may be followed a long time and we are applying
this with very little growth to spare). In Pulse we will transport the
difference of the solutions using our moving frame.

We transport Z itself, exploiting two cancellations:

* Lie derivative of G contracts with Hess Y like a moderate coefficient
  against angular Hessian, modulo lower terms;
* quadratic angular Hessian control by the square of Z via a null
  Lagrangian.

We put both observations together in a single current. Intuitively, the
null Lagrangian piece has negative divergence gaining angular Hessian,
modulo Z. Meanwhile the transport piece gains Z with ample margin.
For fluxes at boundaries we have the freedom to choose which
representative of angular derivatives (mod the transport field) to use,
so as to annul the null Lagrangian current's normal component at
highest order.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.SmoothAt
  SmoothBranching.TensorLinear SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open _root_.Filter _root_.Set SmoothBranching.WJ SmoothBranching.Ultra

sb_fix_matrix

variable {ι : Type} [Fintype ι]

/-! ## Angular part of a matrix -/

/-- Projection along X into the kernel of n. -/
def deck (X n : Vt) : M :=
  1 - (n ⬝ᵥ X)⁻¹ • Matrix.vecMulVec X n

def send (Q G : M) := Q * G * Qᵀ
def lift (Q H : M) := Qᵀ * H * Q
def compress (P B : M) := P * B * P

lemma send_cross (Q G H : M) : send Q G ⋈ H = G ⋈ lift Q H := by
  tensor_linear unfolding [send,cross,lift]

section
variable {X n : Vt} (nz : n ⬝ᵥ X ≠ 0)

lemma lift_symm (Q : M) {H : M} (s : Hᵀ = H) : (lift Q H)ᵀ = lift Q H := by
  tensor_linear unfolding [lift] [s]

lemma lift_diff {H : M} (s : Hᵀ = H) :
    H - lift (deck X n) H =
      (n ⬝ᵥ X)⁻¹ • (Matrix.vecMulVec (H *ᵥ X) n +
        Matrix.vecMulVec n ((deck X n)ᵀ *ᵥ (H *ᵥ X))) := by
  tensor_linear unfolding [lift,deck] [s]

include nz

lemma deck_kills : deck X n *ᵥ X = 0 ∧ (deck X n)ᵀ *ᵥ n = 0 := by
  constructor <;> tensor_linear unfolding [deck] [inv_mul_cancel₀ nz]

lemma lift_kill (H : M) : lift (deck X n) H *ᵥ X = 0 := by
  tensor_linear unfolding [lift] [(deck_kills nz).1]

lemma send_kill (G : M) : (send (deck X n) G)ᵀ *ᵥ n = 0 := by
  tensor_linear unfolding [send] [(deck_kills nz).2]

end

section

variable {q X : Vt} {P : M} (s : Screen P q)
include s

lemma compress_symm {B : M} (b : Bᵀ = B) : (compress P B)ᵀ = compress P B := by
  tensor_linear unfolding [compress] [s.symm,b]

lemma compress_q (B : M) : compress P B *ᵥ q = 0 := by
  tensor_linear unfolding [compress] [s.kill]

lemma trace_compress (B : M) : P ⋈ B = 1 ⋈ compress P B := by
  tensor_linear unfolding [cross,compress] [s.symm,s.proj]

variable (tan : q ⬝ᵥ X = 0) {B : M} (k : B *ᵥ X = 0)
include tan k

lemma compress_kills : compress P B *ᵥ X = 0 := by
  rw [s.form]
  tensor_linear unfolding [compress,screen] [tan,k]

variable (b : Bᵀ = B) {D : M} {m : ℝ} (d : Dᵀ = D) (r : D *ᵥ q = m • X)
include b d r

lemma cross_compress : D ⋈ B = D ⋈ compress P B := by
  rw [s.form]
  tensor_linear unfolding [cross,compress,screen] [d,r,b,tan,k]

lemma square_compress :
    D ⋈ (B * P * B) = D ⋈ (compress P B * compress P B) := by
  rw [cross_compress s tan (B := B*P*B)
    (by tensor_linear [k]) (by tensor_linear [b,s.symm]) d r]
  tensor_linear unfolding [cross,compress] [s.proj]

end

namespace Characteristic

variable {G P : M} {q X n : Vt} {m : ℝ} (c : Characteristic G q m X P)
include c

lemma weave (nz : n ⬝ᵥ X ≠ 0) {H : M} (s : Hᵀ = H) (w : ℝ) :
    let Q := deck X n
    let B := lift Q H
    let C := compress P B
    minors (w • weave (send Q G) (send Q P)) H =
      w * ((G ⋈ B) * (1 ⋈ C) - G ⋈ (C * C)) := by
  intro Q B C
  rw [weave_minors,send_cross,send_cross,trace_compress c.screen,
    send_cross,show lift Q (H * (send Q P)ᵀ * H) = B * P * B from ?_,
    square_compress c.screen c.tangent (lift_kill nz H) (lift_symm Q s) c.symm c.raise]
  unfold B
  tensor_linear unfolding [lift,send] [c.screen.symm]

end Characteristic

section
variable {G C : Hy M} {q : Hy Vt}

lemma Elliptic.coercive (e : Elliptic G q)
    (s : Ev (Cᵀ = C)) (k : Ev (C *ᵥ q = 0 ∧ C *ᵥ (G *ᵥ q) = 0)) :
    Ev (0 ≤ G ⋈ (C * C)) ∧ ‖C‖^2 ≲ G ⋈ (C * C) := by
  let f : Hy Vt := fun i => C i ⬝ᵥ (G *ᵥ C i)
  have l (i : Fin 4) : Ev (0 ≤ f i) ∧ ‖C i‖^2 ≲ f i :=
    e _ (k.mono fun k => ⟨(dotProduct_comm ..).trans (congrFun k.1 i),congrFun k.2 i⟩)
  have h : Ev (∀ i, 0 ≤ f i) := by
    exact eventually_all.mpr fun i => (l i).1
  have g : Ev (G ⋈ (C * C) = ∑ i, f i) := by
    filter_upwards [s] with _ s
    unfold f
    tensor_linear unfolding [cross] [s]
  have b (i : Fin 4) : Ev (0 ≤ f i ∧ f i ≤ G ⋈ (C * C)) := by
    filter_upwards [g,h] with _ g h
    exact ⟨h i,g.symm ▸ Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)⟩
  have u : ‖C‖ ≲ √(G ⋈ (C * C)) := by
    refine pi_bound fun i => ?_
    ugrow [l i,b i]
  ugrow [u,b 0]

end

/-! ## High current -/

section
variable (d : Engine ι) (h : ℝ) (z : Zone) (Y : Rf)

def Q (x : Vt) := deck (d.X x) (d.n x)

/-- Wave operator applied to Y -/
def Z (x : Vt) := d.G x ⋈ he Y x

def B (x : Vt) := lift (d.Q x) (he Y x)

def C (x : Vt) := compress (d.L x) (d.B Y x)

def good (x : Vt) := d.G x ⋈ (d.C Y x * d.C Y x)

def angularY (x : Vt) := compress (d.L x) (he Y x)

def exposure (x : Vt) := d.taper z x * ‖d.angularY Y x‖^2

def ribbon (x : Vt) := weave (send (d.Q x) (d.G x)) (send (d.Q x) (d.L x))

def band (x : Vt) := (d.W x * d.taper z x) • d.ribbon x
def topMass (x : Vt) := d.taper z x * d.Z Y x ^ 2
def ballast (h : ℝ) (Y : Rf) (x : Vt) := h^100 * vSq (grad Y) x

def high := d.carry h (d.topMass z Y) + lap (d.band z) Y + d.carry h (ballast h Y)

omit [Fintype ι]

lemma band_alt (x : Vt) : Alternate (d.band z x) := weave_alt ..

lemma mass_nn (x : Vt) : 0 ≤ d.topMass z Y x :=
  mul_nonneg (taper_nn ..) (sq_nonneg _)

lemma band_zero {x : Vt} (e : d.taper z x = 0) : d.band z x = 0 := by
  simp [band,e]

lemma high_zero {x : Vt} (g : grad Y x = 0) (i : he Y x = 0) :
    d.high h z Y x = 0 := by
  simp [high,lap_zero g,carry,topMass,Z,i,cross,ballast,vSq,g]

lemma front {x : Vt} (nz : d.n x ⬝ᵥ d.X x ≠ 0) :
    d.n x ⬝ᵥ lead (d.band z x) (grad Y x) (he Y x) = 0 :=
  lead_dot (send_kill nz _) (send_kill nz _) _ _ _

lemma flux_form {x v : Vt}
    (i : v ⬝ᵥ lead (d.band z x) (grad Y x) (he Y x) = 0) :
    v ⬝ᵥ d.high h z Y x =
      d.W x * (d.topMass z Y x + ballast h Y x) * (v ⬝ᵥ d.wind h x) -
        v ⬝ᵥ tail (grad (d.band z) x) (grad Y x) := by
  simp only [high,Pi.add_apply,lap,carry,dotProduct_add,dotProduct_sub,
    dotProduct_smul,i,smul_eq_mul]
  ring

lemma Repeats.high_per (r : d.Repeats) (p : Periodic Y) : Periodic (d.high h z Y) := by
  have t : Periodic (d.topMass z Y) :=
    periodic_iff.mpr fun _ _ => by simp only [topMass,Z,
      grid (r.taper_per z),grid r.G_per,grid (he_per p)]
  have b : Periodic (d.band z) :=
    periodic_iff.mpr fun _ _ => by simp only [band,ribbon,Q,grid r.W_per,
      grid (r.taper_per z),grid r.X_per,grid r.n_per,grid r.L_per,grid r.G_per]
  have g : Periodic (ballast h Y) :=
    periodic_iff.mpr fun _ _ => by simp only [ballast,vSq,grid p.grad]
  exact periodic_iff.mpr fun _ _ => by
    simp only [high,Pi.add_apply,grid (r.carry_per t h),grid (lap_per b p),grid (r.carry_per g h)]

end

variable {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)} {x : Hy Vt}
variable {f Y : Hy Rf} {a : Hy ℝ}

lemma Mint.send {F G : Hy Mf} (i : Mint s F x) (j : Mint s G x) :
    Mint s (fun y => send (F y) (G y)) x := (i.mm j).mm i.tr

lemma Mint.weave {E D : Hy Mf} (i : Mint s E x) (j : Mint s D x) :
    Mint s (fun y => weave (E y) (D y)) x :=
  (i.pair j).post (fun p => Engine.weave p.1 p.2) (fun _ =>
    contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
      contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => by
        unfold Engine.weave; apply ContDiffAt.div_const; smooth_at)

namespace Point

variable (p : Point s z δ d x)
include p

lemma oblique (i : Deep d x) : Ev (d.n x ⬝ᵥ d.X x ≠ 0) :=
  (p.live i).outward.1.mono fun h => h.ne'

lemma deck_mint (i : Deep d x) : Mint s d.Q x :=
  have l := p.live i
  (Mint.C _).sub (((p.helm_mint.dots l.ray_mint).inv l.outward.2).smul
    (l.ray_mint.dyad p.helm_mint))

lemma ribbon_mint (i : Deep d x) : Mint s d.ribbon x :=
  ((p.deck_mint i).send (p.live i).metric).weave
    ((p.deck_mint i).send (p.live i).screen_mint)

lemma band_jet : JetAt .base 2 (H s^96 * d.W x) (d.band z) x := by
  rcases p.taper_zone with i|e
  · exact ((p.W_jet.mul p.taper_mint.jet (.const _)).smul
      (p.ribbon_mint i).jet (.const _)).mono (by ugrow [])
  · exact JetAt.zero.congr (e.mono fun g => g.mono fun _ k => band_zero _ _ k)

lemma band_cost :
    ‖grad (d.band z) x‖ ≲ H s^96 * d.W x ∧
    ‖hess (d.band z) x‖ ≲ H s^96 * d.W x := by
  have b := j2_of_jet p.band_jet
  unfold j2 j1 at b
  vgrow [b]

lemma face (Y : Hy Rf) :
    Ev (d.n x ⬝ᵥ lead (d.band z x) (grad Y x) (he Y x) = 0) := by
  rcases p.taper_zone with i|e
  · exact (p.oblique i).mono (front _ _ _)
  · refine e.mono fun g => ?_
    rw [band_zero _ _ g.eq_of_nhds]
    tensor_linear unfolding [lead]

lemma out_pos {v : Hy Vt} (b : ‖v‖ ≲ 1) (l : High (v ⬝ᵥ d.wind (H s) x))
    (i : Ev (v ⬝ᵥ lead (d.band z x) (grad Y x) (he Y x) = 0)) :
    Ev (0 ≤ v ⬝ᵥ d.high (H s) z Y x) := by
  have e := i.mono (flux_form _ (H s) _ _)
  have t : Ev (0 ≤ d.topMass z Y x) := .of_forall (mass_nn ..)
  unfold ballast vSq at e
  mgrow [t,e,b,l.1,l.2,p.band_cost.1,hLarge s,weight_pos (d:=d) (x:=x),
    tail_le (grad (d.band z) x) (grad Y x)]

lemma wall (Y : Hy Rf) (j : Ev (z.collar δ x)) :
    Ev (0 ≤ grad Phase.outer x ⬝ᵥ d.high (H s) z Y x) := by
  have i := p.out_pos p.helm_mint.val (p.wind_out (j.mono Or.inl)) (p.face Y)
  filter_upwards [j,p.outer,i] with _ h e t
  rwa [← e h]

lemma top (Y : Hy Rf) (t : Ev (x 0 = d.b)) :
    Ev (0 ≤ d.high (H s) z Y x 0) := by
  simp only [← dot_dt]
  apply p.out_pos (.const _)
  · simp only [dot_dt,step]
    exact ⟨.of_forall one_pos,.rfl⟩
  · by_cases tor : z = .torus
    · filter_upwards [p.face Y,p.per tor] with _ e q
      rwa [q.n] at e
    · refine t.mono fun t => ?_
      rw [band_zero _ _ (d.taper_top tor t)]
      tensor_linear unfolding [lead]

end Point

omit [Fintype ι] in
lemma top_off {d : Engine ι} {x : Vt} (Y : Rf) (e : d.taper z =ᶠ[𝓝 x] 0) :
    d.topMass z Y =ᶠ[𝓝 x] 0 := e.mono fun _ g => by rw [topMass,g,Pi.zero_apply,zero_mul]

namespace Track

variable (k : Track s z δ d true f Y x)
include k

lemma Z_cd (i : Deep d x) : Ev (ContDiffAt ℝ 1 (d.Z Y) x) :=
  filter_all _ => cross_cd ((¡(k.live i).metric.cd).of_le (by decide))
    (he_cd (¡k.driven).cy)

lemma top_cd : Ev (ContDiffAt ℝ 1 (d.topMass z Y) x) := by
  rcases k.taper_zone with i|e
  · exact filter_all _ => ((¡k.taper_mint.cd).of_le (by decide)).mul ((¡(k.Z_cd i)).pow _)
  · exact e.mono fun g => contDiffAt_const.congr_of_eventuallyEq (top_off Y g)

lemma ballast_cd : Ev (ContDiffAt ℝ 1 (ballast (H s) Y) x) :=
  k.driven.mono fun q =>
    contDiffAt_const.mul ((q.g_cd.dotProduct q.g_cd).of_le (by decide))

lemma lap_on : Ev (ContDiffAt ℝ 1 (lap (d.band z) Y) x) :=
  filter_all _ => lap_cd ¡k.band_jet.cd (¡k.driven).cy

lemma high_cd : Ev (ContDiffAt ℝ 1 (d.high (H s) z Y) x) :=
  filter_all _ => ((¡(k.carry_cd k.top_cd)).add ¡k.lap_on).add ¡(k.carry_cd k.ballast_cd)

end Track

lemma Flight.high_safe (j : Flight s z δ d true f Y) : Safe z δ d (d.high (H s) z Y) where
  per := filter_all _ => fun t =>
    Repeats.high_per _ _ _ _ ((¡j.ready.repeats) t) ((¡j.shift).per t)
  cd _ hx := (j.track hx).high_cd
  bot _ hx t := (j.init hx t).mono fun g => high_zero _ _ _ _ g.2.1 g.2.2
  top _ hx := (j.ready.point hx).top Y
  wall _ hx := (j.ready.point hx).wall Y

/-! ## The high-order production -/

section
variable (d : Engine ι) (h : ℝ) (z : Zone) (Y : Rf)

def overhead (x : Vt) :=
  d.W x * (d.prodRate h true (ballast h Y) x - d.loss h true x * ballast h Y x) -
    tax (hess (d.band z) x) (grad Y x)

/-- Production from transporting Z, plus the angular quadratic. -/
def earn (x : Vt) :=
  d.prodRate h true (d.topMass z Y) x + d.taper z x * minors (d.ribbon x) (he Y x)

omit [Fintype ι]

lemma earn_off {x : Vt} (e : d.taper z =ᶠ[𝓝 x] 0) : d.earn h z Y x = 0 := by
  have g := top_off Y e
  simp [earn,prodRate,adv,e.eq_of_nhds,g.eq_of_nhds,g.fderiv_eq]

lemma ballast_prod {x : Vt} (i : DifferentiableAt ℝ (grad Y) x) :
    d.prodRate h true (ballast h Y) x =
      h^100 * (2 * (grad Y x ⬝ᵥ (adv (d.wind h) (grad Y) x + d.stop h true x • grad Y x))) := by
  rw [← vSq_rate _ _ _ i]
  unfold ballast prodRate
  have g : DifferentiableAt ℝ (vSq (grad Y)) x := i.dotProduct i
  rw [adv_mul _ (differentiableAt_const _) g,show adv (d.wind h) (fun _ => h^100) x = 0
    from by simp [adv]]
  ring

end

lemma minors_smul (F : Ribbon) (B : M) (w : ℝ) : minors (w • F) B = w * minors F B := by
  tensor_linear unfolding [minors]

lemma Track.div_high (k : Track s z δ d true f Y x) :
    Ev (divergence (d.high (H s) z Y) x =
      d.W x * (d.earn (H s) z Y x - d.loss (H s) true x * d.topMass z Y x) +
        d.overhead (H s) z Y x) := by
  filter_upwards [k.carry_cd k.top_cd,k.carry_cd k.ballast_cd,k.carry_div k.top_cd true,
    k.carry_div k.ballast_cd true,k.lap_on,k.band_jet.cd,k.driven] with _ i j a b l c p
  have i := i.differentiableAt one_ne_zero
  have l := l.differentiableAt one_ne_zero
  rw [high,div_add (i.add l) (j.differentiableAt one_ne_zero),div_add i l,a,b,
    lap_div c p.cy (band_alt _ _),earn,overhead]
  rw [band,minors_smul]
  ring

lemma Driven.wave {X : Vf} {t f Y : Rf} {G : Mf} {x : Vt}
    (q : Driven X t f Y x) (g : DifferentiableAt ℝ G x) :
    adv X (fun y => G y ⋈ he Y y) x + t x * (G x ⋈ he Y x) =
      G x ⋈ he f x - G x ⋈ drift X t Y x + drag G X x ⋈ he Y x := by
  rw [adv_cross _ g q.dh,q.adv_h]
  tensor_linear unfolding [cross,drag]

def force (d : Engine ι) (h : ℝ) (f Y : Rf) (x : Vt) :=
  d.G x ⋈ he f x - d.G x ⋈ drift (d.wind h) (d.stop h true) Y x + drag d.G d.X x ⋈ he Y x

lemma drag_congr {X Y : Vf} {x : Vt} (e : X =ᶠ[𝓝 x] Y) (G : Mf) :
    drag G X x = drag G Y x := by
  simp only [drag,adv,shear_congr e,e.eq_of_nhds]

lemma Track.wave (k : Track s z δ d true f Y x) (i : Deep d x) :
    Ev (adv (d.wind (H s)) (d.Z Y) x + d.stop (H s) true x * d.Z Y x = d.force (H s) f Y x) := by
  filter_upwards [k.driven,(k.live i).metric.diff,k.flown i] with _ q g e
  rw [force,← drag_congr e]
  exact q.wave g

def risk (d : Engine ι) (h : ℝ) (f Y : Rf) (x : Vt) :=
  2 * d.Z Y x * d.force h f Y x + (d.G x ⋈ d.B Y x) * (1 ⋈ d.C Y x)

lemma Track.price (k : Track s z δ d true f Y x) (i : Deep d x) :
    Ev (d.earn (H s) z Y x =
      adv (d.wind (H s)) (d.taper z) x * d.Z Y x ^ 2 +
        d.taper z x * (d.risk (H s) f Y x - d.good Y x)) := by
  filter_upwards [k.taper_mint.diff,k.Z_cd i,k.driven,k.wave i,k.oblique i,(k.live i).optic]
    with _ t l q e n o
  have l := l.differentiableAt one_ne_zero
  have m := o.char.weave n q.symm 1
  simp only [one_smul,one_mul] at m
  change minors (d.ribbon x) (he Y x) = (d.G x ⋈ d.B Y x) * (1 ⋈ d.C Y x) - d.good Y x at m
  rw [earn,m,risk,← e]
  unfold prodRate topMass
  rw [adv_mul _ t (l.fun_pow _),adv_pow _ _ l]
  ring

/-! ## Estimates -/

lemma Point.loss_bound (p : Point s z δ d x) : d.loss (H s) true x ≲ H s^72 := by
  unfold loss
  ugrow [(p.stop_jet true).val,p.change_bound,p.div_size,hLarge s]

lemma cross_sub (A B C : M) : A ⋈ B - A ⋈ C = A ⋈ (B - C) := by
  tensor_linear unfolding [cross]

lemma sub_cross (A B C : M) : A ⋈ C - B ⋈ C = (A - B) ⋈ C := by
  tensor_linear unfolding [cross]

lemma Track.coercive (k : Track s z δ d true f Y x) (i : Deep d x) :
    Ev (0 ≤ d.good Y x) ∧ ‖d.C Y x‖^2 ≲ d.good Y x := by
  have l := k.live i
  apply l.elliptic.coercive
  · exact filter_all _ => compress_symm (¡l.optic).char.screen (lift_symm _ (¡k.driven).symm)
  · filter_upwards [l.optic,k.oblique i] with _ o n
    have c := o.char
    refine ⟨compress_q c.screen _,?_⟩
    have m : d.C Y x *ᵥ d.X x = 0 :=
      compress_kills c.screen c.tangent (lift_kill n _)
    rw [c.raise,Matrix.mulVec_smul,m,smul_zero]

namespace Stow

section
variable (k : Stow s z δ d true f Y x a)
include k

lemma ballast_prod_le : d.prodRate (H s) true (ballast (H s) Y) x ≲ H s ^ 400 * a ^ 2 := by
  have e := k.driven.mono fun q => d.ballast_prod (H s) Y q.dg
  mgrow [e,k.driven.mono Driven.adv_gp,k.push1_le k.load k.valY,k.gradY,k.shear_size,hLarge s]

lemma overhead_le : d.overhead (H s) z Y x ≲ d.W x * (H s^300 * a)^2 := by
  have b : ballast (H s) Y x ≲ H s ^ 344 * a ^ 2 := by
    unfold ballast vSq
    mgrow [k.gradY]
  unfold overhead
  ugrow [tax_le (hess (d.band z) x) (grad Y x),k.band_cost.2,k.gradY,b,
    k.ballast_prod_le,k.loss_bound,hLarge s]

end

section

variable {fast : Bool} (k : Stow s z δ d fast f Y x a)
include k
variable (i : Deep d x)
include i

lemma B_error : ‖he Y x - d.B Y x‖ ≲ H s^194 * a := by
  have l := k.live i
  have v : ‖he Y x *ᵥ d.X x‖ ≲ H s^194 * a := by
    have e : Ev (he Y x *ᵥ d.X x = he Y x *ᵥ d.wind (H s) x) :=
      (k.core i).mono fun h => by rw [h]
    vgrow [e,k.wind_he]
  have b : ‖deck (d.X x) (d.n x)‖ ≲ 1 := (k.deck_mint i).val
  have e := k.driven.mono fun q => lift_diff (X:=d.X x) (n:=d.n x) q.symm
  unfold B Q
  mgrow [e,l.outward.2,v,b,k.helm.val]

lemma B_cost : d.G x ⋈ d.B Y x - d.Z Y x ≲ H s^194 * a := by
  have e : Ev (d.G x ⋈ d.B Y x - d.Z Y x = -(d.G x ⋈ (he Y x - d.B Y x))) :=
    .of_forall (by intro; rw [← cross_sub,Z]; abel)
  mgrow [e,k.B_error i,(k.live i).metric.val]

lemma angular_diff : ‖d.angularY Y x - d.C Y x‖ ≲ H s^194 * a := by
  simp only [angularY,C,compress,← sub_mul,← mul_sub]
  mgrow [k.B_error i,(k.live i).screen_mint.val]

lemma via_angular : d.Z Y x ≲ ‖d.angularY Y x‖ + H s^194 * |a| := by
  have l := k.live i
  have e : Ev (d.G x ⋈ d.B Y x = d.G x ⋈ d.C Y x) := by
    filter_upwards [k.driven,k.oblique i,l.optic] with _ q n o
    exact cross_compress o.char.screen o.char.tangent (lift_kill n _) (lift_symm _ q.symm)
      o.char.symm o.char.raise
  have m : Ev (d.C Y x = d.angularY Y x - (d.angularY Y x - d.C Y x)) :=
    .of_forall (sub_sub_cancel _ _).symm
  mgrow [m,e,k.B_cost i,l.metric.val,k.angular_diff i]

end

variable (k : Stow s z δ d true f Y x a) (i : Deep d x)
include k i

lemma box_force : d.G x ⋈ he f x ≲ H s^21 * a := by
  have e := k.driven.mono fun _ => sub_cross (d.A x) (d.G x) (he f x)
  mgrow [e,k.load.box,(k.live i).close,k.load.he,hLarge s]

lemma crude_Z : d.Z Y x ≲ s.K * H s ^ 122 * a := by
  unfold Z; mgrow [(k.live i).metric.val,k.hessY]

lemma drag_le : ‖drag d.G d.X x‖ ≲ H s^8 := by
  have l := k.live i
  have s₁ : ‖shear d.X x‖ ≲ H s^8 := by
    simp only [shear_norm]; exact l.ray_mint.grad_le
  unfold drag adv
  mgrow [l.metric.val,s₁,l.dG,l.ray_mint.val,hLarge s]

lemma force_less : d.force (H s) f Y x - drag d.G d.X x ⋈ d.B Y x ≲ H s^202 * a := by
  simp only [force,add_sub_assoc,cross_sub (drag _ _ _)]
  mgrow [k.drag_le i,k.B_error i,k.box_force i,(k.live i).metric.val,k.drift_le,hLarge s]

lemma bill : drag d.G d.X x ⋈ d.B Y x ≲ H s^8 * ‖d.C Y x‖ := by
  have e : Ev (drag d.G d.X x ⋈ d.B Y x = drag d.G d.X x ⋈ d.C Y x) := by
    filter_upwards [k.driven,k.oblique i,(k.live i).optic] with _ q n o
    exact cross_compress o.char.screen o.char.tangent (lift_kill n _) (lift_symm _ q.symm)
      o.drag_symm o.lie
  mgrow [e,k.drag_le i]

lemma risk_cost :
    d.risk (H s) f Y x ≺₀
      d.loss (H s) true x * d.Z Y x ^ 2 + d.good Y x + (H s^300 * a)^2 := by
  have e : 1 ⋈ d.C Y x ≲ ‖d.C Y x‖ := by mgrow []
  unfold risk
  ugrow [e,k.force_less i,k.bill i,k.B_cost i,k.loss_large true,k.loss_fast,k.coercive i,hLarge s]

lemma exposure_cost :
    ‖d.angularY Y x‖^2 ≲ d.good Y x + (H s^300 * a)^2 := by
  have m : Ev (d.angularY Y x = d.angularY Y x - d.C Y x + d.C Y x) :=
    .of_forall (sub_add_cancel _ _).symm
  mgrow [m,k.angular_diff i,k.coercive i,hLarge s]

lemma leaks :
    max (adv (d.wind (H s)) (d.taper z) x) 0 * d.Z Y x ^ 2 ≺₀
      d.loss (H s) true x * d.topMass z Y x + (H s^300 * a)^2 := by
  have t : Ev (0 ≤ d.taper z x) := .of_forall (taper_nn ..)
  unfold topMass
  ugrow [t,k.crude_Z i,k.taper_adv true,k.loss_large true,hFacts s]

omit i

def deficit (d : Engine ι) (h : ℝ) (z : Zone) (Y : Rf) (x : Vt) :=
  d.earn h z Y x - d.loss h true x * d.topMass z Y x + h⁻¹ * d.exposure z Y x

lemma budget : Plus (deficit d (H s) z Y x) ((H s^300 * a)^2) := by
  have t : Ev (0 ≤ d.taper z x) := .of_forall (taper_nn ..)
  unfold Plus deficit topMass exposure
  rcases k.taper_zone with i|g
  · have l := k.leaks i
    unfold topMass at l
    ugrow [t,l,k.price i,max_rule (adv (d.wind (H s)) (d.taper z) x),k.risk_cost i,
      (k.loss_large true).2,(k.coercive i).1,k.taper_mint.val,k.exposure_cost i,hLarge s]
  · have z : Ev (d.taper z x = 0) := g.mono fun e => e.eq_of_nhds
    ugrow [z,g.mono (earn_off d (H s) _ Y)]

theorem gain : Gain s d (d.high (H s) z Y) x (d.exposure z Y x) (H s^300 * a) := by
  have e : Ev (divergence (d.high (H s) z Y) x + d.W x * (H s)⁻¹ * d.exposure z Y x =
      d.W x * deficit d (H s) z Y x + d.overhead (H s) z Y x) :=
    k.div_high.mono fun g => by rw [g,deficit]; ring
  refine ⟨.of_forall (mul_nonneg (taper_nn ..) (sq_nonneg _)),?_⟩
  have b := k.budget
  unfold Plus at *
  ugrow [e,b,weight_pos (d:=d) (x:=x),k.overhead_le]

end Stow

/-- Gain on two derivatives of the phase shift, localized by the taper. -/
theorem Flight.flash (j : Flight s z δ d true f Y) :
    Often z d (fun x A => d.exposure z Y x ≲
      (H s ^ 313 * amplitude d.ε x A)^2) := by
  have b := collect j.ready j.high_safe (q:=d.exposure z Y) (B:=H s^300) (by
    majorize [j.low] with x A k
    exact k.gain)
  majorize [b] with x A t
  ugrow [t]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine

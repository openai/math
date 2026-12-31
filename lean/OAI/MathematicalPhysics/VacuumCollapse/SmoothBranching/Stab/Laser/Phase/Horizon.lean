module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine.Motion

/-!
# Angular gain for the phase shift

We prove the one remaining estimate on the transported field Y:
weighted L² control on

  Z = G : Hess Y,

at the packet. Here G is the slightly corrected, exactly optical metric;
we're only asking for this estimate inside the cutoff as measured by
`taper`.

To do this, transport Z itself, exploiting two cancellations:

* Lie derivative of G contracts with Hess Y like an O(1) coefficient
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

Finally, using this last estimate, we conclude the phase-shift
estimate and assemble `Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase

set_option autoImplicit false

noncomputable section

section
namespace Engine
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll SmoothAt TensorLinear Ultra.Grow

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open _root_.Filter _root_.Set WJ Ultra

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

lemma cost {C : M} (s : Cᵀ = C) (k : C *ᵥ X = 0) (S : M) :
    (Sᵀ * G + G * S) ⋈ C = 2*((P * S) ⋈ (G * C)) := by
  rw [c.screen.form]
  tensor_linear unfolding [Engine.screen,cross] [s,k,c.symm,c.raise]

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

lemma drag_cross {G : Mf} {q : Vf} {m : Rf} {X : Vf} {P : Mf} {x : Vt}
    (o : Optic G q m X P x) {B : M} (k : B *ᵥ X x = 0) (b : Bᵀ = B) :
    let C := compress (P x) B
    drag G X x ⋈ B = adv X G x ⋈ C + 2*((P x * shear X x) ⋈ (G x * C)) := by
  intro C
  have c := o.char
  rw [cross_compress c.screen c.tangent k b o.drag_symm o.lie,
    ← c.cost (compress_symm c.screen b) (compress_kills c.screen c.tangent k)]
  unfold C
  tensor_linear unfolding [drag,cross]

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

def ribbon (x : Vt) := weave (send (d.Q x) (d.G x)) (send (d.Q x) (d.L x))
def band (x : Vt) := (d.W h x * d.taper z x) • d.ribbon x
def topMass (x : Vt) := d.taper z x * d.Z Y x ^ 2
def ballast (h : ℝ) (Y : Rf) (x : Vt) := h^100 * vSq (grad Y) x

def high := d.carry h (d.topMass z Y) + lap (d.band h z) Y + d.carry h (ballast h Y)

omit [Fintype ι]

lemma band_alt (x : Vt) : Alternate (d.band h z x) := weave_alt ..

lemma mass_nn (x : Vt) : 0 ≤ d.topMass z Y x :=
  mul_nonneg (taper_nn ..) (sq_nonneg _)

lemma band_zero {x : Vt} (e : d.taper z x = 0) : d.band h z x = 0 := by
  simp [band,e]

lemma high_zero {x : Vt} (g : grad Y x = 0) (i : he Y x = 0) :
    d.high h z Y x = 0 := by
  simp [high,lap_zero g,carry,topMass,Z,i,cross,ballast,vSq,g]

lemma front {x : Vt} (nz : d.n x ⬝ᵥ d.X x ≠ 0) :
    d.n x ⬝ᵥ lead (d.band h z x) (grad Y x) (he Y x) = 0 :=
  lead_dot (send_kill nz _) (send_kill nz _) _ _ _

lemma flux_form {x v : Vt}
    (i : v ⬝ᵥ lead (d.band h z x) (grad Y x) (he Y x) = 0) :
    v ⬝ᵥ d.high h z Y x =
      d.W h x * (d.topMass z Y x + ballast h Y x) * (v ⬝ᵥ d.wind h x) -
        v ⬝ᵥ tail (grad (d.band h z) x) (grad Y x) := by
  simp only [high,Pi.add_apply,lap,carry,dotProduct_add,dotProduct_sub,
    dotProduct_smul,i,smul_eq_mul]
  ring

lemma Repeats.high_per (r : d.Repeats) (p : Periodic Y) : Periodic (d.high h z Y) := by
  have t : Periodic (d.topMass z Y) :=
    periodic_iff.mpr fun _ _ => by simp only [topMass,Z,
      grid (r.taper_per z),grid r.G_per,grid (he_per p)]
  have b : Periodic (d.band h z) :=
    periodic_iff.mpr fun _ _ => by simp only [band,ribbon,Q,grid (r.W_per h),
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

lemma band_jet : JetAt .base 2 (H s^18 * d.W (H s) x) (d.band (H s) z) x := by
  rcases p.taper_zone with i|e
  · exact ((p.W_jet.mul p.taper_mint.jet (.const _)).smul
      (p.ribbon_mint i).jet (.const _)).mono (by ugrow [])
  · exact JetAt.zero.congr (e.mono fun g => g.mono fun _ k => band_zero _ _ _ k)

lemma band_cost :
    ‖grad (d.band (H s) z) x‖ ≲ H s^18 * d.W (H s) x ∧
    ‖hess (d.band (H s) z) x‖ ≲ H s^18 * d.W (H s) x := by
  have b := j2_of_jet p.band_jet
  unfold j2 j1 at b
  vgrow [b]

lemma face (Y : Hy Rf) :
    Ev (d.n x ⬝ᵥ lead (d.band (H s) z x) (grad Y x) (he Y x) = 0) := by
  rcases p.taper_zone with i|e
  · exact (p.oblique i).mono (front _ _ _ _)
  · refine e.mono fun g => ?_
    rw [band_zero _ _ _ g.eq_of_nhds]
    tensor_linear unfolding [lead]

lemma out_pos {v : Hy Vt} (b : ‖v‖ ≲ 1) (l : High (v ⬝ᵥ d.wind (H s) x))
    (i : Ev (v ⬝ᵥ lead (d.band (H s) z x) (grad Y x) (he Y x) = 0)) :
    Ev (0 ≤ v ⬝ᵥ d.high (H s) z Y x) := by
  have e := i.mono (flux_form _ _ _ _)
  have t : Ev (0 ≤ d.topMass z Y x) := .of_forall (mass_nn ..)
  unfold ballast vSq at e
  mgrow [t,e,b,l.1,l.2,p.band_cost.1,hLarge s,weight_pos (d:=d) (s:=s) (x:=x),
    tail_le (grad (d.band (H s) z) x) (grad Y x)]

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
      rw [band_zero _ _ _ (d.taper_top tor t)]
      tensor_linear unfolding [lead]

end Point

omit [Fintype ι] in
lemma top_off {d : Engine ι} {x : Vt} (Y : Rf) (e : d.taper z =ᶠ[𝓝 x] 0) :
    d.topMass z Y =ᶠ[𝓝 x] 0 := e.mono fun _ g => by rw [topMass,g,Pi.zero_apply,zero_mul]

namespace Track
variable (k : Track s z δ d f Y x)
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

lemma lap_on : Ev (ContDiffAt ℝ 1 (lap (d.band (H s) z) Y) x) :=
  filter_all _ => lap_cd ¡k.band_jet.cd (¡k.driven).cy

lemma high_cd : Ev (ContDiffAt ℝ 1 (d.high (H s) z Y) x) :=
  filter_all _ => ((¡(k.carry_cd k.top_cd)).add ¡k.lap_on).add ¡(k.carry_cd k.ballast_cd)

end Track

lemma Flight.high_safe (j : Flight s z δ d f Y) : Safe z δ d (d.high (H s) z Y) where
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
  d.W h x * (d.prodRate h (ballast h Y) x - d.loss h x * ballast h Y x) -
    tax (hess (d.band h z) x) (grad Y x)

/-- Production from transporting Z, plus the angular quadratic. -/
def earn (x : Vt) :=
  d.prodRate h (d.topMass z Y) x + d.taper z x * minors (d.ribbon x) (he Y x)

omit [Fintype ι]

lemma earn_off {x : Vt} (e : d.taper z =ᶠ[𝓝 x] 0) : d.earn h z Y x = 0 := by
  have g := top_off Y e
  simp [earn,prodRate,adv,e.eq_of_nhds,g.eq_of_nhds,g.fderiv_eq]

lemma ballast_prod {x : Vt} (i : DifferentiableAt ℝ (grad Y) x) :
    d.prodRate h (ballast h Y) x =
      h^100 * (2 * (grad Y x ⬝ᵥ (adv (d.wind h) (grad Y) x + d.stop h x • grad Y x))) := by
  rw [← vSq_rate _ _ i]
  unfold ballast prodRate
  have g : DifferentiableAt ℝ (vSq (grad Y)) x := i.dotProduct i
  rw [adv_mul _ (differentiableAt_const _) g,show adv (d.wind h) (fun _ => h^100) x = 0
    from by simp [adv]]
  ring

end

lemma minors_smul (F : Ribbon) (B : M) (w : ℝ) : minors (w • F) B = w * minors F B := by
  tensor_linear unfolding [minors]

lemma Track.div_high (k : Track s z δ d f Y x) :
    Ev (divergence (d.high (H s) z Y) x =
      d.W (H s) x * (d.earn (H s) z Y x - d.loss (H s) x * d.topMass z Y x) +
        d.overhead (H s) z Y x) := by
  filter_upwards [k.carry_cd k.top_cd,k.carry_cd k.ballast_cd,k.carry_div k.top_cd,
    k.carry_div k.ballast_cd,k.lap_on,k.band_jet.cd,k.driven] with _ i j a b l c p
  have i := i.differentiableAt one_ne_zero
  have l := l.differentiableAt one_ne_zero
  rw [high,div_add (i.add l) (j.differentiableAt one_ne_zero),div_add i l,a,b,
    lap_div c p.cy (band_alt _ _ _),earn,overhead]
  rw [band,minors_smul]
  ring

lemma Driven.wave {X : Vf} {t f Y : Rf} {G : Mf} {x : Vt}
    (q : Driven X t f Y x) (g : DifferentiableAt ℝ G x) :
    adv X (fun y => G y ⋈ he Y y) x + t x * (G x ⋈ he Y x) =
      G x ⋈ he f x - G x ⋈ drift X t Y x + drag G X x ⋈ he Y x := by
  rw [adv_cross _ g q.dh,q.adv_h]
  tensor_linear unfolding [cross,drag]

def force (d : Engine ι) (h : ℝ) (f Y : Rf) (x : Vt) :=
  d.G x ⋈ he f x - d.G x ⋈ drift (d.wind h) (d.stop h) Y x + drag d.G d.X x ⋈ he Y x

lemma drag_congr {X Y : Vf} {x : Vt} (e : X =ᶠ[𝓝 x] Y) (G : Mf) :
    drag G X x = drag G Y x := by
  simp only [drag,adv,shear_congr e,e.eq_of_nhds]

lemma Track.wave (k : Track s z δ d f Y x) (i : Deep d x) :
    Ev (adv (d.wind (H s)) (d.Z Y) x + d.stop (H s) x * d.Z Y x = d.force (H s) f Y x) := by
  filter_upwards [k.driven,(k.live i).metric.diff,k.flown i] with _ q g e
  rw [force,← drag_congr e]
  exact q.wave g

def risk (d : Engine ι) (h : ℝ) (f Y : Rf) (x : Vt) :=
  2 * d.Z Y x * d.force h f Y x + (d.G x ⋈ d.B Y x) * (1 ⋈ d.C Y x)

lemma Track.price (k : Track s z δ d f Y x) (i : Deep d x) :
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

lemma Point.loss_bound (p : Point s z δ d x) : d.loss (H s) x ≲ H s^72 := by
  unfold loss
  ugrow [p.stop_jet.val,p.change_bound,p.div_size,hLarge s]

lemma cross_sub (A B C : M) : A ⋈ B - A ⋈ C = A ⋈ (B - C) := by
  tensor_linear unfolding [cross]

lemma sub_cross (A B C : M) : A ⋈ C - B ⋈ C = (A - B) ⋈ C := by
  tensor_linear unfolding [cross]

lemma Track.coercive (k : Track s z δ d f Y x) (i : Deep d x) :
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
variable (k : Stow s z δ d f Y x a)
include k

lemma ballast_prod_le : d.prodRate (H s) (ballast (H s) Y) x ≲ H s ^ 400 * a ^ 2 := by
  have e := k.driven.mono fun q => d.ballast_prod (H s) Y q.dg
  mgrow [e,k.driven.mono Driven.adv_g,k.push1_le k.load k.valY,k.gradY,k.shear_size,
    k.stop_jet.val,hLarge s]

lemma overhead_le : d.overhead (H s) z Y x ≲ d.W (H s) x * (H s^300 * a)^2 := by
  have b : ballast (H s) Y x ≲ H s ^ 320 * a ^ 2 := by
    unfold ballast vSq
    mgrow [k.gradY]
  unfold overhead
  ugrow [tax_le (hess (d.band (H s) z) x) (grad Y x),k.band_cost.2,k.gradY,b,
    k.ballast_prod_le,k.loss_bound,hLarge s]

variable (i : Deep d x)
include i

lemma B_error : ‖he Y x - d.B Y x‖ ≲ H s^182 * a := by
  have l := k.live i
  have v : ‖he Y x *ᵥ d.X x‖ ≲ H s^182 * a := by
    have e : Ev (he Y x *ᵥ d.X x = he Y x *ᵥ d.wind (H s) x) :=
      (k.core i).mono fun h => by rw [h]
    vgrow [e,k.wind_he]
  have b : ‖deck (d.X x) (d.n x)‖ ≲ 1 := (k.deck_mint i).val
  have e := k.driven.mono fun q => lift_diff (X:=d.X x) (n:=d.n x) q.symm
  unfold B Q
  mgrow [e,l.outward.2,v,b,k.helm.val]

lemma B_cost : d.G x ⋈ d.B Y x - d.Z Y x ≲ H s^182 * a := by
  have e : Ev (d.G x ⋈ d.B Y x - d.Z Y x = -(d.G x ⋈ (he Y x - d.B Y x))) :=
    .of_forall (by intro; rw [← cross_sub,Z]; abel)
  mgrow [e,k.B_error i,(k.live i).metric.val]

lemma box_force : d.G x ⋈ he f x ≲ H s^21 * a := by
  have e := k.driven.mono fun _ => sub_cross (d.A x) (d.G x) (he f x)
  mgrow [e,k.load.box,(k.live i).close,k.load.he,hLarge s]

lemma crude_Z : d.Z Y x ≲ s.K * H s ^ 110 * a := by
  unfold Z; mgrow [(k.live i).metric.val,k.hessY]

lemma force_less : d.force (H s) f Y x - drag d.G d.X x ⋈ d.B Y x ≲ H s^190 * a := by
  have l := k.live i
  have s₁ : ‖shear d.X x‖ ≲ H s^8 := by
    simp only [shear_norm]; exact l.ray_mint.grad_le
  have g := l.metric.val
  have b : ‖drag d.G d.X x‖ ≲ H s^8 := by
    unfold drag adv
    mgrow [g,s₁,l.dG,l.ray_mint.val,hLarge s]
  simp only [force,add_sub_assoc,cross_sub (drag _ _ _)]
  mgrow [b,k.B_error i,k.box_force i,g,k.drift_le,hLarge s]

lemma bill : drag d.G d.X x ⋈ d.B Y x ≲ ‖d.C Y x‖ := by
  have l := k.live i
  have e : Ev (drag d.G d.X x ⋈ d.B Y x =
      adv d.X d.G x ⋈ d.C Y x + 2*((d.L x * shear d.X x) ⋈ (d.G x * d.C Y x))) :=
    filter_all _ => drag_cross ¡l.optic (lift_kill ¡(k.oblique i) _) (lift_symm _ (¡k.driven).symm)
  unfold adv at e
  mgrow [e,l.dG,l.flex,l.metric.val,l.ray_mint.val]

lemma risk_cost :
    d.risk (H s) f Y x ≺₀
      d.loss (H s) x * d.Z Y x ^ 2 + d.good Y x + (H s^300 * a)^2 := by
  have e : 1 ⋈ d.C Y x ≲ ‖d.C Y x‖ := by mgrow []
  unfold risk
  ugrow [e,k.force_less i,k.bill i,k.B_cost i,k.loss_large,k.coercive i,hLarge s]

lemma earn_inside :
    Ev (d.earn (H s) z Y x ≤ 0) ∨
      d.earn (H s) z Y x ≺₀ d.loss (H s) x * d.topMass z Y x + (H s^300 * a)^2 := by
  have t : Ev (0 ≤ d.taper z x) := .of_forall (taper_nn ..)
  unfold topMass
  ugrow [t,k.price i,k.taper_adv,max_rule (adv (d.wind (H s)) (d.taper z) x),
    k.risk_cost i,k.loss_large,(k.coercive i).1,k.taper_mint.val,k.crude_Z i,hFacts s]

omit i

lemma earn_cost :
    Ev (d.earn (H s) z Y x ≤ 0) ∨
      d.earn (H s) z Y x ≺₀ d.loss (H s) x * d.topMass z Y x + (H s^300 * a)^2 := by
  rcases k.taper_zone with b|e
  · exact k.earn_inside b
  · exact .inl (e.mono fun g => (earn_off _ _ _ _ g).le)

theorem gain : Gain s d (d.high (H s) z Y) x (d.topMass z Y x) (H s^300 * a) := by
  have b : Ev (0 ≤ d.topMass z Y x) := .of_forall (mass_nn ..)
  unfold Gain Plus
  ugrow [b,k.div_high,k.loss_large,k.earn_cost,k.overhead_le,
    weight_pos (d:=d) (s:=s) (x:=x)]

end Stow

/-- Gain on two derivatives of the phase shift, localized by the taper. -/
theorem Flight.gains (j : Flight s z δ d f Y) :
    Often z d (fun x A => d.taper z x * d.Z Y x ^ 2 ≲
      (H s ^ 301 * amplitude d.ε x A)^2) := by
  have b := collect j.ready j.high_safe (q:=d.topMass z Y) (B:=H s^300) (by
    majorize [j.low] with x A k
    exact k.gain)
  majorize [b] with x A t
  unfold topMass at t
  ugrow [t]

/-! ## Returning the parametrix correction

Here we use the transport equation once more, now for the cancellation
of the potential. See `Stow.cancel`.
-/

def fringe (b : Fin 4 → Matrix ι ι ℝ) (v : ι → ℝ) :=
  Matrix.of fun i => b i *ᵥ v

lemma fringe_cost (b : Hy (Fin 4 → Matrix ι ι ℝ)) (v : Hy (ι → ℝ)) :
    ‖fringe b v‖ ≲ ‖b‖ * ‖v‖ := by
  refine pi_bound (w := fringe b v) fun i => ?_
  have e : Ev (‖b i‖ ≤ ‖b‖) := .of_forall (norm_le_pi_norm ..)
  change ‖b i *ᵥ v‖ ≲ _
  mgrow [e]

section
variable {Y : Rf} {P : Coeff ι} {V : Field ι} {x : Vt}

lemma box_jcomm (A : M) (e : Aᵀ = A) (Y : Rf) (V : Field ι) (x : Vt) :
    boxJet A (jcomm (j2 Y x) (j1 V x)).2 =
      (A ⋈ he Y x) • V x + (2 : ℝ) • ((Matrix.of (grad V x))ᵀ *ᵥ (A *ᵥ grad Y x)) := by
  funext k
  simp only [boxJet,jcomm,j2,j1,he,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply]
  tensor_linear unfolding [cross] [e]

lemma wc_strip (e : (P x).aᵀ = (P x).a) (c : ContDiffAt ℝ 2 Y x)
    (i : ContDiffAt ℝ 2 V x) :
    wc P (Y • V) x =
      -((((P x).a ⋈ he Y x) • V x +
        (2 : ℝ) • ((Matrix.of (grad V x))ᵀ *ᵥ ((P x).a *ᵥ grad Y x))) +
        (fringe (P x).b (V x))ᵀ *ᵥ grad Y x) +
      Y x • wc P V x := by
  rw [wc_smul P c i,LC.resid,box_jcomm _ e]
  congr 3
  funext k
  simp only [LC.lower,jcomm,j1,j2,Matrix.mulVec_zero,add_zero,
    Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma grad_strip (c : ContDiffAt ℝ 2 Y x) (i : ContDiffAt ℝ 2 V x) :
    Matrix.of (grad (Y • V) x) = Matrix.vecMulVec (grad Y x) (V x) +
      Y x • Matrix.of (grad V x) := by
  ext j k
  exact congrFun (pd_smul (c.differentiableAt (by decide))
    (i.differentiableAt (by decide))) k

lemma cold_strip (c : ContDiffAt ℝ 2 Y x) (i : ContDiffAt ℝ 2 V x)
    (a : Y x = 0) (b : grad Y x = 0) : j1 (Y • V) x = 0 := by
  refine Prod.ext (by simp [j1,a]) ?_
  change Matrix.of (grad (Y • V) x) = (0 : Matrix (Fin 4) ι ℝ)
  simp [grad_strip c i,b,a]

end

section

variable (d : Engine ι)

def fixup (Y : Rf) : Field ι := Y • d.g.B
def flaw (K : ℝ) (Y : Rf) := defect K d.P d.g d.u (d.fixup Y)

/-- The scalar to cancel. -/
def beat (Y : Rf) (x : Vt) :=
  2 * (d.p x ⬝ᵥ (d.A x *ᵥ grad Y x)) + d.g.μ x ⬝ᵥ d.u x

def fast (K : ℝ) (x : Vt) := K • Matrix.vecMulVec (d.p x) (d.g.D x)
def slow (K : ℝ) (x : Vt) := Matrix.of (grad d.g.B x) - d.fast K x

lemma vec_mul {κ : Type} [Fintype κ] (a : ι → ℝ) (b c : κ → ℝ) :
    Matrix.vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  rw [Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm ..

lemma flaw_eq (K : ℝ) {Y : Rf} {x : Vt} (e : (d.P x).aᵀ = (d.P x).a)
    (m : d.A x = (d.P x).a) (c : ContDiffAt ℝ 2 Y x) (i : ContDiffAt ℝ 2 d.g.B x) :
    d.flaw K Y x =
      Y x • wc d.P d.g.B x - ((d.A x ⋈ he Y x) • d.g.B x +
        (2 : ℝ) • ((d.slow K x)ᵀ *ᵥ (d.A x *ᵥ grad Y x)) +
        (fringe (d.P x).b (d.g.B x))ᵀ *ᵥ grad Y x) -
        (K * d.beat Y x) • d.g.D x := by
  rw [flaw,defect,fixup,wc_strip e c i,← m,beat,Glass.spike,Matrix.smul_mulVec,
      vec_mul,slow,Matrix.transpose_sub,Matrix.sub_mulVec,fast,Matrix.transpose_smul,
      Matrix.smul_mulVec,Matrix.transpose_vecMulVec,vec_mul]
  funext k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

end

variable {U : Hy (Field ι)}

lemma Stow.cancel (k : Stow s z δ d (d.source U) Y x a)
    (p : Ev (d.g.r x ≤ 1)) (b : ‖U x - d.u x‖ ≲ s.K⁻¹ * a) :
    d.beat Y x ≲ H s ^ 122 * s.K⁻¹ * a := by
  have i : Deep d x := p.mono fun j => j.trans_lt (by norm_num)
  have l := k.live i
  have e : Ev (d.beat Y x =
      2 * (d.p x ⬝ᵥ ((d.A x - d.G x) *ᵥ grad Y x)) -
        d.g.μ x ⬝ᵥ (U x - d.u x)) := by
    filter_upwards [p,k.core i,l.p_mass,k.driven,k.burns U i] with _ p c m j r
    have v : d.p x ⬝ᵥ (d.G x *ᵥ grad Y x) =
        grad Y x ⬝ᵥ (d.G x *ᵥ d.p x) := by
      tensor_linear [show (d.G x)ᵀ = d.G x from tune_symm ..]
    have h := j.move
    rw [adv,c,stop_zero _ _ p,zero_mul,sub_zero] at h
    rw [beat,Matrix.sub_mulVec,dotProduct_sub,dotProduct_sub,v,m,
        dotProduct_smul,smul_eq_mul,grad_dot,h,← r]
    ring
  mgrow [e,l.p_bound,l.close,k.gradY,b,l.mu_size,hLarge s]

structure PriceTag (s : Scale) (d : Hy (Engine ι)) (Y : Hy Rf) (x : Hy Vt)
    (a : Hy ℝ) : Prop where
  fix : ‖d.fixup Y x‖ ≺₀ 1 * a
  jet : ‖j1 (d.fixup Y) x‖ ≲ s.K * a
  flaw : ‖d.flaw s.K Y x‖ ≺₀ 1 * a

lemma Stow.box_bound (k : Stow s z δ d f Y x a)
    (p : Deep d x) (one : Ev (d.taper z x = 1))
    (g : d.taper z x * d.Z Y x ^ 2 ≲ (H s ^ 301 * a)^2) :
    d.A x ⋈ he Y x ≲ H s ^ 301 * a := by
  have e := k.driven.mono fun _ => sub_cross (d.A x) (d.G x) (he Y x)
  unfold Z at g
  mgrow [e,g,one,(k.live p).close,k.hessY,hLarge s]

namespace Stow

variable (k : Stow s z δ d (d.source U) Y x a) (p : Power s d.P d.g x)

include p

lemma slow_cost : ‖d.slow s.K x‖ ≲ small s := p.error

include k

lemma fast_cost : ‖d.fast s.K x‖ ≲ s.K * H s * small s := by
  rcases cut (d.g.r x) 1 with i|i
  · have l := k.live (i.mono fun b => b.trans_lt (by norm_num))
    unfold fast
    mgrow [l.p_bound,p.D]
  · unfold fast
    mgrow [(ev_imp.mp p.support i).right]

lemma fix_value : ‖d.fixup Y x‖ ≺₀ 1 * a := by
  change ‖Y x • d.g.B x‖ ≺₀ _
  vgrow [k.valY,p.B,hFacts s]

lemma fix_jet : ‖j1 (d.fixup Y) x‖ ≲ s.K * a := by
  have g : ‖grad (d.fixup Y) x‖ ≲ s.K * a := by
    have e : Ev (Matrix.of (grad (d.fixup Y) x) =
        Matrix.vecMulVec (grad Y x) (d.g.B x) +
          Y x • (d.slow s.K x + d.fast s.K x)) := by
      filter_upwards [k.driven,p.cd] with _ q c
      rw [slow,sub_add_cancel,fixup,grad_strip q.smooth c]
    mgrow [e,k.gradY,k.valY,p.B,slow_cost p,k.fast_cost p,hFacts s]
  unfold j1
  vgrow [g,k.fix_value p,hFacts s]

lemma price
    (m : Ev (d.A x = (d.P x).a)) (b : Substrate d.P x)
    (t : Ev (d.g.r x ≤ 2) → Ev (d.taper z x = 1))
    (v : d.taper z x * d.Z Y x ^ 2 ≲ (H s ^ 301 * a)^2)
    (g : ‖U x - d.u x‖ ≲ s.K⁻¹ * a) : PriceTag s d Y x a := by
  have h : (d.A x ⋈ he Y x) * ‖d.g.B x‖ ≺₀ a ∧
      s.K * d.beat Y x * ‖d.g.D x‖ ≺₀ a := by
    rcases cut (d.g.r x) 1 with i|i
    · have z := k.box_bound (i.mono fun q => q.trans_lt (by norm_num))
        (t (i.mono fun q => q.trans (by norm_num))) v
      ugrow [z,k.cancel i g,p.B,p.D,hFacts s]
    · have h := ev_imp.mp p.support i
      vgrow [h.left,h.right]
  refine ⟨k.fix_value p,k.fix_jet p,?_⟩
  have e := (((b.sound.good.and m).and k.driven).and p.cd).mono fun h =>
    flaw_eq d s.K h.1.1.1.1.isSymm h.1.1.2 h.1.2.smooth h.2
  mgrow [h,e,k.gradY,k.valY,p.B,p.wave,b.b,slow_cost p,
    k.lip.val,fringe_cost (d.P x).b (d.g.B x),hFacts s]

end Stow

lemma Ready.target {P : Hy Vt → Hy ℝ → Prop} (r : Ready s z δ d)
    (g : Often z d (fun x A => Ev (x ∈ d.T) → P x A)) :
    Major (MeasureTheory.volume.restrict d.T) P := by
  rw [Major.restrict_iff (r.compact.mono fun k => k.measurableSet)]
  have h := (Major.restrict_iff (.of_forall z.compact.measurableSet)).mp g
  majorize [h] with x A i hx
  exact i (filter_all _ => (¡r.sub) ¡hx) hx

namespace Flight

lemma free (j : Flight s z δ d f Y)
    (h : Ev (x ∈ interior (d.cell z))) (v : Ev (d.σ x < 0)) :
    PriceTag s d Y x a := by
  have hx : Ev (x ∈ d.here z) := h.mono fun h => z.box_sub _ _ (interior_subset h)
  have z : Ev (d.fixup Y x = 0 ∧ j1 (d.fixup Y) x = 0 ∧ d.flaw s.K Y x = 0) := by
    filter_upwards [h,v,hx,(j.track hx).rim.cd,j.shift,j.ready.cold] with _ m l h c b r
    have e : d.fixup Y =ᶠ[𝓝 x] 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.mp m,c.continuousAt.eventually (gt_mem_nhds l)]
        with y m l
      change Y y • d.g.B y = 0
      rw [b.off _ (z.box_sub _ _ m) l,zero_smul]
    refine ⟨e.eq_of_nhds,(j1_congr e).trans j1_zero,?_⟩
    rw [flaw,defect,r.off x h l,Matrix.mulVec_zero,wc_congr rfl e,wc_zero,sub_zero]
  exact ⟨by vgrow [z.left], by vgrow [z.right.left], by vgrow [z.right.right]⟩

variable (j : Flight s z δ d (d.source U) Y)
include j

theorem tag (u : Soft s z d U) :
    Major (MeasureTheory.volume.restrict d.T)
      (fun x A => PriceTag s d Y x (amplitude d.ε x A)) := by
  apply j.ready.target
  majorize [j.low,j.gains,u.close.point,Major.ae (.of_forall z.ae)] with x A k v g h hx
  rcases cut 0 (d.σ x) with i|i
  · obtain ⟨m,b,p⟩ := j.ready.powered _ (hx.and i)
    exact k.price p m b (j.ready.one hx) v g
  · exact j.free h i

lemma cold : Ev (d.Cold d.T (d.fixup Y)) := by
  have t : Ev (∀ x ∈ d.T, x 0 = d.a → Y x = 0 ∧ grad Y x = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr fun b =>
      (j.init (filter_all _ => z.box_sub _ _ ((¡j.ready.sub) ¡h)) b).mono
        fun k => ⟨k.1,k.2.1⟩
  filter_upwards [t,j.shift,j.ready.carrier,j.ready.sub] with _ t q c r
  exact ⟨fun x h b => cold_strip (q.cd.contDiffAt.of_le (by decide))
      (c x h) (t x h b).1 (t x h b).2,
    fun x h l => by
      change Y x • d.g.B x = 0
      rw [q.off x (z.box_sub _ _ (r h)) l,zero_smul]⟩

lemma output (u : Soft s z d U) : Output s z d (d.fixup Y) where
  cd := filter_all _ => fun _ h =>
    ((¡j.shift).cd.contDiffAt.of_le (by decide)).smul ((¡j.ready.carrier) _ h)
  per := filter_all _ => fun t a x k =>
    congrArg₂ (· • ·) ((¡j.shift).per t a x k) (((¡j.ready.repeats) t).g.B a x k)
  cold := j.cold
  off := .of_forall fun x _ e => by
    change Y x • d.g.B x = 0; rw [e,smul_zero]
  small := Tiny.of_point ((j.tag u).mono fun _ _ h => h.fix)
  bill := Pay.of_point ((j.tag u).mono fun _ _ h => h.jet)
  error := Tiny.of_point ((j.tag u).mono fun _ _ h => h.flaw)

end Flight

theorem works : Works := by
  intro _ _ _ _ _ _ r
  obtain ⟨U,u⟩ := r.soften
  obtain ⟨Y,j⟩ := r.launch (r.fueled u)
  exact ⟨_,j.output u⟩

end Engine
end

public theorem theory [Micro.TorAPI] [Micro.PhaseAPI] [Gate.StressAPI] : Theory where
  thicken := lit_thicken
  local_parametrix _ _ _ _ := local_of_amend Engine.works.amend
  long := model_long Engine.works.amend
  repair := Engine.works.repair

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Phase.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase

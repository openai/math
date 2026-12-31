module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIHits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Kicking off calibration in the scri sleeve

When we have through-room with the sleeve gauge, calibration follows
it. We also get the jet identities in `Hits` if the gauge is still.

Here is the key gauge computation. On an angular cut the lifted point
is `y` (`X` times sleeve factor), with angular tangent vectors `T`, and
second derivatives `H` (tractor connection derivatives). If the cut
moves with the plot in retarded time and `t` is the tangent vector in
that direction, then

* `t` is `I`, up to a multiple of `y`, by the metric and scale gauge.
* `H` is orthogonal to `t`, since the angular metric is preserved
  and `t` remains orthogonal to the angular vectors.
* `H` is orthogonal to `I` by parallelism.
* `H` has nonzero pairing with `y`. Thus `t` is `I`.

For a still gauge, repeat one computation with the radial motion:
since the angular metric is preserved to first order, `H` is orthogonal
to the radial vector.

The first result (which doesn't need stillness) will give the calibration
ODE upon change of variable and scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set hiding pair_comm
open Filter Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Sleeve
namespace Kick
open SmoothBranching.Extensions

variable {x : V 3} {c : V 4}

lemma dir_dot (hx : x ≠ 0) : dir x ⬝ᵥ dir x = 1 := by rw [← rad_sq, rad_dir hx, one_pow]

lemma dir_pd (hx : x ≠ 0) (i) : dir x ⬝ᵥ pd i dir x = 0 := by
  rw [pd, fderiv_dir hx, dotProduct_smul, dotProduct_sub, dotProduct_smul, dir_dot hx,
    smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]

lemma pd_dot (hx : x ≠ 0) (i j) :
    pd i dir x ⬝ᵥ pd j dir x = screen x i j / rad x ^ 2 := by
  rw [pd, fderiv_dir hx, smul_dotProduct, sub_dotProduct, smul_dotProduct, dir_pd hx,
    smul_zero, sub_zero, pd, fderiv_dir hx, dotProduct_smul, dotProduct_sub, dotProduct_smul]
  simp only [single_dotProduct, dotProduct_single, Pi.single_apply, smul_eq_mul, screen,
    Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm]
  ring

lemma trace_screen (hx : x ≠ 0) : ∑ i, screen x i i = 2 := by
  simp only [screen, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
    Finset.sum_sub_distrib]
  rw [← dotProduct, dir_dot hx]
  norm_num

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : V 4 → E}

lemma succ (hd : DifferentiableAt ℝ y c) (i : Fin 3) :
    pd i.succ y c = pd i (fun x => y (tx (c 0) x)) (sp c) := by
  rw [pd_tx_right, tx_sp]
  rwa [tx_sp]

lemma tick (hd : DifferentiableAt ℝ y c) :
    HasDerivAt (fun t => y (tx t (sp c))) (pd 0 y c) (c 0) := by
  simpa only [tx_sp] using hasDerivAt_tx_left (t := c 0) (x := sp c)
    (show DifferentiableAt ℝ y _ from by rwa [tx_sp])

end

/-! ### Auxiliary charts

Cut motion at constant plot position; radial (`z`) and/or retarded
time (`u`). -/

def tangent (l : Sleeve) (f : Rig) (q v : V 4) :=
  fderiv ℝ l.factor q v • X + l.factor q •
    evalOne (e (f.A (l.map q))) (fderiv ℝ l.map q v)

structure Cut where
  l : Sleeve
  f : Rig
  u : ℝ → ℝ
  z : ℝ → ℝ

namespace Cut

variable (a : Cut)

def q (c : V 4) := plot (a.u (c 0)) (a.z (c 0)) (sp c)
def p := a.l.map ∘ a.q
def r := a.l.factor ∘ a.q
def I := a.f.I ∘ a.p
def A := pullback a.f.A a.p
def B := pullback a.f.B a.p
def y (c) := a.r c • X
def T (i) (c) := D a.A a.y c i
def H (i j) (c) := D a.A (a.T j) c i
def G (i j) (c) := pair (a.T i c) (a.T j c)

structure Valid (c : V 4) : Prop where
  ne : sp c ≠ 0
  rad : 0 < 1 + a.z (c 0)
  u : ContDiffAt ℝ 2 a.u (c 0)
  z : ContDiffAt ℝ 2 a.z (c 0)
  field : ∀ᶠ q in 𝓝 (a.q c), a.l.Gauge a.f 2 q ∧ a.f.Exact 2 (a.l.map q)

namespace Valid

variable {a} (h : a.Valid c)
include h

lemma gauge : a.l.Gauge a.f 2 (a.q c) := h.field.self_of_nhds.1
lemma exact_ : a.f.Exact 2 (a.p c) := h.field.self_of_nhds.2
lemma pos : 0 < a.r c := h.gauge.pos
lemma sk (i) : skew (a.A c i) := skew_pullback h.exact_.good_A.sk i

lemma cq : ContDiffAt ℝ 2 a.q c :=
  cd_plot (h.u.comp c (contDiff_apply ℝ ℝ 0).contDiffAt)
    (h.z.comp c (contDiff_apply ℝ ℝ 0).contDiffAt)
    contDiff_sp.contDiffAt h.ne

lemma cp : ContDiffAt ℝ 2 a.p c :=
  h.gauge.cd_map.comp c h.cq

lemma cr : ContDiffAt ℝ 2 a.r c :=
  h.gauge.cd_factor.comp c h.cq

lemma cI : ContDiffAt ℝ 2 a.I c :=
  h.exact_.cd_I.comp c h.cp

lemma cy : ContDiffAt ℝ 2 a.y c :=
  h.cr.smul contDiffAt_const

lemma cA : ContDiffAt ℝ 1 a.A c :=
  cd_pullback (h.exact_.cd_A.of_le (by decide)) h.cp

lemma cT (i) : ContDiffAt ℝ 1 (a.T i) c := contDiffAt_pi.mp (cd_D h.cA h.cy) i
lemma cG (i j) : ContDiffAt ℝ 1 (a.G i j) c := cd_pair (h.cT i) (h.cT j)

lemma dq : DifferentiableAt ℝ a.q c := h.cq.differentiableAt (by decide)
lemma dp : DifferentiableAt ℝ a.p c := h.cp.differentiableAt (by decide)
lemma dr : DifferentiableAt ℝ a.r c := h.cr.differentiableAt (by decide)
lemma dI : DifferentiableAt ℝ a.I c := h.cI.differentiableAt (by decide)
lemma dy : DifferentiableAt ℝ a.y c := h.cy.differentiableAt (by decide)
lemma dA : DifferentiableAt ℝ a.A c := h.cA.differentiableAt (by decide)
lemma dT (i) : DifferentiableAt ℝ (a.T i) c := (h.cT i).differentiableAt one_ne_zero
lemma dG (i j) : DifferentiableAt ℝ (a.G i j) c := (h.cG i j).differentiableAt one_ne_zero

lemma near : ∀ᶠ d in 𝓝 c, a.Valid d := by
  have ht := (continuous_apply 0).continuousAt (x := c)
  filter_upwards [continuous_sp.continuousAt.eventually (eventually_ne_nhds h.ne),
    ht.eventually ((continuousAt_const.add h.z.continuousAt).eventually (lt_mem_nhds h.rad)),
    ht.eventually (h.u.eventually (by decide)), ht.eventually (h.z.eventually (by decide)),
    h.dq.continuousAt.eventually h.field.eventually_nhds] with d h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

lemma zed_q : zed (a.q c) = a.z (c 0) := zed_plot h.ne h.rad.le _

lemma q_succ (i : Fin 3) :
    pd i.succ a.q c = tx 0 ((1 + a.z (c 0)) • pd i dir (sp c)) := by
  rw [succ h.dq]
  simp only [q, tx_zero, sp_tx, plot]
  have hd : DifferentiableAt ℝ (fun x => (1 + a.z (c 0)) • dir x) (sp c) :=
    (differentiableAt_dir h.ne).const_smul (1 + a.z (c 0))
  rw [pd_tx (differentiableAt_const _) hd, pd_const]
  exact congrArg (tx 0) (pd_const_smul _)

lemma q_zero :
    pd 0 a.q c = tx (deriv a.u (c 0)) (deriv a.z (c 0) • dir (sp c)) := by
  have e := tick h.dq
  simp only [q, tx_zero, sp_tx, plot] at e
  exact e.unique ((h.u.differentiableAt (by decide)).hasDerivAt.tx
    (((h.z.differentiableAt (by decide)).hasDerivAt.const_add 1).smul_const _))

lemma pp (i) : pd i a.p c = fderiv ℝ a.l.map (a.q c) (pd i a.q c) :=
  pd_comp (h.gauge.cd_map.differentiableAt (by decide)) h.dq

lemma T_eq (i) : a.T i c = tangent a.l a.f (a.q c) (pd i a.q c) := by
  have ee : e (a.A c) i = evalOne (e (a.f.A (a.p c))) (pd i a.p c) := by
    rw [e, A, pullback_eq_evalOne, evalOne_e]
    rfl
  have dr : pd i a.r c = _ := pd_comp (h.gauge.cd_factor.differentiableAt (by decide)) h.dq
  unfold T y
  rw [D_smul h.dr (differentiableAt_const _), D_X, ee, h.pp, dr]
  rfl

lemma X_orth (v) : pair X (tangent a.l a.f (a.q c) v) = 0 := by
  have ha : Good (a.f.A (a.l.map (a.q c))) := h.exact_.good_A
  rw [tangent, pair_add_right, pair_smul_right, pair_smul_right, ha.frame.null, ha.frame.eval,
    mul_zero, mul_zero, zero_add]

lemma X_T (i) : pair X (a.T i c) = 0 := by rw [h.T_eq, h.X_orth]

lemma pair_tangent (v w) :
    pair (tangent a.l a.f (a.q c) v) (tangent a.l a.f (a.q c) w) =
      bil (a.l.metric a.f (a.q c)) v w := by
  have ha : Good (a.f.A (a.l.map (a.q c))) := h.exact_.good_A
  rw [tangent, pair_add_left, pair_smul_left, h.X_orth, mul_zero, zero_add, pair_smul_left,
    tangent, pair_add_right, pair_smul_right, pair_comm _ X, ha.frame.eval, mul_zero, zero_add,
    pair_smul_right, pair_evalOne, metric, smul_bil, Coord.pullback, bil_pull,
    jacmat_mulVec, jacmat_mulVec, sq, mul_assoc, ← Rig.metric_A]
  rfl

lemma G_eq (i j) :
    a.G i j c = bil (a.l.metric a.f (a.q c)) (pd i a.q c) (pd j a.q c) := by
  rw [G, h.T_eq, h.T_eq, h.pair_tangent]

lemma I_parallel : D a.A a.I c = 0 := by
  funext i
  rw [A, I, D_pullback h.dp (h.exact_.cd_I.differentiableAt (by decide)),
    h.exact_.parallel (by decide)]
  simp [evalOne]

lemma y_I : pair (a.y c) (a.I c) = a.z (c 0) := by
  rw [y, pair_smul_left, pair_X_left]
  exact h.gauge.scale.trans h.zed_q

lemma T_I (i) : pair (a.T i c) (a.I c) = pd i (fun d : V 4 => a.z (d 0)) c := by
  have e : (fun d => pair (a.y d) (a.I d)) =ᶠ[𝓝 c] fun d => a.z (d 0) :=
    h.near.mono fun _ hd => hd.y_I
  rw [← e.pd_eq, pd_pair_D (h.sk i) h.dy h.dI, h.I_parallel, Pi.zero_apply,
    pair_zero_right, add_zero]
  rfl

lemma dz : DifferentiableAt ℝ (fun d : V 4 => a.z (d 0)) c :=
  (h.z.comp c (contDiff_apply ℝ ℝ 0).contDiffAt).differentiableAt (by decide)

lemma T_zero_I : pair (a.T 0 c) (a.I c) = deriv a.z (c 0) := by
  rw [h.T_I]
  have ht := tick h.dz
  simp only [tx_zero] at ht
  exact ht.deriv.symm

lemma T_succ_I (i : Fin 3) : pair (a.T i.succ c) (a.I c) = 0 := by
  rw [h.T_I, succ h.dz]
  simp only [tx_zero, pd_const]

lemma H_I (i) (j : Fin 3) : pair (a.H i j.succ c) (a.I c) = 0 := by
  have e : (fun d => pair (a.T j.succ d) (a.I d)) =ᶠ[𝓝 c] fun _ => 0 :=
    h.near.mono fun _ hd => hd.T_succ_I j
  have eq := e.pd_eq (i := i)
  rw [pd_pair_D (h.sk i) (h.dT _) h.dI, h.I_parallel, Pi.zero_apply, pair_zero_right,
    add_zero, pd_const] at eq
  exact eq

lemma y_T (i) : pair (a.y c) (a.T i c) = 0 := by
  rw [y, pair_smul_left, h.X_T, mul_zero]

lemma H_X (i j) : a.r c * pair (a.H i j c) X = -a.G i j c := by
  have e : (fun d => pair (a.y d) (a.T j d)) =ᶠ[𝓝 c] fun _ => 0 :=
    h.near.mono fun _ hd => hd.y_T _
  have eq := e.pd_eq (i := i)
  rw [pd_pair_D (h.sk i) h.dy (h.dT j), pd_const] at eq
  rw [pair_comm, ← pair_smul_left, ← add_eq_zero_iff_eq_neg, add_comm]
  exact eq

lemma H_comm [GaugeAPI] (i j) : a.H i j c = a.H j i c := by
  have hk : K a.f.A (a.p c) = 0 :=
    CEFE.K_of_F (h.exact_.cd_raw.differentiableAt (by decide))
      (congrArg CEFE.Res.F h.exact_.exact_.eqn)
  have hx (k l) : F a.f.A (a.p c) k l *ᵥ X = 0 := congrFun (congrFun hk k) l
  unfold H T
  rw [← sub_eq_zero, D_comm h.dA h.cy, y, Matrix.mulVec_smul, A,
    F_pullback (h.exact_.cd_A.differentiableAt (by decide)) h.cp]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hx, smul_zero, Finset.sum_const_zero]

lemma pd_G (i j k) :
    pd i (a.G j k) c = pair (a.H i j c) (a.T k c) + pair (a.H i k c) (a.T j c) := by
  rw [pair_comm _ (a.T j c)]
  exact pd_pair_D (h.sk i) (h.dT j) (h.dT k)

/-! ### On scri -/

section
variable (hz : a.z (c 0) = 0)
include hz

omit h in
lemma sp_q : sp (a.q c) = dir (sp c) := by rw [q, hz, plot_zero, sp_tx]

lemma X_I : pair X (a.I c) = 0 := by
  have e := h.y_I
  rwa [hz, y, pair_smul_left, mul_eq_zero, or_iff_right h.pos.ne'] at e

lemma value (v w) :
    pair (tangent a.l a.f (a.q c) v) (tangent a.l a.f (a.q c) w) =
      form (a.q c) v w :=
  (h.pair_tangent v w).trans (h.gauge.value (h.zed_q.trans hz) v w)

lemma zero_zero :
    pair (a.T 0 c) (a.T 0 c) = 2 * deriv a.u (c 0) * deriv a.z (c 0) := by
  rw [h.T_eq, h.value hz, h.q_zero, form, sp_q hz, tx_zero, sp_tx, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, dir_dot h.ne, smul_eq_mul, smul_eq_mul]
  ring

lemma succ_zero (i : Fin 3) : a.G i.succ 0 c = 0 := by
  rw [G, h.T_eq, h.T_eq, h.value hz, h.q_succ, h.q_zero, hz, add_zero, one_smul, form,
    sp_q hz, tx_zero, zero_mul, sp_tx, sp_tx, dir_pd h.ne, zero_mul, mul_zero,
    dotProduct_smul, dotProduct_comm, dir_pd h.ne, smul_zero, sub_zero, add_zero, add_zero]

lemma succ_succ (i j : Fin 3) :
    a.G i.succ j.succ c = pd i dir (sp c) ⬝ᵥ pd j dir (sp c) := by
  rw [G, h.T_eq, h.T_eq, h.value hz, h.q_succ, h.q_succ, hz, add_zero, one_smul,
    one_smul, form, sp_q hz, tx_zero, tx_zero, zero_mul, zero_mul, add_zero, zero_add,
    sp_tx, sp_tx, dir_pd h.ne, zero_mul, sub_zero]

lemma H_now (i j : Fin 3) :
    pair (a.H i.succ j.succ c) (a.T 0 c) + pair (a.H i.succ 0 c) (a.T j.succ c) = 0 := by
  have ht : Tendsto (tx (c 0)) (𝓝 (sp c)) (𝓝 c) := by
    simpa only [ContinuousAt, tx_sp] using
      ((continuous_const (y := c 0)).tx continuous_id').continuousAt (x := sp c)
  have e : (fun x => a.G j.succ 0 (tx (c 0) x)) =ᶠ[𝓝 (sp c)] fun _ => 0 :=
    (ht.eventually h.near).mono fun _ hd => hd.succ_zero (by rwa [tx_zero]) j
  rw [← h.pd_G, succ (h.dG ..), e.pd_eq, pd_const]

lemma H_orth [GaugeAPI] (i j : Fin 3) (hd : pd 0 (a.G i.succ j.succ) c = 0) :
    pair (a.H i.succ j.succ c) (a.T 0 c) = 0 := by
  rw [h.pd_G, h.H_comm 0, h.H_comm 0] at hd
  have e := h.H_now hz j i
  rw [h.H_comm] at e
  linarith only [hd, e, h.H_now hz i j]

lemma exists_H : ∃ i : Fin 3, pair (a.H i.succ i.succ c) X ≠ 0 := by
  by_contra! hn
  have hz' (i) : screen (sp c) i i = 0 := by
    have he := h.H_X i.succ i.succ
    rwa [hn, mul_zero, h.succ_succ hz, pd_dot h.ne, eq_comm, neg_eq_zero, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ (rad_pos_iff.mpr h.ne).ne')] at he
  have he := trace_screen h.ne
  simp [hz'] at he

end

lemma G_scri (hz : a.z = fun _ => 0) (i j : Fin 3) : pd 0 (a.G i.succ j.succ) c = 0 := by
  apply (tick (h.dG ..)).unique
  apply (hasDerivAt_const _ (pd i dir (sp c) ⬝ᵥ pd j dir (sp c))).congr_of_eventuallyEq
  have ht : Tendsto (fun t => tx t (sp c)) (𝓝 (c 0)) (𝓝 c) := by
    simpa only [ContinuousAt, tx_sp] using
      (continuous_id'.tx (continuous_const (y := sp c))).continuousAt (x := c 0)
  filter_upwards [ht.eventually h.near] with t hd
  simpa only [sp_tx] using hd.succ_succ (congrFun hz _) i j

lemma G_ang (i j : Fin 3) :
    a.G i.succ j.succ c = (1 + a.z (c 0))^2 * bil (a.l.metric a.f (a.q c))
      (tx 0 (pd i dir (sp c))) (tx 0 (pd j dir (sp c))) := by
  rw [h.G_eq, h.q_succ, h.q_succ, ← bil_smul_smul,
    ← tx_smul, ← tx_smul, mul_zero]

lemma cm : ContDiffAt ℝ 1 (a.l.metric a.f) (a.q c) :=
  (((h.gauge.cd_factor.of_le (by decide)).pow 2).smul
    (((h.exact_.cd_g.comp (f := a.l.map) (a.q c) h.gauge.cd_map).of_le (by decide)).pull
      (h.gauge.cd_map.jacmat le_rfl)))

lemma G_still (hz : a.z (c 0) = 0) (du : deriv a.u (c 0) = 0) (dz : deriv a.z (c 0) = 1)
    (still : a.l.Still a.f (a.q c)) (i j : Fin 3) :
    pd 0 (a.G i.succ j.succ) c = 0 := by
  let C t := tx t (sp c)
  let v (i) := tx 0 (pd i dir (sp c))
  let b t := bil (a.l.metric a.f (a.q (C t))) (v i) (v j)
  have hc : C (c 0) = c := tx_sp c
  have ht : Tendsto C (𝓝 (c 0)) (𝓝 c) := by
    rw [← show 𝓝 (C (c 0)) = 𝓝 c from congrArg _ hc]
    exact continuousAt_id.tx continuousAt_const
  have dm : HasDerivAt (fun t => a.l.metric a.f (a.q (C t)))
      (fderiv ℝ (a.l.metric a.f) (a.q c) (tx 0 (sp (a.q c)))) (c 0) := by
    have d := tick h.dq
    rw [h.q_zero, du, dz, one_smul, ← sp_q hz] at d
    have hd := (h.cm.differentiableAt one_ne_zero).hasFDerivAt
    have he : a.q c = a.q (C (c 0)) := by rw [hc]
    nth_rw 2 [he] at hd
    exact hd.comp_hasDerivAt _ d
  have db : HasDerivAt b (-2 * b (c 0)) (c 0) := by
    have hv : b (c 0) = pd i dir (sp c) ⬝ᵥ pd j dir (sp c) := by
      rw [← h.succ_succ hz, h.G_ang, hz, add_zero, one_pow, one_mul]
      unfold b
      rw [hc]
    have d := dm.bil (hasDerivAt_const _ (v i)) (hasDerivAt_const _ (v j))
    rw [bil_zero_left, bil_zero_right, add_zero, add_zero] at d
    rw [hv, ← still (h.zed_q.trans hz) _ _ (by rw [sp_q hz, dir_pd h.ne])
      (by rw [sp_q hz, dir_pd h.ne])]
    exact d
  have d := (((h.z.differentiableAt (by decide)).hasDerivAt.const_add 1).pow 2).mul db
  norm_num [hz, dz] at d
  refine (tick (h.dG ..)).unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually h.near] with t hd
  simpa only [C, b, v, Pi.mul_apply, Pi.pow_apply, tx_zero, sp_tx] using hd.G_ang i j

lemma B_I : D a.B a.I c = 0 := by
  have e (i) : D a.B a.I c i = D a.A a.I c i := by
    rw [D, D, B, A, pullback_eq_evalOne, pullback_eq_evalOne, evalOne_mulVec,
      evalOne_mulVec]
    have hsame : (fun j => a.f.B (a.p c) j *ᵥ a.I c) = fun j => a.f.A (a.p c) j *ᵥ a.I c :=
      funext h.exact_.same_I
    rw [hsame]
  rw [funext e, h.I_parallel]

lemma B_y (i) : D a.B a.y c i = a.T i c := by
  have hsame : (fun j => a.f.B (a.p c) j *ᵥ X) = fun j => a.f.A (a.p c) j *ᵥ X :=
    funext h.exact_.same_e
  rw [T, D, D, B, A, pullback_eq_evalOne, pullback_eq_evalOne, y, Matrix.mulVec_smul,
    Matrix.mulVec_smul, evalOne_mulVec, evalOne_mulVec, hsame]

end Valid
end Cut

/-! ### A ray identity -/

lemma pair_mid {u v : V 6} (hu : pair X u = 0) (hv : pair X v = 0) :
    bil (eta 4) (middle u) (middle v) = pair u v := by
  rw [pair_X_left] at hu hv
  rw [pair_slots, hu, hv, zero_mul, mul_zero, zero_add, zero_add]

lemma ray {I t s H : V 6} {r : ℝ}
    (xi : pair X I = 0) (xt : pair X t = 0) (xs : pair X s = 0)
    (ii : pair I I = 0) (tt : pair t t = 0) (ti : pair t I = 0)
    (si : pair s I = 1) (st : pair s t = r)
    (hx : pair H X ≠ 0) (hi : pair H I = 0) (ht : pair H t = 0) :
    t = r • I := by
  rw [← pair_mid xs xi] at si
  rw [← pair_mid xs xt] at st
  have hn : middle I ≠ 0 := by
    intro h
    rw [h, bil_zero_right] at si
    exact zero_ne_one si
  obtain ⟨a, ha⟩ := (lorentz_eta 4).collinear ((pair_mid xi xi).trans ii).le hn
    ((pair_mid xt xt).trans tt).le (by rw [pair_mid xi xt, pair_comm, ti])
  rw [ha, bil_smul_right, si, mul_one] at st
  subst a
  have hx' : pair X (t - r • I) = 0 := by rw [pair_sub_right, pair_smul_right, xi, xt, mul_zero, sub_self]
  rw [pair_X_left] at hx'
  have e := eq_smul_X hx' (by rw [middle_sub, middle_smul, ha, sub_self])
  have hh := congrArg (pair H) e
  rw [pair_sub_right, pair_smul_right, hi, ht, mul_zero, sub_self, pair_smul_right,
    eq_comm, mul_eq_zero, or_iff_left hx] at hh
  rwa [hh, zero_smul, sub_eq_zero] at e

namespace Cut

def radial (a : Cut) (t : ℝ) : Cut :=
  { a with u := fun _ => a.u t, z := fun v => v - t }

variable {a : Cut}

local notation "b" => a.radial (c 0)

lemma rad_z : (b).z (c 0) = 0 := sub_self _
lemma rad_du : deriv (b).u (c 0) = 0 := deriv_const ..
lemma rad_dz : deriv (b).z (c 0) = 1 := ((hasDerivAt_id' _).sub_const _).deriv

namespace Valid

variable (h : a.Valid c) (hz : a.z (c 0) = 0)
include hz

lemma radial_q : (b).q c = a.q c := by rw [q, q, rad_z, hz]; rfl

lemma radial_I : (b).I c = a.I c := congrArg (fun z => a.f.I (a.l.map z)) (radial_q hz)

include h

lemma radial : (b).Valid c where
  ne := h.ne
  rad := by rw [rad_z, add_zero]; exact zero_lt_one
  u := contDiffAt_const
  z := contDiffAt_id.sub contDiffAt_const
  field := by rw [radial_q hz]; exact h.field

lemma radial_pd_q (i : Fin 3) : pd i.succ (b).q c = pd i.succ a.q c := by
  rw [(h.radial hz).q_succ, h.q_succ, rad_z, hz]

lemma radial_T (i : Fin 3) : (b).T i.succ c = a.T i.succ c := by
  rw [(h.radial hz).T_eq, h.T_eq, h.radial_pd_q hz, radial_q hz]
  rfl

lemma radial_A (i : Fin 3) : (b).A c i.succ = a.A c i.succ := by
  rw [A, A, pullback_eq_evalOne, pullback_eq_evalOne]
  change evalOne (a.f.A (a.l.map ((b).q c))) (pd i.succ (b).p c) =
    evalOne _ (pd i.succ a.p c)
  rw [(h.radial hz).pp, h.pp, h.radial_pd_q hz, radial_q hz]
  rfl

lemma radial_H (i j : Fin 3) : (b).H i.succ j.succ c = a.H i.succ j.succ c := by
  have ht : Tendsto (tx (c 0)) (𝓝 (sp c)) (𝓝 c) := by
    simpa only [ContinuousAt, tx_sp] using
      ((continuous_const (y := c 0)).tx continuous_id').continuousAt (x := sp c)
  have e : (fun x => (b).T j.succ (tx (c 0) x)) =ᶠ[𝓝 (sp c)]
      fun x => a.T j.succ (tx (c 0) x) :=
    (ht.eventually h.near).mono fun _ hd => by
      simpa only [tx_zero] using hd.radial_T (by rwa [tx_zero]) j
  rw [H, H, D, D, h.radial_A hz, h.radial_T hz, succ ((h.radial hz).dT _),
    succ (h.dT _), e.pd_eq]

lemma radial_zero :
    (b).T 0 c = tangent a.l a.f (a.q c) (tx 0 (sp (a.q c))) := by
  rw [(h.radial hz).T_eq, (h.radial hz).q_zero, rad_du, rad_dz, one_smul, radial_q hz, sp_q hz]
  rfl

lemma radial_cross : pair ((b).T 0 c) (a.T 0 c) = deriv a.u (c 0) := by
  rw [h.radial_zero hz, h.T_eq, h.value hz, h.q_zero, form, tx_zero, zero_mul, tx_zero, sp_tx,
    sp_tx, sp_q hz, dir_dot h.ne]
  ring

omit hz in
lemma time [GaugeAPI] (he : a.z = fun _ => 0) :
    a.T 0 c = deriv a.u (c 0) • a.I c := by
  have hz := congrFun he (c 0)
  have dz : deriv a.z (c 0) = 0 := by rw [he, deriv_const]
  obtain ⟨i, hx⟩ := h.exists_H hz
  exact ray (h.X_I hz) (h.X_T _) ((h.radial hz).X_T 0)
    h.exact_.norm_I (by rw [h.zero_zero hz, dz, mul_zero]) (h.T_zero_I.trans dz)
    (by rw [← radial_I hz, (h.radial hz).T_zero_I, rad_dz]) (h.radial_cross hz)
    hx (h.H_I _ _) (h.H_orth hz _ _ (h.G_scri he i i))

end Valid
end Cut

variable {l : Sleeve} {f : Rig} {k : ℕ∞ω}

/-! ### Calibrating in the sleeve -/

def weave (l : Sleeve) (f : Rig) : Cut := ⟨l, f, l.ret, fun _ => 0⟩

def path (l : Sleeve) (f : Rig) : Lace :=
  let a := weave l f
  { pos := a.p
    lam := fun c => c 0 * a.r c
    vel := fun c => a.y c - (c 0)⁻¹ • a.I c }

local notation "a" => weave l f
local notation "w" => path l f

lemma valid (h : l.Active f 2 c) : (a).Valid c where
  ne := h.1
  rad := by change (0 : ℝ) < 1 + 0; norm_num
  u := l.cd_ret h.2.1.ne'
  z := contDiffAt_const
  field := h.2.2 _ left_mem_uIcc

lemma start (l : Sleeve) (f : Rig) (x) :
    (path l f).state (tx 1 x) = f.start l x := by
  have e : (weave l f).q (tx 1 x) = l.rim x := by
    simp only [Cut.q, weave, tx_zero, sp_tx, ret_one, rim]
  simp only [Lace.state, path, Cut.r, Function.comp_apply, Cut.y, Cut.I, Cut.p, e, tx_zero,
    one_mul, inv_one, one_smul]
  rfl

lemma seg (h : l.Active f k c) {s} (hs : s ∈ uIcc (c 0) 1) :
    l.Active f k (tx s (sp c)) := by
  unfold Active
  rw [sp_tx, tx_zero]
  exact ⟨h.1, (lt_min h.2.1 zero_lt_one).trans_le hs.1,
    fun _ ht => h.2.2 _ (uIcc_subset_uIcc_right hs ht)⟩

lemma near (h : l.Active f k c) : ∀ᶠ d in 𝓝 c, l.Active f k d := by
  have ht := (continuous_apply 0).continuousAt (x := c)
  unfold Active
  rw [eventually_and, eventually_and]
  refine ⟨continuous_sp.continuousAt.eventually (eventually_ne_nhds h.1),
    ht.eventually (lt_mem_nhds h.2.1), Evolution.eventually_uIcc ht tendsto_const_nhds ?_⟩
  intro s hs
  rw [← nhds_prod_eq]
  have hp : 0 < s := (lt_min h.2.1 zero_lt_one).trans_le hs.1
  have cd : ContDiffAt ℝ 2 (fun z : V 4 × ℝ => plot (l.ret z.2) 0 (sp z.1)) (c, s) :=
    cd_plot ((l.cd_ret hp.ne').comp (f := Prod.snd) (g := l.ret) (c, s) contDiffAt_snd)
      contDiffAt_const contDiffAt_fst.sp h.1
  exact cd.continuousAt.eventually (h.2.2 s hs).eventually_nhds

lemma lit_open (h : l.Lit f k c) : ∀ᶠ d in 𝓝 c, l.Lit f k d := by
  have cd : ContDiffAt ℝ 2 l.atScri c :=
    cd_plot ((l.cd_ret h.1.2.1.ne').comp (f := fun d : V 4 => d 0) (g := l.ret) c
       (contDiff_apply ℝ ℝ 0).contDiffAt)
      contDiffAt_const contDiff_sp.contDiffAt h.1.1
  exact (near h.1).and (cd.continuousAt.eventually h.2.eventually_nhds)

variable (h : l.Active f 2 c)
include h

lemma lam_pos : 0 < (w).lam c := mul_pos h.2.1 (valid h).pos

lemma dl : DifferentiableAt ℝ (w).lam c := (differentiableAt_apply 0 c).mul (valid h).dr

lemma di : DifferentiableAt ℝ (fun d : V 4 => (d 0)⁻¹) c :=
  (differentiableAt_apply 0 c).inv h.2.1.ne'

lemma dv : DifferentiableAt ℝ (w).vel c := (valid h).dy.sub ((di h).smul (valid h).dI)

lemma dp : DifferentiableAt ℝ (w).pos c := (valid h).dp

lemma diff : DifferentiableAt ℝ (w).state c := (dp h).prodMk ((dl h).prodMk (dv h))

variable [GaugeAPI]

lemma time : D (a).B (a).y c 0 = -(c 0 ^ 2)⁻¹ • (a).I c := by
  have e : deriv (a).u (c 0) = -(c 0 ^ 2)⁻¹ :=
    ((hasDerivAt_inv h.2.1.ne').const_add (l.early - 1)).deriv
  rw [(valid h).B_y, (valid h).time rfl, e]

omit [GaugeAPI] in
lemma dscale : DifferentiableAt ℝ (fun d => (d 0)⁻¹ • (a).I d) c := (di h).smul (valid h).dI

lemma parallel : D (a).B (w).vel c 0 = 0 := by
  have g := valid h
  have e : pd 0 (fun d : V 4 => (d 0)⁻¹) c = -(c 0 ^ 2)⁻¹ := by
    have ht := tick (di h)
    simp only [tx_zero] at ht
    exact ht.unique (hasDerivAt_inv h.2.1.ne')
  change D _ (fun d => (a).y d - (d 0)⁻¹ • (a).I d) _ _ = 0
  rw [D_sub g.dy (dscale h), time h, D_smul (di h) g.dI, e,
    g.B_I, Pi.zero_apply, smul_zero, add_zero, sub_self]

lemma velocity : D (a).B (w).ξ c 0 = (w).vel c := by
  have e : (w).ξ = fun d => d 0 • (a).y d := funext fun d => mul_smul ..
  rw [e, D_smul (differentiableAt_apply 0 c) (valid h).dy, pd_proj, ite_eq_left rfl, one_smul, time h]
  rw [smul_smul, mul_neg, ← inv_pow, sq, ← mul_assoc, mul_inv_cancel₀ h.2.1.ne',
    one_mul, neg_smul, ← sub_eq_add_neg]
  rfl

lemma solve : pd 0 (w).state c = f.rhs ((w).state c) := by
  have hd : DifferentiableAt ℝ (fun d => ((w).lam d, (w).vel d)) c := (dl h).prodMk (dv h)
  unfold Lace.state
  rw [pd_prodMk (dp h) hd, pd_prodMk (dl h) (dv h)]
  exact (velocity_eq_of (valid h).exact_.good_B (lam_pos h).ne'
    ((D_ξ f.B (dl h) 0).symm.trans (velocity h)) (parallel h)).symm

lemma state : (f.cal l).state c = (w).state c := by
  let y (s : ℝ) := (w).state (tx s (sp c))
  have hy : f.evo.Sol y (uIcc (c 0) 1) := by
    intro s hs
    have hd := seg h hs
    have ht := hasDerivAt_tx_left (diff hd)
    rw [solve hd] at ht
    exact ⟨(valid hd).exact_.domain (lam_pos hd).ne' (by decide) _, ht.hasDerivWithinAt⟩
  have e := f.good.eq_of_sol isPreconnected_uIcc hy right_mem_uIcc left_mem_uIcc
  dsimp only [y] at e
  rw [start, tx_sp] at e
  exact e

lemma pos : (f.cal l).pos c = (a).p c := congrArg Prod.fst (state h)

lemma lam : (f.cal l).lam c = c 0 * (a).r c :=
  congrArg (fun x => x.2.1) (state h)

lemma I : (f.cal l).I f c = (a).I c := congrArg f.I (pos h)

lemma A : (f.cal l).A f c = (a).A c :=
  pullback_congr ((near h).mono fun _ hd => pos hd) rfl

lemma E (i : Fin 3) : (f.cal l).E f c i = (a).T i.succ c := by
  have e : (f.cal l).vel =ᶠ[𝓝 c] fun d => (a).y d - (d 0)⁻¹ • (a).I d :=
    (near h).mono fun _ hd => congrArg (fun x => x.2.2) (state hd)
  have g := valid h
  rw [Lace.E, D_congr (A h) e, D_sub g.dy (dscale h), D_smul (di h) g.dI,
    g.I_parallel, Pi.zero_apply, smul_zero, add_zero, succ (di h)]
  simp only [tx_zero, pd_const, zero_smul, sub_zero]
  rfl

lemma DE (i j : Fin 3) :
    D ((f.cal l).A f) (fun d => (f.cal l).E f d j) c i.succ =
      (a).H i.succ j.succ c :=
  congrFun (D_congr (A h) ((near h).mono fun _ hd => E hd j)) i.succ

lemma hits (hs : l.Still f (l.atScri c)) : l.Hits f c := by
  have g := valid h
  let b := (a).radial (c 0)
  have hz : (a).z (c 0) = 0 := rfl
  have r : b.Valid c := g.radial hz
  have still : b.l.Still b.f (b.q c) := by
    unfold b
    rw [Cut.Valid.radial_q hz]
    exact hs
  have side : l.side f c = b.T 0 c := by
    unfold b
    rw [g.radial_zero hz, tangent, evalOne_e]
    rfl
  have e (i) : pair (l.side f c) ((f.cal l).E f c i) = 0 := by
    rw [side, E h, ← g.radial_T hz, pair_comm]
    exact r.succ_zero Cut.rad_z _
  refine ⟨pos h, lam h, ?_, ?_, ?_, ?_, e, ?_⟩
  · intro i j
    rw [E h, E h]
    exact (g.succ_succ hz i j).trans (pd_dot h.1 i j)
  · rw [side, r.zero_zero Cut.rad_z]
    rw [show deriv b.u (c 0) = 0 from Cut.rad_du, mul_zero, zero_mul]
  · rw [side, pair_comm, r.X_T]
  · rw [side, I h, ← Cut.Valid.radial_I hz]
    exact r.T_zero_I.trans Cut.rad_dz
  · intro i j
    rw [Lace.J, pair_add_right, pair_add_right, pair_smul_right, pair_smul_right,
      pair_smul_right, e, e, mul_zero, mul_zero, add_zero, add_zero,
      DE h, side, ← g.radial_H hz, pair_comm]
    have hw := r.G_still Cut.rad_z Cut.rad_du Cut.rad_dz still i j
    rw [r.H_orth Cut.rad_z i j hw, mul_zero]

end Sleeve.Kick
open Sleeve

theorem hitsAPI [GaugeAPI] : HitsAPI where
  pos h low := Kick.pos (h.of_le ((show (2 : ℕ∞ω) ≤ 32 by decide).trans low))
  hits h low := (Kick.lit_open h).mono fun _ hd =>
    Kick.hits (hd.1.of_le ((show (2 : ℕ∞ω) ≤ 32 by decide).trans low)) hd.2.self_of_nhds
  lit_open := Kick.lit_open

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.hitsAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Child
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Integral
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindowAndAmplitudeBounds
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Resolved tangent equation (RD4)

We give the retarded solve for all regular data over the
Colombeau scalars. Only assumes that the Picard matrices
converge; uniqueness without any bounds on competitors.

On each active aperture we get the intrinsic stroke, solver,
and transmission (`Station.strokeFacts`), plus a quiet-zone result.

We also show convergence and pricing of the tangent solver,
under the mildness assumption, by strict contraction.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

section
variable {x : Venue I} {t : 𝓡}

namespace World.OK

variable (hw : w.OK)
include hw

theorem extV {a b} (h : ∀ x, x.1 ∈ w.W → EqOn (w.pathV x a) (w.pathV x b) w.U) : a = b :=
  funext fun j => hw.ext fun _ hp => congrFun (h _ hp.2.1 hp.1) j

variable {z : Venue I}

theorem pathV (hz : z.1 ∈ w.W) (v) :
    RegularOn (w.pathV z v) w.U :=
  (hw.reg_vec v).comp (RegularOn.id.prod (.const z)) fun _ ht => ⟨ht, hz, trivial⟩

theorem pathM (hz : z.1 ∈ w.W) (M) :
    RegularOn (w.pathM z M) w.U :=
  (hw.reg_mat M).comp (RegularOn.id.prod (.const z)) fun _ ht => ⟨ht, hz, trivial⟩

theorem path_prim (hx : x.1 ∈ w.W) (ht : t ∈ w.U) (a) :
    w.pathV x (A.prim ∘ a) t = intervalIntegral w.start t (w.pathV x a) :=
  hw.prim_vec a ⟨ht, hx, trivial⟩

omit [Fintype I] [DecidableEq I]

theorem unique : UniqueDiffOn 𝓡 w.U := hw.open_U.uniqueDiffOn

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [ModelVectorSpace Y Y₀] {f : 𝓡 → Y}

theorem integral (hf : RegularOn f w.U) : RegularOn (fun t => intervalIntegral w.start t f) w.U :=
  hf.intervalIntegral_right hw.open_U hw.ord hw.start

theorem dirDerivWithin_integral (hf : RegularOn f w.U) (ht : t ∈ w.U) :
    dirDerivWithin w.U 1 (fun t => intervalIntegral w.start t f) t = f t :=
  (hasDerivWithinAt_intervalIntegral hw.ord hf.ni hw.start ht).derivWithin (hw.unique _ ht)

theorem ftc (hf : RegularOn f w.U) {g} (hd : EqOn (dirDerivWithin w.U 1 f) g w.U)
    (ht : t ∈ w.U) :
    intervalIntegral w.start t g = f t - f w.start :=
  intervalIntegral_eq_sub_of_derivWithin hw.ord hf.ni (fun _ hz => by
    rw [← hd hz]
    exact (hf.diff _ hz).hasDerivWithinAt) hw.start ht

variable {r v : 𝓡 → AsymptoticVector3}

private theorem parts {A : 𝓡 → AsymptoticMatrix3}
    (ha : RegularOn A w.U) (hv : RegularOn v w.U) (ht : t ∈ w.U)
    (e : ∀ z ∈ w.U,
      dirDerivWithin w.U 1 A z *ᵥ intervalIntegral w.start z v + A z *ᵥ v z = r z) :
    intervalIntegral w.start t r = A t *ᵥ intervalIntegral w.start t v := by
  have b := hw.integral hv
  rw [hw.ftc (ha.mulVec b) _ ht, intervalIntegral_same, Matrix.mulVec_zero, sub_zero]
  intro z hz
  rw [(ha.cdr hw.unique hz).dirDerivWithin_mulVec
    (b.cdr hw.unique hz), hw.dirDerivWithin_integral hv hz]
  exact e z hz

end World.OK

namespace SingleAngleGeometry
open Matrix Filter
variable {u : SingleAngleGeometry w}

/-! ## Fundamental matrices at a point; variation of constants -/

theorem Land.ivp {f : DifferentialLayer.Mat3 w.Sym → DifferentialLayer.Mat3 w.Sym}
    (a : Land f) (hw : w.OK) (hx : x.1 ∈ w.W)
    (hf : Continuous f) :
    w.pathM x (fund f) w.start = 1 ∧
    EqOn (dirDerivWithin w.U 1 (w.pathM x (fund f))) (w.pathM x (f (fund f))) w.U := by
  have cont : Continuous (advance f) :=
    continuous_const.add (hf.matrix_map A.continuous_prim)
  have e : advance f (fund f) = fund f := isFixedPt_of_tendsto_iterate a cont.continuousAt
  let r := w.pathM x (f (fund f))
  have g (t) (ht : t ∈ w.U) :
      w.pathM x (fund f) t = 1 + intervalIntegral w.start t r := by
    rw [← e, advance, World.pathM, A.mat_add, A.mat_one, hw.prim_mat _ (show (t, x) ∈ w.S from
      ⟨ht, hx, trivial⟩)]
  refine ⟨by rw [g _ hw.start, intervalIntegral_same, add_zero], fun t ht => ?_⟩
  have d := (hasDerivWithinAt_intervalIntegral hw.ord
    (hw.pathM hx (f (fund f))).ni hw.start ht).const_add 1
  exact (d.congr g (g t ht)).derivWithin (hw.unique _ ht)

local notation "traj" => w.pathM x

namespace Fundamental
variable (hw : w.OK) (hx : x.1 ∈ w.W) (h : u.Settles)
include hw hx h

private theorem dU :
    traj u.U w.start = 1 ∧
    EqOn (dirDerivWithin w.U 1 (traj u.U)) (fun t => -(traj u.drift t * traj u.U t)) w.U := by
  have g := h.first.ivp hw hx (continuous_const.matrix_mul continuous_id').neg
  refine ⟨g.1, fun _ ht => (g.2 ht).trans ?_⟩
  rw [World.pathM, A.mat_neg, A.mat_mul]
  rfl

private theorem dV :
    traj u.V w.start = 1 ∧
    EqOn (dirDerivWithin w.U 1 (traj u.V)) (fun t => traj u.V t * traj u.drift t) w.U := by
  have g := h.second.ivp hw hx (continuous_id'.matrix_mul continuous_const)
  exact ⟨g.1, fun _ ht => (g.2 ht).trans (A.mat_mul ..)⟩

private theorem inv (ht : t ∈ w.U) : traj u.U t * traj u.V t = 1 := by
  have a := hw.pathM hx u.V
  have b := hw.pathM hx u.U
  have d : EqOn (dirDerivWithin w.U 1 (fun t => traj u.V t * traj u.U t)) (fun _ => 0) w.U := by
    intro z hz
    rw [(a.cdr hw.unique hz).dirDerivWithin_matMul
      (b.cdr hw.unique hz), (dU hw hx h).2 hz, (dV hw hx h).2 hz]
    simp [Matrix.mul_assoc]
  have e := hw.ftc (a.matMul b) d ht
  rw [(dU hw hx h).1, (dV hw hx h).1] at e
  apply mul_eq_one_comm.mp
  simpa [sub_eq_zero] using e.symm

variable {r v : 𝓡 → AsymptoticVector3}

omit h in
theorem regular (hr : RegularOn r w.U) :
    RegularOn (u.pathSolve x r) w.U :=
  have hf := (hw.pathM hx u.L).mulVec hr
  hf.sub ((hw.pathM hx u.drift).mulVec ((hw.pathM hx u.U).mulVec
    (hw.integral ((hw.pathM hx u.V).mulVec hf))))

theorem solve (hr : RegularOn r w.U) (ht : t ∈ w.U) :
    u.pathSolve x r t = traj u.L t *ᵥ r t -
      traj u.drift t *ᵥ intervalIntegral w.start t (u.pathSolve x r) := by
  -- The integral of our answer is U times the Duhamel integral: check by parts.
  rw [hw.parts (hw.pathM hx u.U)
    ((hw.pathM hx u.V).mulVec ((hw.pathM hx u.L).mulVec hr)) ht]
  · rfl
  intro z hz
  rw [(dU hw hx h).2 hz, neg_mulVec, ← mulVec_mulVec,
    mulVec_mulVec _ (traj u.U z), inv hw hx h hz, one_mulVec, neg_add_eq_sub]
  rfl

/-- Uniqueness; no convergence assumption on a competitor, nor
regularity of the forcing. -/
theorem uniqueness (hv : RegularOn v w.U)
    (he : ∀ z ∈ w.U, v z = traj u.L z *ᵥ r z - traj u.drift z *ᵥ intervalIntegral w.start z v) :
    EqOn v (u.pathSolve x r) w.U := by
  intro t ht
  dsimp only [pathSolve]
  -- The Duhamel integral must be V times the integral of v, again by parts.
  rw [hw.parts (hw.pathM hx u.V) hv ht, mulVec_mulVec _ (traj u.U t), inv hw hx h ht, one_mulVec]
  · exact he _ ht
  intro z hz
  rw [(dV hw hx h).2 hz, he z hz, ← mulVec_mulVec, ← mulVec_add, add_sub_cancel]

omit h in
theorem path_tangent {g : DifferentialLayer.Vec w.Sym} {r}
    (hr : EqOn (w.pathV x g) r w.U) :
    EqOn (w.pathV x (u.tangent g)) (u.pathSolve x r) w.U := by
  intro z hz
  dsimp only [World.pathV, tangent, pathSolve]
  rw [A.vec_sub, A.vec_mulVec, A.vec_mulVec, A.vec_mulVec,
    hw.prim_vec _ (show (z, x) ∈ w.S from ⟨hz, hx, trivial⟩), ← hr hz]
  have q (t) (ht : t ∈ w.U) :
      A.vec (w.here (t, x)) (u.V *ᵥ (u.L *ᵥ g)) = traj u.V t *ᵥ (traj u.L t *ᵥ r t) := by
    rw [A.vec_mulVec, A.vec_mulVec, ← hr ht]
  rw [intervalIntegral_congr (fun t ht => q t (hw.ord.uIcc_subset hw.start hz ht))]

end Fundamental

theorem Settles.resolves (h : u.Settles) (hw : w.OK)
    {v g} (hv : v = u.L *ᵥ g - u.drift *ᵥ (A.prim ∘ v)) :
    v = u.tangent g := by
  apply hw.extV
  intro x hx
  refine (Fundamental.uniqueness hw hx h (hw.pathV hx v) ?_).trans
    (Fundamental.path_tangent hw hx (fun _ _ => rfl)).symm
  intro z hz
  rw [← hw.path_prim hx hz]
  conv_lhs => rw [hv]
  simp only [World.pathV, A.vec_sub, A.vec_mulVec]

/-! ## Active strokes

Evaluation of the masked solve on a lane where projector,
determinant and restricted beta assumptions hold.
-/

variable {s : Score w J} {i : Slot J}

theorem eval_offset (hw : w.OK) (hx : x.1 ∈ w.W) (ht : t ∈ w.U) (m) :
    let H := vecMulVec (intervalIntegral w.start t (w.pathV x (u.n m))) (w.pathV x u.k t)
    let M := traj u.F.1 t
    traj (u.offset m).1 t = M * H ∧
      traj (u.offset m).2 t = traj u.F.2 t * H +
        vecMulVec (M *ᵥ w.pathV x (u.n m) t) (w.pathV x u.k t) := by
  simp [World.pathM, World.pathV, offset, N,
    hw.prim_vec _ (show (t, x) ∈ w.S from ⟨ht, hx, trivial⟩)]

theorem eval_via (u : SingleAngleGeometry w) (m S) :
    traj (u.via m S) t = traj S t +
      DifferentialLayer.odot ((u.stroke m x).N t) (traj u.F.1 t *ᵥ w.pathV x (u.echo S) t) := by
  simp [World.pathM, World.pathV, via, N, DifferentialLayer.odot, Stroke.N, stroke]

namespace Station
variable (h : u.Station s i) (hx : x.1 ∈ w.W)
include h hx

theorem k_const (ht : t ∈ w.U) :
    w.pathV x u.k t = w.pathV x u.k w.start := by
  conv_lhs => rw [← h.fixed]
  exact h.ok.world.initial_vec u.k ⟨ht, hx, trivial⟩

variable (ha : s.Active i x) (m : DifferentialLayer.Vec w.Sym)
include ha

private theorem cof_eq (ht : t ∈ w.U) :
    A.mat (w.here (t, x)) u.cof = (traj u.F.1 t)⁻¹ᵀ := by
  rw [cof, A.mat_transpose, A.mat_adjugate, inv_of_det_one ((h.here hx ha).det _ ht)]

theorem K_eq (ht : t ∈ w.U) : w.pathV x u.K t = (u.stroke m x).K t := by
  have k : A.vec (w.here (t, x)) u.k = (u.stroke m x).k := h.k_const hx ht
  rw [World.pathV, K, A.vec_mulVec, k, h.cof_eq hx ha ht]
  rfl

theorem L_eq (ht : t ∈ w.U) : traj u.L t = (u.stroke m x).L t := by
  have p : A.mat (w.here (t, x)) u.P = _ := (h.here hx ha).proj _ ht
  rw [World.pathM, L, A.mat_mul, A.mat_mul, A.mat_transpose, h.cof_eq hx ha ht,
    transpose_transpose, p, h.K_eq hx ha m ht]
  rfl

omit h hx ha in
theorem B_eq : traj (DifferentialLayer.beta u.F) t = (u.stroke m x).B (traj u.F.2) t :=
  w.path_beta ..

variable {a v : 𝓡 → AsymptoticVector3}

private theorem equation (hv : RegularOn v w.U) :
    (u.stroke m x).Tangent w.U w.start (traj u.F.2) a v ↔
    ∀ t ∈ w.U,
      v t = traj u.L t *ᵥ a t - traj u.drift t *ᵥ intervalIntegral w.start t v := by
  have hw := h.ok.world
  have active := h.here hx ha
  rw [Stroke.tangent_iff (s := u.stroke m x) (small := traj u.small)
    hw.ord hw.start active.det hv ?_]
  · refine forall₂_congr fun t ht => ?_
    rw [← h.L_eq hx ha m ht, mulVec_sub, mulVec_mulVec, drift]
    simp only [World.pathM, A.mat_mul]
  intro t ht p q hp hq
  rw [← B_eq m]
  apply active.small _ ht
  · rw [h.k_const hx ht]; exact hp
  · rw [h.k_const hx ht]; exact hq

private theorem solved (p : (u.stroke m x).Tangent w.U w.start (traj u.F.2) a v) :
    EqOn v (u.pathSolve x a) w.U :=
  Fundamental.uniqueness h.ok.world hx h.settles p.reg ((h.equation hx ha m p.reg).mp p)

theorem solver :
    (u.stroke m x).Solver w.U w.start (traj u.F.2) (u.pathSolve x) where
  solves hr := (h.equation hx ha m (Fundamental.regular h.ok.world hx hr)).mpr
    fun _ => Fundamental.solve h.ok.world hx h.settles hr
  uniq hv hw := (h.solved hx ha m hv).trans (h.solved hx ha m hw).symm

theorem tangent_eval (g) :
    (u.stroke m x).Tangent w.U w.start (traj u.F.2) (w.pathV x g) (w.pathV x (u.tangent g)) := by
  have hw := h.ok.world
  have e := Fundamental.path_tangent (u := u) hw hx (g := g) (fun _ _ => rfl)
  refine (h.equation hx ha m (hw.pathV hx _)).mpr fun t ht => ?_
  rw [e ht, intervalIntegral_congr (e.mono (hw.ord.uIcc_subset hw.start ht))]
  exact Fundamental.solve hw hx h.settles (hw.pathV hx _) ht

theorem strokeFacts : u.StrokeFacts m x where
  good :=
    have hw := h.ok.world
    have n := h.tangent_eval hx ha m (u.d ∘ m)
    ⟨hw.unique, hw.ord, hw.pathM hx _, (h.here hx ha).det, n.reg, n.tan⟩
  solver := h.solver hx ha m
  n := h.tangent_eval hx ha m _
  v := h.tangent_eval hx ha m _
  change t ht := by
    obtain ⟨a, b⟩ := eval_offset (u := u) h.ok.world hx ht m
    rw [a, b, h.k_const hx ht]
    simp [Stroke.child, Stroke.rate, Stroke.H, Stroke.l, Stroke.N, stroke, Matrix.mul_add,
      add_assoc]
  via S t ht := by
    have hw := h.ok.world
    rw [eval_via, Stroke.via]
    have eq : EqOn (w.pathV x (u.echo S))
        (u.pathSolve x ((u.stroke m x).feed w.start (traj S))) w.U := by
      apply Fundamental.path_tangent hw hx
      intro z hz
      rw [hw.path_prim hx hz]
      refine intervalIntegral_congr fun t ht => ?_
      have K : A.vec (w.here (t, x)) u.K = (u.stroke m x).K t :=
        h.K_eq hx ha m (hw.ord.uIcc_subset hw.start hz ht)
      rw [World.pathV, A.vec_mulVec, A.vec_mulVec, A.mat_transpose, K]
      rfl
    rw [eq ht]
    rfl

end Station

/-- A lane with no ticking launch. No assumptions on
settling or geometry needed. -/
theorem quiet (u : SingleAngleGeometry w) (m) (hw : w.OK) (hx : x.1 ∈ w.W)
    (hm : ∀ z ∈ w.U, w.pathV x (u.d ∘ m) z = 0) : u.Quiet m x := by
  let r := u.d ∘ m
  have hn z (hz : z ∈ w.U) : w.pathV x (u.n m) z = 0 := by
    have e : EqOn (w.pathV x r) 0 w.U := hm
    exact (Fundamental.path_tangent (u := u) hw hx e hz).trans (by simp [pathSolve])
  refine ⟨hn, ?_, ?_⟩
  · intro t ht
    have en : EqOn (w.pathV x (u.n m)) (fun _ => 0) w.U := hn
    obtain ⟨a, b⟩ := eval_offset (u := u) hw hx ht m
    rw [a, b, en ht, intervalIntegral_congr (en.mono (hw.ord.uIcc_subset hw.start ht))]
    simp
  · intro S t ht
    have : (u.stroke m x).n t = 0 := hn t ht
    simp [eval_via, Stroke.N, this, DifferentialLayer.odot]

end SingleAngleGeometry
end

namespace SingleAngleGeometry
open Matrix
variable {u : SingleAngleGeometry w}

/-! ## Convergence of the retarded solver and price of tangential inversion -/

open Filter Topology

variable {g : LayerSplice.Stock w.Sym} {x : w.Sym} {t r : ℝ}

theorem relax (hg : (Stock.OK g)) {a b d e : ℤ} (hx : (g.test a b).B x r)
    (h : e ≤ b ∧ d + e ≤ a + b) : (g.test d e).B x r :=
  hg.weaken hx h.1 h.2

theorem charge (hg : (Stock.OK g)) {y : w.Sym} {a b c d e f : ℤ}
    (hx : (g.test a b).B x r) (hy : (g.test c d).B y t)
    (h : f ≤ b + d ∧ e + f ≤ a + b + c + d) :
    (g.test e f).B (x * y) (r + t) :=
  relax hg (hg.mul hx hy) (by omega)

theorem cof_fee (hg : (Stock.OK g)) (hf : (g.columns 0).B u.F.1 t) (i j) :
    (g.test (-1 - LayerSplice.tilt j) 0).B (u.cof i j) (2 * t) := by
  have := LayerSplice.tilt_sum j
  rw [cof, transpose_apply, adjugate_entry, two_mul]
  exact Gauge.B.sub (charge hg (hf ..) (hf ..) (by omega))
    (charge hg (hf ..) (hf ..) (by omega))

theorem dot {a b : DifferentialLayer.Vec w.Sym} {d e} (h : ∀ i, (g.test d e).B (a i * b i) r) :
    (g.test d e).B (a ⬝ᵥ b) r :=
  Gauge.sum_bound _ fun i _ => h i

theorem L_fee (hg : (Stock.OK g)) (hf : (g.columns 0).B u.F.1 t)
    (hp : (g.test 0 0).mat3.B u.P t) (i j) :
    (g.test (-2 - LayerSplice.tilt i - LayerSplice.tilt j) 0).B (u.L i j) (5 * t) := by
  have f := cof_fee hg hf
  have b k : (g.test (-1 - LayerSplice.tilt i) 0).B ((u.cofᵀ * u.P) i k) (2 * t + t) :=
    dot fun l => charge hg (f l i) (hp l k) (by omega)
  rw [show 5 * t = 2 * t + t + 2 * t by tiny_linarith]
  exact dot fun k => charge hg (b k) (f k j) (by omega)

theorem instant_fee (hg : (Stock.OK g)) (hf : (g.columns 0).B u.F.1 t)
    (hp : (g.test 0 0).mat3.B u.P t) {m} (hm : g.m.B m r) :
    g.v.B (u.L *ᵥ m) (r + 5 * t) := by
  rw [add_comm]
  exact fun i => dot fun j =>
    charge hg (L_fee hg hf hp i j) (hm j) (by omega)

namespace Fine
variable (h : u.Fine g t)
include h

theorem drift (i j) :
    (g.test (LayerSplice.tilt j - LayerSplice.tilt i) 0).B (u.drift i j) (-5 * t) := by
  rw [show -5 * t = 5 * t + -10 * t by tiny_linarith]
  exact dot fun k => charge h.stock (L_fee h.stock h.F h.P i k) (h.small k j) (by omega)

theorem spend {v} (hv : g.v.B v r) : g.v.B (u.drift *ᵥ v) (r - 5 * t) := by
  rw [show r - 5 * t = -5 * t + r by tiny_linarith]
  exact fun i => dot fun j =>
    charge h.stock (h.drift i j) (hv j) (by omega)

theorem prim_v {v} (hv : g.v.B v r) : g.v.B (A.prim ∘ v) (r + t) :=
  fun i => h.prim _ _ (by have := LayerSplice.tilt_range i; omega) (hv i)

/-- Charge an extra three tilt units on the unknown fundamental
matrix itself. This puts every entry in range of the primitive with
a single gauge suitable for both iterations. -/
private def gauge (g : LayerSplice.Stock w.Sym) : Gauge (DifferentialLayer.Mat3 w.Sym) :=
  Gauge.pi fun i => Gauge.pi fun j => g.test (3 + LayerSplice.tilt j - LayerSplice.tilt i) 0

private theorem land {f : DifferentialLayer.Mat3 w.Sym → DifferentialLayer.Mat3 w.Sym}
    (sub : ∀ X Y, f (X - Y) = f X - f Y)
    (fee : (gauge g).Cost (gauge g) f (-5 * t)) : Land f := by
  obtain ⟨p, b⟩ := h.stock.compare 0 0 3 0
  have cost : (gauge g).B (advance f 0) p := by
    have z : f 0 = 0 := by simpa using sub 0 0
    simp only [advance, z]
    intro i j
    simp only [Matrix.add_apply, map_apply, Matrix.zero_apply, map_zero, add_zero, one_apply]
    split
    · next e =>
        subst j
        simpa only [add_sub_cancel_right, id_eq, zero_add] using b h.stock.one
    · exact Gauge.zero _
  have lip {X Y s} (e : (gauge g).B (X - Y) s) :
      (gauge g).B (advance f X - advance f Y) (s - t) := by
    intro i j
    rw [advance, advance, add_sub_add_left_eq_sub, Matrix.sub_apply, map_apply, map_apply,
      ← map_sub, ← Matrix.sub_apply, ← sub]
    exact (h.prim _ _ (by have := LayerSplice.tilt_range i; have := LayerSplice.tilt_range j; omega)
      (fee e i j)).mono (by tiny_linarith [h.pos])
  have pay : (gauge g).Pay := .pi fun _ => .pi fun _ => h.stock.pay_test ..
  let : CompleteSpace (DifferentialLayer.Mat3 w.Sym) := inferInstanceAs
    (CompleteSpace (DifferentialLayer.Vec (DifferentialLayer.Vec w.Sym)))
  exact ((Gauge.Picard.ball pay h.pos cost fun _ _ => lip).converges rfl).2.2

theorem settles : u.Settles where
  first := by
    refine h.land (fun X Y => by rw [mul_sub, neg_sub_neg, neg_sub]) ?_
    intro X s e i j
    rw [add_comm s]
    apply Gauge.B.neg
    exact dot fun k => charge h.stock (h.drift i k) (e k j) (by omega)
  second := h.land (fun _ _ => sub_mul ..) fun _ _ e i j =>
    dot fun k => charge h.stock (e i k) (h.drift k j) (by omega)

/-- For the price, run Picard directly on the tangent equation in the
vector gauge; identification with the formula follows by uniqueness.
So we don't depend on comparison prices in the matrix gauge. -/
theorem fee (hw : w.OK) {m} (hm : g.m.B m r) :
    g.v.B (u.tangent m) (r + 5 * t) := by
  let f := fun v => u.L *ᵥ m - u.drift *ᵥ (A.prim ∘ v)
  have base : g.v.B (f 0) (r + 5 * t) := by
    simpa [f] using instant_fee h.stock h.F h.P hm
  have lip {x y s} (e : g.v.B (x - y) s) : g.v.B (f x - f y) (s - t) := by
    unfold f
    rw [sub_sub_sub_cancel_left, ← mulVec_sub, ← map_comp_sub]
    exact (h.spend (h.prim_v e.symm)).mono (by tiny_linarith [h.pos])
  obtain ⟨b, eq, -⟩ := (Gauge.Picard.ball h.stock.pay_v h.pos base fun _ _ => lip).converges rfl
  rw [← h.settles.resolves hw eq.symm]
  exact b

end Fine

private theorem rapid : Land (fun _ : DifferentialLayer.Mat3 w.Sym => 0) := by
  unfold Land fund
  let f : DifferentialLayer.Mat3 w.Sym → DifferentialLayer.Mat3 w.Sym :=
    advance (fun _ : DifferentialLayer.Mat3 w.Sym => 0)
  have e : Tendsto (fun n => f^[n] 0) atTop (𝓝 (f 0)) :=
    (tendsto_add_atTop_iff_nat 1).mp (by
      simp only [Function.iterate_succ_apply']
      exact tendsto_const_nhds)
  exact tendsto_nhds_limUnder ⟨_, e⟩

theorem settles_zero (h : u.small = 0) : u.Settles := by
  constructor <;> simpa only [drift, h, mul_zero, zero_mul, neg_zero] using rapid

theorem Mild.settles (hm : u.Mild g t) : u.Settles := by
  rcases hm with h | ⟨_, _, _, h, -⟩
  · exact settles_zero h
  · exact h.settles

theorem instant (h : u.small = 0) (m) : u.tangent m = u.L *ᵥ m := by
  simp [tangent, drift, h]

theorem Mild.tangent (h : u.Mild g t) (hw : w.OK) (hg : (Stock.OK g))
    (nn : 0 ≤ t) (hf : (g.columns 0).B u.F.1 t)
    (hp : (g.test 0 0).mat3.B u.P t) {m} (hm : g.m.B m r) :
    g.v.B (u.tangent m) (r + 7 * t) := by
  rcases h with z | ⟨_, _, le, h, a, b⟩
  · rw [instant z]
    exact (instant_fee hg hf hp hm).mono (by tiny_linarith [nn])
  · exact (b (h.fee hw (a hm))).mono (by tiny_linarith [le])

end SingleAngleGeometry
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes

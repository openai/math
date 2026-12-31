module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityScri
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import Mathlib.Analysis.Calculus.DerivativeTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicRaychaudhuri
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTSecond
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityArrival

/-!
# Causal second variation

A variant of [V] R2.6. Main theorem
`Variation.noTrap`: in vacuum, no weak trapping if there's a suitable supporting
leaf of the causal future of each nonempty compact set.

* `Trial.transfer`: second variation along a null geodesic, in a chart.
* `build_trial`: flow construction of appropriate variations.
* `obstruction`: strict expansion and comparison at the endpoint.
* `Front`, `seed`, `front_chart`: a convenient condition for piecing the
  argument together along a possibly long geodesic.
* `not_lt`, `terminal`: properties of the point of support.
* `exists_spine`, `Spine.scale`, `Spine.spread`: take a connecting null geodesic,
  check incidence at the support, propagate the invariant.

Here and in comments, "leaf" refers informally to a level set of `Support.f`;
no global foliation or the like is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

noncomputable section

open Set Filter Topology Function
open scoped Accelerate

/-- Expanding support of the future of K. At some point q outside K but reachable
from K, a local minimum over the reachable set of a scalar with past null gradient
and strictly negative Hessian on spacelike directions tangent to the level set. -/
public structure Support (S : ST) (K : Set S) where
  q : S
  reachable : q ∈ S.J K
  outside : q ∉ K
  f : S → ℝ
  func : S.FuncAt 2 f q
  minimal : ∀ᶠ p in 𝓝[S.pts] q, p ∈ S.J K → f q ≤ f p
  n : X 4
  light : S.Lightlike q n
  df : ∀ v, S.deriv f q v = -(S.g q).bil n v
  expands : ∀ v, S.deriv f q v = 0 → 0 < (S.g q).bil v v →
    (S.hess f q).bil v v < 0

namespace Variation
open scoped TensRing

open Mat Coord

def Orth (g : Mat 4) (k : X 4) (A : Mat 4 2) : Prop :=
  ∀ w, g.bil k (A.mv w) = 0

/-- The condition to propagate along a null ray: a patch with orthonormal
coordinate tangents, whose expansion is nonpositive if the ray is normal to it. -/
structure Pinched (g : Mat 4) (k : X 4) (A : Mat 4 2) (B : Mat 2) : Prop where
  gram : g.pull A = one 2
  trace : Orth g k A → (one 2).trace B ≤ 0

/-- In a coordinate chart, `Pinched` for the patch `x` at parameter zero. -/
def PinchedHere (g : X 4 → Mat 4) (k : X 4) (x : X 2 → X 4) : Prop :=
  Pinched (g (x 0)) k (jac x 0) (second x g 0 k)

lemma trace2 (T : Mat 2) : (one 2).trace T = T 0 0 + T 1 1 := by
  simp [Mat.trace, Fin.sum_univ_two, Mat.one_apply]

lemma skew {x : X 4} {G} (m : MetricAt 2 G x) (v w) :
    (G x).bil v ((curvOp G x v w).mv w) =
      -(G x).bil ((curvOp G x v w).mv v) w := by
  rw [m.isMetric.symm.bil _ w, bil_eq_dot, ← mm_mv, bil_eq_dot, ← mm_mv, curvOp_riem]
  unfold dotProduct mv bil
  tens_ring [riem_skew_left m]

lemma Orth.screen {g : Mat 4} {k A} (o : Orth g k A)
    (m : g.IsMetric) (n : k ≠ 0) (z : g.bil k k = 0)
    (gram : g.pull A = one 2) : Screen g k A (one 2) := by
  refine ⟨m, n, z, ?_, gram, IsMetric.one⟩
  rw [mm_mv]
  ext i
  change A.tp i ⬝ᵥ _ = 0
  have col : A.mv (axis (X 2) i) = A.tp i := funext (mv_axis_apply A i)
  rw [← bil_eq_dot, m.symm.bil, ← col, o]

lemma second_diag (g : X 4 → Mat 4) (x : X 2 → X 4) (k) (i) :
    second x g 0 k i i =
      -(g (x 0)).bil k (D g x (axis _ i) (pd i x) 0) := by
  unfold second D
  congr 2
  ext a
  rw [Pi.add_apply, conn_mv]
  rfl

/-!
## Second variation identity

Locally in spacetime, write `v = ∂t x` along the trial curves. For a constant
direction derivative ∂ in variation space, write

    Y = ∂ x,    W = D v = D_t Y,    A = D Y.

Here D is pullback covariant differentiation in that direction. The trials
are null so:

    0 = ∂ g(v,v)/2  = g(v,W)
    0 = ∂²g(v,v)/2 = g(W,W) + g(v,D W).

On the central ray, `D_t v = W = 0`; hence

    0 = g(v, D_t A − R(v,Y)Y) = ∂t g(v,A) + g(R(v,Y)v,Y).

Thus the endpoint quantity `−g(v,A)`, i.e. normal second form when orthogonal,
evolves by `g(R(v,Y)v,Y)`.
-/

section Local

variable {g : X 4 → Mat 4} {x v : ℝ → X 2 → X 4} {t : ℝ} {a : X 2}

lemma slice {j : ℕ∞} (h : CAt j (uncurry x) (t, a)) : CAt j (x t) a :=
  h.comp (f := fun b => (t, b)) a (contDiffAt_const.prodMk contDiffAt_id)

structure Regular (g : X 4 → Mat 4) (x v : ℝ → X 2 → X 4) (t : ℝ) (a : X 2) : Prop where
  met : MetricAt 2 g (x t a)
  pos : CAt 2 (uncurry x) (t, a)
  vel : CAt 2 (uncurry v) (t, a)
  eqn : ∀ᶠ p in 𝓝 (t, a), HasDerivAt (fun t => x t p.2) (v p.1 p.2) p.1
  speed : ∀ᶠ p in 𝓝 (t, a), (g (x p.1 p.2)).bil (v p.1 p.2) (v p.1 p.2) = 0

namespace Regular

variable (h : Regular g x v t a) (w : X 2)

local notation "Y" => (fun t a => fderiv ℝ (x t) a w)
local notation "W" => (fun t => D g (x t) w (v t))

include h

lemma near : ∀ᶠ p : ℝ × X 2 in 𝓝 (t, a), Regular g x v p.1 p.2 := by
  have m := h.pos.continuousAt.eventually (h.met.ev_nat (n := 2))
  filter_upwards [m, h.pos.ev_nat (n := 2), h.vel.ev_nat (n := 2),
    h.eqn.eventually_nhds, h.speed.eventually_nhds] with _ a b c d e
  exact ⟨a, b, c, d, e⟩

lemma met1 : MetricAt 1 g (x t a) := h.met.lower (by decide)

lemma pos1 : CAt 1 (uncurry x) (t, a) := h.pos.lower (by decide)

lemma vel1 : CAt 1 (uncurry v) (t, a) := h.vel.lower (by decide)

omit h in
lemma partial_c (hx : CAt 2 (uncurry x) (t, a)) : CAt 1 (uncurry Y) (t, a) := by
  have c : CAt 2 (uncurry fun p : ℝ × X 2 => x p.1) ((t, a), a) :=
    hx.comp (f := fun p => (p.1.1, p.2)) ((t, a), a) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (c.fderiv (x₀ := (t, a)) contDiffAt_snd le_rfl).clm_apply contDiffAt_const

lemma cW : CAt 1 (uncurry W) (t, a) := by
  have c := (conn_reg (k := 1) h.met _).chain
    (f := fun p => (uncurry x p, uncurry Y p)) (h.pos1.prodMk (partial_c w h.pos))
  exact (partial_c w h.vel).add (c.mv h.vel1)

lemma covY : CovAt g (x t a) (v t a) (fun t => Y t a) (W t a) univ t :=
  covAt_variation h.met1 h.pos1 h.vel1 h.eqn w

lemma covA : CovAt g (x t a) (v t a) (fun t => D g (x t) w (Y t) a)
    (D g (x t) w (W t) a + (curvOp g (x t a) (v t a) (Y t a)).mv (Y t a)) univ t :=
  covAt_D h.met h.pos1 h.vel1 (partial_c w h.pos) (h.cW w) h.eqn
    (h.near.mono fun _ hp => hp.covY w) w

lemma d_pair {r : X 2 → X 4} (c : CAt 1 r a)
    (z : ∀ᶠ b in 𝓝 a, (g (x t b)).bil (v t b) (r b) = 0) :
    (g (x t a)).bil (W t a) (r a) + (g (x t a)).bil (v t a) (D g (x t) w r a) = 0 := by
  rw [← D_bil (slice h.pos1).diff1 (slice h.vel1).diff1 c.diff1 h.met1 w,
    EventuallyEq.fderiv_eq z]
  simp

lemma first : (g (x t a)).bil (v t a) (W t a) = 0 := by
  have f := h.d_pair w (slice h.vel1)
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.speed)
  rwa [h.met.isMetric.symm.bil, add_self_eq_zero] at f

lemma second (z : W t a = 0) :
    (g (x t a)).bil (v t a) (D g (x t) w (W t) a) = 0 := by
  have f := h.d_pair w (slice (h.cW w))
    (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.near).mono fun _ k => k.first w)
  rwa [z, bil_zero_left, zero_add] at f

end Regular

local notation "z" => (fun t => x t 0)
local notation "k" => (fun t => v t 0)

/-- Two-parameter family of null curves near a vacuum null ray; first variation fields
parallel on that ray. -/
structure Trial (g : X 4 → Mat 4) (x v : ℝ → X 2 → X 4) (I : Set ℝ) : Prop where
  interval : OrdConnected I
  geo : Geodesic g (fun t => x t 0) (fun t => v t 0) I
  ne : ∀ t ∈ I, v t 0 ≠ 0
  reg : ∀ t ∈ I, Regular g x v t 0
  flat : ∀ t ∈ I, ∀ w, D g (x t) w (v t) 0 = 0
  ric0 : ∀ t ∈ I, (ric g (x t 0)).bil (v t 0) (v t 0) = 0

namespace Trial

variable {I : Set ℝ} (h : Trial g x v I)
include h

/-- Evolution of the diagonal second form entry along the central ray. -/
lemma diag (ht : t ∈ I) (i) :
    HasDerivWithinAt (fun t => second (x t) g 0 (k t) i i)
      ((g (z t)).bil ((curvOp g (z t) (k t) (pd i (x t) 0)).mv (k t)) (pd i (x t) 0)) I t := by
  have r := h.reg t ht
  have d := (h.geo.parallel t ht).bil (q := z) ((r.covA (axis _ i)).mono (subset_univ I))
    r.met1 (h.geo.deriv t ht)
  rw [bil_zero_left, bil_add_right, r.second _ (h.flat t ht _), zero_add, zero_add,
    skew r.met] at d
  simp only [second_diag]
  simpa only [neg_neg] using! d.neg

lemma parallel (w) : Parallel g z k (fun t => (jac (x t) 0).mv w) I := by
  simp only [jac_mv]
  intro t ht
  have d := (h.reg t ht).covY w
  simp only [h.flat t ht] at d
  exact d.mono (subset_univ I)

lemma bil {y w s} (py : Parallel g z k y I) (pw : Parallel g z k w I)
    (hs : s ∈ I) (ht : t ∈ I) :
    (g (z t)).bil (y t) (w t) = (g (z s)).bil (y s) (w s) :=
  py.bil pw (fun _ ht => (h.reg _ ht).met1) h.geo.deriv h.interval hs ht

/-- Conservation of the pinching condition. The two parallel variation fields
preserve orthonormality; and if the patches are normal to the ray, we control
the trace since the sum of the two `diag` RHSs is minus Ricci. -/
lemma transfer {l r} (hl : l ∈ I) (hr : r ∈ I) (start : PinchedHere g (k l) (x l)) :
    PinchedHere g (k r) (x r) := by
  have gram {t} (ht : t ∈ I) : (g (z t)).pull (jac (x t) 0) = one 2 := by
    rw [← start.gram]
    refine ext_bil fun i j => ?_
    rw [pull_bil, pull_bil]
    have e := h.bil (h.parallel i) (h.parallel j) hl ht
    exact e
  refine ⟨gram hr, fun end_ => ?_⟩
  have orth {t} (ht : t ∈ I) : Orth (g (z t)) (k t) (jac (x t) 0) :=
    fun w => (h.bil h.geo.parallel (h.parallel w) hr ht).trans (end_ w)
  let B t := second (x t) g 0 (k t)
  suffices e : (one 2).trace (B r) = (one 2).trace (B l) from
    e.le.trans (start.trace (orth hl))
  apply PathInt.const (fun t => (one 2).trace (B t)) h.interval hl hr
  intro t ht
  have m := h.reg t ht
  have screen := (orth ht).screen m.met.isMetric (h.ne t ht)
    m.speed.self_of_nhds (gram ht)
  have c := screen.trace_curv m.met
  simp only [trace2, h.ric0 t ht, neg_zero] at c
  simp only [trace2]
  exact ((h.diag ht 0).fun_add (h.diag ht 1)).congr_deriv c

end Trial
end Local

/-!
## Constructing the null trials

We flow by `speed`: at fixed time we extend the central velocity k as a null
vector field with zero covariant derivative at the center. First extend
to an affine field with zero covariant derivative there. Its squared norm
already vanishes to first order by metric compatibility; now project onto
the null cone without changing the first jet.

`project` sends m to `m − q a L`. Here q is the metric-square of m and L is
its Euclidean-direction gradient (up to factor 2) in vector space at fixed
base point. Thus `p = g(m,L)` is strictly positive. We choose a smooth a
solving `1 − 2pa + Nq a² = 0` where `N = g(L,L)`.
-/

def root (p q N : ℝ) := (p + √(p^2 - N*q))⁻¹

lemma quadratic {p q N : ℝ} (h : 0 < p) (d : 0 < p^2 - N*q) :
    q - q * root p q N * p -
      (q * root p q N * (p - q * root p q N * N)) = 0 := by
  let r := √(p^2 - N*q)
  set a := root p q N
  have sq : r^2 = p^2 - N*q := Real.sq_sqrt d.le
  have ar : a * (p+r) = 1 := inv_mul_cancel₀ (add_pos_of_pos_of_nonneg h (Real.sqrt_nonneg _)).ne'
  linear_combination q * a^2 * sq + q * (a * (p-r) - 1) * ar

def correction (g : Mat 4) (v : X 4) : X 4 :=
  let l := g.mv v
  root (g.bil v l) (g.bil v v) (g.bil l l) • l

def project (g : Mat 4) (v : X 4) : X 4 :=
  v - g.bil v v • correction g v

lemma sq_project {g : Mat 4} {v : X 4} (s : g.Symm)
    (h : 0 < g.bil v (g.mv v))
    (d : 0 < g.bil v (g.mv v) ^ 2 - g.bil (g.mv v) (g.mv v) * g.bil v v) :
    g.bil (project g v) (project g v) = 0 := by
  dsimp [project, correction]
  rw [smul_smul, bil_sub_left, bil_smul_left, bil_sub_right, bil_smul_right,
    bil_sub_right, bil_smul_right, s.bil (g.mv v) v]
  exact quadratic h d

lemma correction_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x m : E → X 4} {g : X 4 → Mat 4} {a : E}
    (hg : MetricAt 2 g (x a)) (hx : CAt 2 x a) (hm : CAt 2 m a)
    (ne : m a ≠ 0) (null : (g (x a)).bil (m a) (m a) = 0) :
    CAt 2 (fun b => correction (g (x b)) (m b)) a ∧
      (∀ᶠ b in 𝓝 a, let v := project (g (x b)) (m b); (g (x b)).bil v v = 0) := by
  have pos : 0 < (g (x a)).bil (m a) ((g (x a)).mv (m a)) := by
    rw [hg.isMetric.symm.bil, bil_eq_dot]
    refine (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' (fun e => ne ?_)
    apply mv_injective hg.isMetric.det
    rw [mv_zero]
    exact dotProduct_self_eq_zero.mp e
  have g' := hg.reg.chain hx
  have l := g'.mv hm
  have p := g'.bil hm l
  let d (b : E) :=
    let h := g (x b)
    let v := h.mv (m b)
    h.bil (m b) v ^ 2 - h.bil v v * h.bil (m b) (m b)
  have disc : 0 < d a := by simp [d, null, sq_pos_of_pos pos]
  have d' : CAt 2 d a := (p.pow 2).sub ((g'.bil l l).mul (g'.bil hm hm))
  refine ⟨((p.add (d'.sqrt disc.ne')).inv
    (add_pos_of_pos_of_nonneg pos (Real.sqrt_nonneg _)).ne').smul l, ?_⟩
  filter_upwards [hx.continuousAt.eventually hg.symm,
    p.continuousAt.eventually (lt_mem_nhds pos),
    d'.continuousAt.eventually (lt_mem_nhds disc)] with _ s p d using sq_project s p d

lemma diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {f : E → F} (h : CAt 2 f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by decide)

lemma flat_project {x m : X 2 → X 4} {g : X 4 → Mat 4} {w}
    (hg : MetricAt 2 g (x 0)) (hx : CAt 2 x 0) (hm : CAt 2 m 0)
    (ne : m 0 ≠ 0) (null : (g (x 0)).bil (m 0) (m 0) = 0)
    (flat : D g x w m 0 = 0) :
    D g x w (fun b => project (g (x b)) (m b)) 0 = 0 := by
  have q := diff ((hg.reg.chain hx).bil hm hm)
  have c := diff (correction_reg hg hx hm ne null).1
  have dq := D_bil (diff hx) (diff hm) (diff hm) (hg.lower (by decide)) w
  rw [flat, bil_zero_left, bil_zero_right, add_zero] at dq
  rw [← flat]
  unfold D project
  rw [fderiv_fun_sub (diff hm) (q.fun_smul c), fderiv_fun_smul q c]
  simp [dq, null]

-- A field of lightlike speeds to flow.

def speed (g : X 4 → Mat 4) (z k y : X 4) :=
  project (g y) (k - (conn g z k).mv (y - z))

lemma speed_flat {x : X 2 → X 4} {g : X 4 → Mat 4} {k}
    (m : MetricAt 2 g (x 0)) (hx : CAt 2 x 0)
    (ne : k ≠ 0) (null : (g (x 0)).bil k k = 0) (w) :
    D g x w (fun b => speed g (x 0) k (x b)) 0 = 0 := by
  let L := (conn g (x 0) k).clm
  let r b := k - L (x b - x 0)
  have e : r 0 = k := by simp [r]
  have c : CAt 2 r 0 :=
    contDiffAt_const.sub (L.contDiff.contDiffAt.comp _ (hx.sub contDiffAt_const))
  apply flat_project m hx c (by rwa [e]) (by rwa [e])
  have d := (L.hasFDerivAt.comp 0 ((diff hx).hasFDerivAt.sub_const (x 0))).const_sub k
  rw [D, e, conn_symm (m.lower (by decide)), show fderiv ℝ r 0 = _ from d.fderiv]
  exact neg_add_cancel _

lemma speed_reg {g : X 4 → Mat 4} {z k : ℝ → X 4} {t}
    (m : MetricAt 3 g (z t)) (cz : CAt 2 z t) (ck : CAt 2 k t)
    (ne : k t ≠ 0) (null : (g (z t)).bil (k t) (k t) = 0) :
    let f u := speed g (z u) (k u)
    CAt 2 (uncurry f) (t, z t) ∧
      ∀ᶠ p in 𝓝 (t, z t), (g p.2).bil (uncurry f p) (uncurry f p) = 0 := by
  let a := (t, z t)
  let r (p : ℝ × X 4) := k p.1 - (conn g (z p.1) (k p.1)).mv (p.2 - z p.1)
  have e : r a = k t := by simp [r, a]
  have c := (conn_reg (k := 2) m _).chain (f := fun t => (z t, k t)) (cz.prodMk ck)
  have cr : CAt 2 r a :=
    (ck.comp a contDiffAt_fst).sub (CAt.mv (c.comp a contDiffAt_fst)
      (contDiffAt_snd.sub (cz.comp a contDiffAt_fst)))
  have hg : MetricAt 2 g a.2 := m.lower (by decide)
  obtain ⟨d, n⟩ := correction_reg (x := Prod.snd) hg contDiffAt_snd cr
    (by rwa [e]) (by rw [e]; exact null)
  exact ⟨cr.sub ((CAt.bil (hg.reg.comp a contDiffAt_snd) cr cr).smul d), n⟩

lemma stream {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) {I : Set ℝ} {z : ℝ → E} (h : OrdConnected I)
    (c : ∀ t ∈ I, CAt 2 (uncurry f) (t, z t))
    (d : ∀ t ∈ I, HasDerivWithinAt z (f t (z t)) I t)
    {l : ℝ} (hl : l ∈ I) :
    ∀ t ∈ I, Ode.flow f l t (z l) = z t ∧ Ode.Flows f l t (z l) ∧
      CAt 2 (fun p : ℝ × ℝ × E => Ode.flow f p.1 p.2.1 p.2.2) (l, t, z l) := by
  have sol : Ode.Sol f z I :=
    fun t ht => ⟨Ode.regular_of_contDiffAt (c t ht) (by decide), d t ht⟩
  have s t ht := sol.mono (h.uIcc_subset hl (y := t) ht)
  intro t ht
  refine ⟨(s t ht).flow_eq, (s t ht).flows, (s t ht).flows.contDiffAt fun r hr => ?_⟩
  have hr' := h.uIcc_subset hl ht hr
  rw [(s r hr').flow_eq]
  exact c r hr'

/-- In a single chart, from a patch y through the geodesic point at time l,
construct a trial variation x along the geodesic. Null but *not* required
to be through geodesics. -/
theorem build_trial {g : X 4 → Mat 4} {z k : ℝ → X 4} {I : Set ℝ}
    (h : OrdConnected I) (op : IsOpen I) (geo : Geodesic g z k I)
    (met : ∀ t ∈ I, MetricAt 3 g (z t)) (ne : ∀ t ∈ I, k t ≠ 0)
    (null : ∀ t ∈ I, (g (z t)).bil (k t) (k t) = 0)
    (ric0 : ∀ t ∈ I, (ric g (z t)).bil (k t) (k t) = 0)
    {l} (hl : l ∈ I) {y : X 2 → X 4} (cy : CAt 2 y 0) (y0 : y 0 = z l) :
    ∃ x v, Trial g x v I ∧ x l = y ∧
      (∀ t ∈ I, x t 0 = z t) ∧ (∀ t ∈ I, v t 0 = k t) := by
  let f t := speed g (z t) (k t)
  -- Smoothness of the central geodesic, by smooth dependence for the spray flow.
  have ck t (ht : t ∈ I) : CAt 2 (fun u => (z u, k u)) t := by
    have spray' := stream (fun _ => spray g) h
      (fun u hu => (spray_reg (met u hu)).comp _ contDiffAt_snd) (geodesic_iff.mp geo) hl
    apply ((spray' t ht).2.2.comp t (contDiffAt_const.prodMk
      (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds ht] with u hu using (spray' u hu).1.symm
  have reg t ht := speed_reg (met t ht) (ck t ht).fst (ck t ht).snd (ne t ht) (null t ht)
  have along t (ht : t ∈ I) : f t (z t) = k t := by simp [f, speed, project, null t ht]
  -- The new flow runs along the whole central geodesic.
  have s := stream f h (fun t ht => (reg t ht).1)
    (fun t ht => by rw [along t ht]; exact geo.deriv t ht) hl
  rw [← y0] at s
  -- Flow the initial patch y.
  let x t a := Ode.flow f l t (y a)
  let v t a := f t (x t a)
  have x0 t ht : x t 0 = z t := (s t ht).1
  have v0 t (ht : t ∈ I) : v t 0 = k t := (congrArg _ (x0 t ht)).trans (along t ht)
  have init t : CAt 2 (fun p : ℝ × X 2 => (l, p.1, y p.2)) (t, 0) :=
    contDiffAt_const.prodMk (contDiffAt_fst.prodMk (cy.comp (t, 0) contDiffAt_snd))
  have r t (ht : t ∈ I) : Regular g x v t 0 := by
    have cx : CAt 2 (uncurry x) (t, 0) :=
      (s t ht).2.2.comp (f := fun p => (l, p.1, y p.2)) (t, 0) (init t)
    obtain ⟨cf, n⟩ := reg t ht
    change CAt 2 (uncurry f) _ at cf
    rw [← x0 t ht] at cf n
    refine ⟨by rw [x0 t ht]; exact (met t ht).lower (by decide), cx,
      cf.comp (f := fun p => (p.1, uncurry x p)) (t, 0) (contDiffAt_fst.prodMk cx), ?_, ?_⟩
    · exact ((init t).continuousAt.eventually (s t ht).2.1.eventually).mono fun _ h => h.hasDerivAt
    · exact (continuous_fst.continuousAt.prodMk_nhds cx.continuousAt).eventually n
  refine ⟨x, v, ⟨h, geo.congr (fun t ht => (x0 t ht).symm) (fun t ht => (v0 t ht).symm),
    fun t ht => by rw [v0 t ht]; exact ne t ht, r, ?_, fun t ht => ?_⟩,
    funext fun _ => Ode.flow_self, x0, v0⟩
  · intro t ht w
    change D g (x t) w (fun b => speed g (z t) (k t) (x t b)) 0 = 0
    rw [← x0 t ht]
    exact speed_flat (r t ht).met (slice (r t ht).pos) (ne t ht)
      (by rw [x0 t ht]; exact null t ht) w
  · rw [x0 t ht, v0 t ht]
    exact ric0 t ht

/-!
## Terminal obstruction (in a chart)

At the final point of the ray we will have a local minimum of the support
function f on a pinched patch. Its conormal df is the negative metric dual
of a positive multiple of the ray tangent. First-order minimality makes the
patch orthogonal to the ray. Second-order minimality along each coordinate
line gives:

    0 ≤ Hess f(Y,Y) + df(A).

Here Y is the patch tangent vector and A the covariant acceleration. By
strict negativity of the first term, the second term must be strictly
positive, forcing strict expansion. See `obstruction`.
-/

lemma second_nonneg {f f' : ℝ → ℝ} {a : ℝ} (m : IsLocalMin f 0)
    (d : ∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) (dd : HasDerivAt f' a 0) :
    0 ≤ a := by
  have e : deriv f =ᶠ[𝓝 0] f' := d.mono fun _ h => h.deriv
  rw [← dd.deriv, ← e.deriv_eq]
  by_contra! neg
  have max := isLocalMax_of_deriv_deriv_neg neg m.deriv_eq_zero d.self_of_nhds.continuousAt
  have flat : f =ᶠ[𝓝 0] fun _ => f 0 := (max.and m).mono fun _ ⟨u, v⟩ => le_antisymm u v
  rw [flat.deriv.deriv_eq] at neg
  simp at neg

section End

variable {x : X 2 → X 4} {f : X 4 → ℝ}
  (hx : CAt 2 x 0) (hf : CAt 2 f (x 0))
  (m : IsLocalMin (f ∘ x) 0)
include hx hf m

lemma hess_min (g : X 4 → Mat 4) (i) :
    0 ≤ (hess g f (x 0)).bil (pd i x 0) (pd i x 0)
      + fderiv ℝ f (x 0) (D g x (axis _ i) (pd i x) 0) := by
  let l (t : ℝ) := t • axis (X 2) i
  have e : l 0 = 0 := zero_smul _ _
  have dl t : HasDerivAt l (axis (X 2) i) t := by
    simpa using (hasDerivAt_id' t).smul_const (axis (X 2) i)
  rw [← e] at hx hf m ⊢
  have tl := (dl 0).continuousAt.tendsto
  have dx : ∀ᶠ t in 𝓝 0, HasDerivAt (x ∘ l) (pd i x (l t)) t :=
    (tl.eventually (hx.ev_nat (n := 2))).mono fun t h =>
      (diff h).hasFDerivAt.comp_hasDerivAt t (dl t)
  apply second_nonneg (f := f ∘ x ∘ l) (f' := fun t => fderiv ℝ f (x (l t)) (pd i x (l t)))
  · exact tl.eventually m
  · filter_upwards [dx, (hx.continuousAt.tendsto.comp tl).eventually (hf.ev_nat (n := 2))]
      with t d h using (diff h).hasFDerivAt.comp_hasDerivAt _ d
  · rw [← hasDerivWithinAt_univ]
    refine Conf.df_cov (p := x ∘ l) hf dx.self_of_nhds.hasDerivWithinAt
      (w := pd i x ∘ l) ?_
    have d := (hx.pd i le_rfl).diff1.hasFDerivAt.comp_hasDerivAt _ (dl 0)
    exact d.hasDerivWithinAt.congr_deriv (add_sub_cancel_right _ _).symm

lemma obstruction {g : X 4 → Mat 4} {k} (p : PinchedHere g k x)
    {u : ℝ} (pos : 0 < u) (df : ∀ v, fderiv ℝ f (x 0) v = -(u * (g (x 0)).bil k v))
    (expands : ∀ v, fderiv ℝ f (x 0) v = 0 → 0 < (g (x 0)).bil v v →
      (hess g f (x 0)).bil v v < 0) : False := by
  have first w : fderiv ℝ f (x 0) ((jac x 0).mv w) = 0 := by
    have z := m.fderiv_eq_zero
    rw [fderiv_comp _ (diff hf) (diff hx)] at z
    rw [jac_mv]
    exact DFunLike.congr_fun z w
  have bound := p.trace fun w => by
    have z := first w
    rwa [df, neg_eq_zero, mul_eq_zero, or_iff_right pos.ne'] at z
  have diag i : 0 < second x g 0 k i i := by
    have neg := expands _ (first (axis (X 2) i)) (by
      rw [← pull_bil, p.gram, bil_axis_axis]
      simp [Mat.one_apply])
    rw [jac_mv] at neg
    change (hess _ _ _).bil (pd i x 0) (pd i x 0) < 0 at neg
    have le := hess_min hx hf m g i
    apply pos_of_mul_pos_right _ pos.le
    rw [second_diag, mul_neg, ← df]
    exact le.trans_lt (add_lt_of_neg_left _ neg)
  rw [trace2] at bound
  exact bound.not_gt (add_pos (diag _) (diag _))

end End

/-!
## Surface patches
-/

abbrev Plane : Atlas 2 := Atlas.euclid univ
lemma plane : Plane.Good 2 := Atlas.good_euclid (by simp [Thick])
lemma euclid : Plane.IsChart 2 (Chart.euclid univ) := plane.isChart (by rfl)

section Param

variable {d : ℕ} {A : Atlas d} {b : Chart d A} (hb : A.IsChart 2 b) (h : A.Good 2)
  {x : X 2 → X d}
include hb h

lemma patch_jac {F : X 2 → A} (hf : Plane.MapAt A 2 F (0 : X 2)) (hp : F 0 ∈ b.dom)
    (rep : RepAt 2 (b.coord ∘ F) univ 0 x) :
    jac x 0 = (b.jac (F 0)).mm (Plane.diff A F (0 : X 2)) := by
  have e := (hf.of_le (by decide)).jac_chart plane h euclid hb trivial hp
    (rep.of_le (by decide))
  simpa using e

lemma patch_map (op : A.Open) (hx : CAt 2 x 0) (m : x 0 ∈ b.box) :
    Plane.MapAt A 2 (b.pt ∘ x) (0 : X 2) ∧ RepAt 2 (b.coord ∘ b.pt ∘ x) univ 0 x := by
  have v : ∀ᶠ a in 𝓝 0, x a ∈ b.box := hx.continuousAt ((hb.open_box h op).mem_nhds m)
  have e : b.coord ∘ b.pt ∘ x =ᶠ[𝓝 0] x := v.mono fun _ h => hb.right h
  exact ⟨.of_chart plane h euclid hb trivial
    ((v.mono fun _ h => hb.inv_maps h).filter_mono nhdsWithin_le_nhds)
    (.of_cAt (hx.congr_of_eventuallyEq e) (by decide)),
    ⟨e.symm.filter_mono nhdsWithin_le_nhds, hx⟩⟩

end Param

lemma param {A : Atlas 2} (h : A.Good 2) (op : A.Open) {p : A} (hp : p ∈ A.pts)
    {J : Mat 2} (det : J.det ≠ 0) :
    ∃ F : X 2 → A, F 0 = p ∧ Plane.MapAt A 2 F (0 : X 2) ∧
      Plane.diff A F (0 : X 2) = J.inv := by
  obtain ⟨b, hb, m, e, j⟩ := h.exists_chart_jac (by decide) hp det
  have box := hb.maps m
  have f0 := hb.left m
  rw [e] at box f0
  obtain ⟨f, rep⟩ := patch_map hb h op contDiffAt_id box
  have d := patch_jac hb h (F := b.pt) f (by rwa [f0]) rep
  rw [jac_id, f0, j] at d
  exact ⟨_, f0, f, (inv_eq_right_inv d.symm).symm⟩

/-- Inductive invariant along the connecting ray: a pinched patch through p,
locally contained in the causal future of K. -/
def Front (S : ST) (K : Set S) (p : S) (k : X 4) : Prop :=
  ∃ F : X 2 → S, F 0 = p ∧ Plane.MapAt S.toAtlas 2 F (0 : X 2) ∧
    Pinched (S.g p) k (Plane.diff S.toAtlas F (0 : X 2))
      (Plane.second S.toAtlas S.g F (0 : X 2) k) ∧
    (∀ᶠ a in 𝓝 0, F a ∈ S.J K)

variable {S : ST}

lemma patch_tendsto {d : ℕ} {A : Atlas d} {F : X 2 → A}
    (m : Plane.MapAt A 2 F (0 : X 2)) : Tendsto F (𝓝 0) (𝓝[A.pts] (F 0)) := by
  rw [← nhdsWithin_univ (0 : X 2)]
  exact m.tendsto

/-- Orthonormally parameterize a patch of the putative weakly trapped surface. -/
lemma seed (hs : S.Regular 1) {A : Atlas 2} {f : A → S}
    (w : S.WeaklyTrapped A f) {p} (hp : p ∈ A.pts) {k}
    (light : S.Lightlike (f p) k) : Front S (f '' A.pts) (f p) k := by
  let D := A.diff S.toAtlas f p
  let H := (S.g (f p)).pull D
  have pos : H.PosDef := w.spacelike p hp
  let L := H.chol.inv
  obtain ⟨F, e, m, d⟩ := param w.good w.open_ hp pos.det_chol_pos.ne'
  change Plane.diff A F (0 : X 2) = L at d
  have hf : A.MapAt S.toAtlas 2 f (F 0) := e.symm ▸ w.map.mapAt hp
  refine ⟨f ∘ F, congrArg f e, hf.comp m plane w.good hs.good trivial, ?_, ?_⟩
  · have le : (1 : ℕ∞) ≤ 2 := by decide
    rw [(hf.of_le le).diff_comp (m.of_le le) plane w.good hs.good trivial, e, d]
    refine ⟨by rw [pull_mm]; exact pos.pull_chol_inv, fun o => ?_⟩
    have det : L.det ≠ 0 := by simpa [L] using pos.det_chol_pos.ne'
    have orth : Orth (S.g (f p)) k D := by
      intro v
      have s := o (L.inv.mv v)
      rwa [mm_mv, mv_inv_mv det] at s
    rw [hf.second_precomp m plane w.good hs.goodMetric trivial (by rw [e]; exact orth),
      d, e, ← show H.pull L = _ from pos.pull_chol_inv, trace_pull _ _ det]
    exact w.expansion p hp _ light orth
  · have ev : ∀ᶠ a in 𝓝 0, F a ∈ A.pts :=
      (patch_tendsto m).eventually eventually_mem_nhdsWithin
    filter_upwards [ev] with a h
    exact ⟨_, ⟨_, h, rfl⟩, ST.Le.refl (w.map.maps h)⟩

variable {K : Set S}

-- Pinching under chart change

lemma pinched_pull (g : Mat 4) (k : X 4) (J : Mat 4) (A : Mat 4 2) {B B' : Mat 2}
    (e : Orth (g.pull J) k A → B = B') :
    Pinched (g.pull J) k A B ↔ Pinched g (J.mv k) (J.mm A) B' := by
  have o : Orth (g.pull J) k A ↔ Orth g (J.mv k) (J.mm A) := by
    simp only [Orth, pull_bil, mm_mv]
  constructor
  · intro h
    refine ⟨by rw [pull_mm, h.gram], fun p => ?_⟩
    rw [← e (o.mpr p)]
    exact h.trace (o.mpr p)
  · intro h
    refine ⟨by rw [← pull_mm, h.gram], fun p => ?_⟩
    rw [e p]
    exact h.trace (o.mp p)

/-- Obtain a pinched patch in coordinates, or verify the invariant by providing
one. -/
lemma front_chart (hs : S.Regular 1) (op : S.Open) {c : Chart 4 S} (hc : S.IsChart 2 c)
    {p} (hp : p ∈ c.dom) (k) :
    Front S K p k ↔ ∃ x : X 2 → X 4, x 0 = c.coord p ∧ CAt 2 x 0 ∧
      PinchedHere (c.metric S.g) ((c.jac p).mv k) x ∧
      (∀ᶠ a in 𝓝 0, c.pt (x a) ∈ S.J K) := by
  have pin {F : X 2 → S} {x : X 2 → X 4} (m : Plane.MapAt S.toAtlas 2 F (0 : X 2))
      (e : F 0 = p) (x0 : x 0 = c.coord p) (rep : RepAt 2 (c.coord ∘ F) univ 0 x) :
      Pinched (S.g p) k (Plane.diff S.toAtlas F (0 : X 2))
        (Plane.second S.toAtlas S.g F (0 : X 2) k) ↔
      PinchedHere (c.metric S.g) ((c.jac p).mv k) x := by
    subst p
    rw [← hc.pull_metric hp S.g, PinchedHere, x0, patch_jac hc hs.good m hp rep]
    apply pinched_pull
    rw [hc.pull_metric hp]
    intro orth
    simpa using m.second_chart plane hs.goodMetric euclid hc trivial hp rep
      ((hs.rep_open hc op).repAt (hc.maps hp)) orth
  constructor
  · rintro ⟨F, rfl, m, pk, reach⟩
    have reg := (m.in_chart plane hs.good euclid hc trivial hp).cAt univ_mem
    refine ⟨c.coord ∘ F, rfl, reg, (pin m rfl rfl ⟨EventuallyEq.refl _ _, reg⟩).mp pk, ?_⟩
    filter_upwards [reach, patch_tendsto m (hc.dom_mem hp)] with a h ha
    rwa [comp_apply, hc.left ha]
  · rintro ⟨x, x0, reg, pk, reach⟩
    obtain ⟨m, rep⟩ := patch_map hc hs.good op reg (by rw [x0]; exact hc.maps hp)
    have e : (c.pt ∘ x) 0 = p := by rw [comp_apply, x0, hc.left hp]
    exact ⟨_, e, m, (pin m e x0 rep).mpr pk, reach⟩

/-!
## The supporting leaf
-/

section

variable (w : Support S K) (hs : S.Regular 1) (op : S.Open)
include hs op

section

variable {c : Chart 4 S} (hc : S.IsChart 2 c) (hq : w.q ∈ c.dom)
include hc hq

lemma chart_reg : CAt 2 (w.f ∘ c.pt) (c.coord w.q) :=
  (w.func.in_chart hs.good hc hq).cAt ((hc.open_box hs.good op).mem_nhds (hc.maps hq))

lemma chart_deriv v : S.deriv w.f w.q v =
    fderiv ℝ (w.f ∘ c.pt) (c.coord w.q) ((c.jac w.q).mv v) := by
  rw [(w.func.of_le (by decide)).deriv_chart hs.good hc hq,
    eDeriv_of_cAt hc.thick (hc.maps hq) ((chart_reg w hs op hc hq).lower (by decide))]

lemma chart_pt : Tendsto c.pt (𝓝 (c.coord w.q)) (𝓝[S.pts] w.q) := by
  rw [← (hc.open_box hs.good op).nhdsWithin_eq (hc.maps hq)]
  exact hc.pt_tendsto' hq

end

/-- The support point cannot be reached timelike (else an interior point). -/
lemma not_lt {p} (hp : p ∈ K) : ¬ S.Lt p w.q := by
  intro l
  obtain ⟨c, hc, hq⟩ := hs.good.exists_chart l.right
  have m : IsLocalMin (w.f ∘ c.pt) (c.coord w.q) := by
    have t := chart_pt w hs op hc hq
    filter_upwards [t.eventually w.minimal,
      t.eventually (l.eventually_right hs (hs.gated op))] with y f ly
    rw [comp_apply, hc.left hq]
    exact f ⟨_, hp, ly.le hs⟩
  have d := chart_deriv w hs op hc hq ((S.g w.q).inv.mv (S.τ w.q))
  rw [m.fderiv_eq_zero, zero_apply, w.df, neg_eq_zero,
    (hs.lorentz l.right).isMetric.bil_inv_mv_right, dotProduct_comm] at d
  exact w.light.2.ne' d

/-- The support cannot be touched by a pinched patch (ray matching its normal). -/
lemma terminal {k} (front : Front S K w.q k) {u : ℝ} (pos : 0 < u)
    (scale : w.n = u • k) : False := by
  obtain ⟨_, _, pq⟩ := w.reachable
  obtain ⟨c, hc, hq⟩ := hs.good.exists_chart pq.right
  obtain ⟨x, x0, reg, pin, reach⟩ := (front_chart hs op hc hq k).mp front
  have cf := chart_reg w hs op hc hq
  have tx : Tendsto x (𝓝 0) (𝓝 (c.coord w.q)) := x0 ▸ reg.continuousAt.tendsto
  have m : IsLocalMin ((w.f ∘ c.pt) ∘ x) 0 := by
    filter_upwards [reach, ((chart_pt w hs op hc hq).comp tx).eventually w.minimal]
      with a h min
    rw [comp_apply, x0, comp_apply, hc.left hq]
    exact min h
  refine obstruction reg (by rwa [x0]) m pin pos ?_ ?_
  all_goals
    rw [x0]
    intro v
    obtain ⟨r, rfl⟩ := mv_surjective (hc.det _ hq) v
    rw [← chart_deriv w hs op hc hq, ← pull_bil, hc.pull_metric hq]
  · rw [w.df, scale, bil_smul_left, smul_eq_mul]
  · have b := w.expands r
    rw [hs.hess_chart hc hq ((hs.rep_open hc op).repAt (hc.maps hq))
      ⟨EventuallyEq.refl _ _, cf⟩, pull_bil] at b
    exact b

end

/-!
## Propagation along the ray
-/

variable {c : Chart 4 S}

/-- Small parameters in a trial still give causal paths, not just null speeds. -/
lemma travel {x v : ℝ → X 2 → X 4} (hs : S.Regular 1) (op : S.Open)
    (hc : S.IsChart 2 c) {l r : ℝ} (le : l ≤ r)
    (reg : ∀ t ∈ Icc l r, Regular (c.metric S.g) x v t 0)
    (box : ∀ t ∈ Icc l r, x t 0 ∈ c.box)
    (light : ∀ t ∈ Icc l r, (S.inChart c).Lightlike (x t 0) (v t 0)) :
    ∀ᶠ a in 𝓝 0, S.Le (c.pt (x l a)) (c.pt (x r a)) := by
  have R := hs.chart hc
  have go : ∀ᶠ a in 𝓝 0, ∀ t ∈ Icc l r, x t a ∈ c.box ∧
      HasDerivAt (fun t => x t a) (v t a) t ∧ (S.inChart c).Future (x t a) (v t a) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have b := box t ht
    have m := reg t ht
    have cx : Tendsto (uncurry x) (𝓝 (t, 0)) (𝓝[c.box] (x t 0)) := by
      rw [(hc.open_box hs.good op).nhdsWithin_eq b]
      exact m.pos.continuousAt
    have d : ∀ᶠ p in 𝓝 (t, 0), 0 < c.cov S.τ (x t 0) ⬝ᵥ uncurry v p :=
      m.vel.continuousAt.eventually
        (((continuous_const.dotProduct continuous_id).tendsto _).eventually
          (lt_mem_nhds (light t ht).2))
    have swap := continuous_swap.tendsto ((0 : X 2), t)
    filter_upwards [swap.eventually d, swap.eventually m.eqn, swap.eventually m.speed,
      (cx.comp swap).eventually eventually_mem_nhdsWithin,
      (cx.comp swap).eventually (R.eventually_isTime_self b)] with p pos eqn sq bp time
    exact ⟨bp, eqn, ((R.oriented _ bp).future_iff time).mpr ⟨sq.le, pos.le⟩⟩
  filter_upwards [go] with a ha
  apply ((hs.isoEmb_pt hc).coneEmb R hs).le R hs
  exact (ST.causal_coord R ordConnected_Icc (x := fun t => x t a) (v := fun t => v t a)
    (fun _ ht => (ha _ ht).1) (fun _ ht => (ha _ ht).2.1.hasDerivWithinAt)
    (fun _ ht => (ha _ ht).2.2)).le le subset_rfl

/-- A future null geodesic on an open interval containing [0,1]. -/
structure Spine (S : ST) (I : Set ℝ) (z : ℝ → S) (k : ℝ → X 4) : Prop where
  reg : S.Regular 3
  op : S.Open
  interval : OrdConnected I
  isOpen : IsOpen I
  zero : (0 : ℝ) ∈ I
  one : (1 : ℝ) ∈ I
  geo : S.Geodesic z k I
  light : ∀ t ∈ I, S.Lightlike (z t) (k t)

variable {I : Set ℝ} {z : ℝ → S} {k : ℝ → X 4} {t : ℝ}

lemma exists_spine (w : Support S K) (hs : S.Regular 3) (o : S.Open) :
    ∃ I z k, Spine S I z k ∧ z 0 ∈ K ∧ z 1 = w.q := by
  obtain ⟨p, hp, pq⟩ := w.reachable
  have h2 := hs.of_le (show (2 : ℕ∞) ≤ 3 by decide)
  obtain ⟨v, n, hv, e⟩ := pq.exists_light h2 o
    (not_lt w (hs.of_le (by decide)) o hp) (by rintro rfl; exact w.outside hp)
  exact ⟨_, _, _, ⟨hs, o, ST.ordConnected_times, h2.isOpen_times o, ST.zero_mem_times.mpr pq.left,
    hv, h2.geodesic_shoot _ _, fun _ ht => h2.shoot_lightlike ht n⟩,
    by rwa [ST.shoot_zero pq.left], e⟩

namespace Spine

variable (h : Spine S I z k)
include h

lemma reg1 : S.Regular 1 := h.reg.of_le (by decide)
lemma reg2 : S.Regular 2 := h.reg.of_le (by decide)

lemma mem (ht : t ∈ I) : z t ∈ S.pts := (h.geo.tangent t ht).mem_pts ht

lemma cont (ht : t ∈ I) : Tendsto z (𝓝 t) (𝓝[S.pts] (z t)) := by
  simpa [nhdsWithin_eq_nhds.mpr (h.isOpen.mem_nhds ht)] using (h.geo.tangent t ht).tendsto

/-- Minimality on the ray identifies its final velocity with the distinguished
normal up to future scaling. -/
lemma scale (w : Support S K) (p : z 0 ∈ K)
    (q : z 1 = w.q) : ∃ u > (0 : ℝ), w.n = u • k 1 := by
  have cz := h.cont h.one
  rw [q] at cz
  have path := ST.Causal.of_tangent h.reg1 h.interval h.geo.tangent
    (fun _ ht => (h.light _ ht).future)
  have m : IsLocalMin (w.f ∘ z) 1 := by
    filter_upwards [cz.eventually w.minimal, h.isOpen.mem_nhds h.one,
      le_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t f ht l
    rw [comp_apply, q]
    exact f ⟨_, p, path.le l (h.interval.out h.zero ht)⟩
  have cw : S.FuncAt 1 w.f (z 1) := by rw [q]; exact w.func.of_le (by decide)
  have d := m.hasDerivAt_eq_zero ((cw.comp_tangent (h.geo.tangent _ h.one)
    h.reg.good h.one).hasDerivAt (h.isOpen.mem_nhds h.one))
  rw [q, w.df, neg_eq_zero] at d
  have n := h.light 1 h.one
  have l := h.reg.oriented _ (h.mem h.one)
  rw [q] at n l
  obtain ⟨u, le, e⟩ := l.bil_eq_zero n.future w.light.future n.ne
    ((l.isMetric.symm.bil ..).trans d)
  exact ⟨u, le.lt_of_ne (by rintro rfl; exact w.light.ne (by rw [e, zero_smul])), e⟩

variable (vac : S.Vacuum 0)
include vac

/-- Propagate in a single chart. -/
lemma step (hc : S.IsChart 4 c) {U : Set ℝ} (interval : OrdConnected U) (op : IsOpen U)
    (sub : U ⊆ I) (dom : MapsTo z U c.dom) ⦃l r⦄ (hl : l ∈ U) (hr : r ∈ U) (le : l ≤ r)
    (start : Front S K (z l) (k l)) : Front S K (z r) (k r) := by
  have hc' := hc.of_le (show 2 ≤ (4 : ℕ∞) by decide)
  have rep := h.reg.rep_open hc h.op
  have geo := (ST.geodesic_chart h.reg1 hc' (rep.of_le (by decide)) dom).mp (h.geo.mono sub)
  have light t (ht : t ∈ U) :=
    (ST.lightlike_chart hc.toValid (dom ht) _).mpr (h.light t (sub ht))
  have ric0 t (ht : t ∈ U) :=
    vac.chart h.reg2 hc' (hc.maps (dom ht))
      ((rep.of_le (by decide)).repAt (hc.maps (dom ht)))
  have front t (ht : t ∈ U) := front_chart (K := K) h.reg1 h.op hc' (dom ht) (k t)
  obtain ⟨y, y0, cy, pin, reach⟩ := (front l hl).mp start
  obtain ⟨x, v, trial, rfl, x0, v0⟩ := build_trial interval op geo
    (fun _ ht => rep.metricAt (hc.maps (dom ht))) (fun _ ht => (light _ ht).ne)
    (fun _ ht => (light _ ht).1) (fun t ht => by simp [ric0 t ht]) hl cy y0
  apply (front r hr).mpr
  refine ⟨_, x0 r hr, slice (trial.reg r hr).pos, ?_, ?_⟩
  · rw [← v0 r hr]
    rw [← v0 l hl] at pin
    exact trial.transfer hl hr pin
  · have all := interval.out hl hr
    have go := travel h.reg1 h.op hc' le (fun _ ht => trial.reg _ (all ht))
      (fun _ ht => by rw [x0 _ (all ht)]; exact hc.maps (dom (all ht)))
      (fun _ ht => by rw [x0 _ (all ht), v0 _ (all ht)]; exact light _ (all ht))
    filter_upwards [go, reach] with _ f ⟨p, hp, py⟩
    exact ⟨p, hp, py.trans f⟩

theorem spread (start : Front S K (z 0) (k 0)) : Front S K (z 1) (k 1) := by
  apply ST.propagate (P := fun t => Front S K (z t) (k t)) zero_le_one start
  intro t ht
  have i := h.interval.out h.zero h.one ht
  obtain ⟨c, hc, hp⟩ := h.reg.good.exists_chart (h.mem i)
  obtain ⟨a, b, tv, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (h.isOpen.mem_nhds i) (h.cont i (hc.dom_mem hp)))
  have go := h.step (K := K) vac hc (U := Ioo a b) ordConnected_Ioo isOpen_Ioo
    (fun _ ht => (sub ht).1) (fun _ ht => (sub ht).2)
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [isOpen_Ioo.mem_nhds tv] with s sv using ⟨go sv tv, go tv sv⟩

end Spine

/-- If every nonempty compact set admits a supporting expanding leaf, there are
no compact weakly trapped surfaces. -/
public theorem noTrap (hs : S.Regular 3) (o : S.Open) (vac : S.Vacuum 0)
    (hyp : ∀ K ⊆ S.pts, IsCompact K → K.Nonempty → Nonempty (Support S K)) :
    S.NoTrap := by
  intro A f h
  obtain ⟨w⟩ := hyp _ h.map.maps.image_subset (h.compact.image_of_continuousOn h.map.cont)
    (h.nonempty.image _)
  obtain ⟨_, z, k, spine, p, q⟩ := exists_spine w hs o
  obtain ⟨_, pos, factor⟩ := spine.scale w p q
  refine terminal w spine.reg1 o ?_ pos factor
  rw [← q]
  apply spine.spread vac
  have light := spine.light 0 spine.zero
  obtain ⟨_, hp, e⟩ := p
  rw [← e] at light ⊢
  exact seed spine.reg1 h hp light

end Variation

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

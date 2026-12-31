module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Connector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoProvider
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Local dynamics

Tools for both the arriving ray and launched rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped SmoothBranching.RealArith

open Set Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {S : Scene}

/-!
## Local dynamics interface

We'll keep the original physical affine parameter t. `Step P x v r t`
says x(t) belongs to patch P, v(t) is future null (or zero), and x,v satisfy
the **conformal-affine** geodesic equation up to a scalar change of
rate r > 0:

  `x' = r v, v' = -r Γ(v,v).`

`D` writes derivatives divided by r.
-/

@[expose] public section

lemma Patch.nonneg (P : Patch S) : 0 ≤ P.C :=
  zero_le_one.trans P.large

lemma height_tendsto {ι : Type*} {l : Filter ι} {x : ι → V 4} {v : V 4}
    (h : Tendsto x l (𝓝 v)) : Tendsto (fun t => y (x t)) l (𝓝 (y v)) :=
  tendsto_pi_nhds.mp h _

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (r : ℝ) (f : ℝ → E) (v : E) (t : ℝ) : Prop :=
  HasDerivAt f (r • v) t

namespace D

variable {f g : ℝ → E} {v w : E} {a : ℝ → ℝ} {b r t : ℝ}

lemma hd (h : D r f v t) : HasDerivAt f (r • v) t := h

lemma real {a : ℝ → ℝ} (h : D r a b t) : HasDerivAt a (r * b) t := h

lemma const (r t : ℝ) (p : E) : D r (fun _ => p) 0 t := by
  rw [D, smul_zero]
  exact hasDerivAt_const _ _

lemma congr (h : D r f v t) (e : v = w) : D r f w t := e ▸ h

lemma sub (h : D r f v t) (k : D r g w t) :
    D r (fun t => f t - g t) (v - w) t := by
  rw [D, smul_sub]
  exact h.hd.sub k.hd

lemma csmul (h : D r f v t) (c : ℝ) :
    D r (fun t => c • f t) (c • v) t := by
  rw [D, smul_comm r c]
  exact h.hd.const_smul c

lemma smul (h : D r a b t) (k : D r f v t) :
    D r (fun t => a t • f t) (a t • v + b • f t) t := by
  rw [D, smul_add, smul_comm r (a t), smul_smul r b]
  exact h.hd.smul k.hd

lemma invsmul (h : D r a b t) (k : D r f v t) (hne : a t ≠ 0) :
    D r (fun t => (a t)⁻¹ • f t)
      ((a t)⁻¹ • (v - b • (a t)⁻¹ • f t)) t := by
  apply ((h.real.inv hne).smul k.hd).congr_deriv
  rw [smul_sub, smul_sub, Pi.inv_apply, smul_comm (a t)⁻¹ r v,
    sub_eq_add_neg, add_right_inj, smul_smul, smul_smul, smul_smul,
    ← neg_smul]
  congr 1
  ring

variable {x : ℝ → V 4} {z : V 4}

lemma coord (h : D r x z t) (i) : D r (fun t => x t i) (z i) t :=
  hasDerivAt_pi.mp h.hd i

lemma sqrt (h : D r a b t) (hne : a t ≠ 0) :
    D r (fun t => √(a t)) (b / (2 * √(a t))) t := by
  rw [D, smul_eq_mul, ← mul_div_assoc]
  exact h.real.sqrt hne

end D

end Calculus

/-- Conformal equation for a ray observed in a patch. -/
structure Step (P : Patch S) (x v : ℝ → V 4) (r t : ℝ) : Prop where
  target : x t ∈ P.e.target
  causal : P.phys.causal (x t) (v t)
  null : bil (P.h (x t)) (v t) (v t) = 0
  pos : 0 < r
  dx : D r x (v t) t
  dv : D r v (-P.Γ (x t) (v t) (v t)) t

namespace Step

variable {P : Patch S} {x v : ℝ → V 4} {r t : ℝ}
variable (s : Step P x v r t)
include s

lemma optical : P.Optical (x t) := P.optical s.target
lemma directional : P.Directional (x t) (v t) := s.optical.directional s.causal
lemma height : 0 < y (x t) := s.optical.pos
lemma dy : D r (fun t => y (x t)) (y (v t)) t := s.dx.coord _
lemma dN : D r (fun t => P.N (x t))
    (P.Hess (x t) (v t) - P.Γ (x t) (v t) (P.N (x t))) t := by
  refine (s.optical.diff.hasFDerivAt.comp_hasDerivAt t s.dx.hd).congr_deriv ?_
  rw [map_smul, PatchData.Hess, add_sub_cancel_right]

end Step

/-- Physically parallel null field W accompanying a first photon Step.
The fixed pairing h(v,W) uses v scaled with r = Ω², i.e. it equals the
physical pairing. -/
structure ParallelStep (P : Patch S) (x v W : ℝ → V 4) (j r t : ℝ) : Prop
    extends Step P x v r t where
  pair : bil (P.h (x t)) (v t) (W t) = j
  light : bil (P.h (x t)) (W t) (W t) = 0
  eqn : D r W
    ((y (x t))⁻¹ • (y (v t) • W t + y (W t) • v t - j • P.N (x t))
      - P.Γ (x t) (v t) (W t)) t

def rate (k : ℝ) (x : V 4) : ℝ :=
  (y x / k) ^ 2

lemma rate_pos {k : ℝ} {x : V 4} (hk : 0 < k) (hx : 0 < y x) : 0 < rate k x :=
  pow_pos (div_pos hx hk) _

/-- Scaled velocity, with normalization parameter k
(use k = c for the first photon, giving exactly `Arrival.v`). -/
def Patch.scaled (P : Patch S) (k : ℝ) (l : Tangent S.M) :=
  (rate k (P.x l))⁻¹ • P.vec l

end

/-!
## Patch equations

In the physical geodesic flow the velocity divided by (y / k)²
moves as described by `Step`, for constant k > 0.
Also get `ParallelStep` for the transported field. We derive these
from the physical geodesic and parallel equations by the conformal
change of connection, as in II.

See `Patch.step` and `Test.step`. We also give the patch change rule
for velocity here.
-/

section

open scoped Matrix SmoothBranching.Assembly.Main
open SmoothBranching.Coord

lemma Scene.metric (S : Scene) {z} (hz : z ∈ S.U) : S.M.IsMetricAt 1 S.g.mat z :=
  (S.regular.isMetricAt hz).of_le (by decide)

public abbrev Scene.go (S : Scene) := S.g.flow S.U

variable {l : Tangent S.M} {t : ℝ}

lemma Photon.go (hp : Photon S l) (ht : S.g.Lives S.U l t) :
    Photon S (S.go l t) :=
  ⟨ht.isCausal S.regular hp.causal, (ht.normSq_flow S.regular).trans hp.null,
    ht.flow_vec_ne_zero S.regular hp.ne⟩

lemma cov_ray (ht : S.g.Lives S.U l t) :
    S.M.HasCovAt S.g.mat (S.g.pos S.U l) (fun s => (S.go l s).vec)
      (S.go l t).vec 0 t :=
  (S.regular.geoOn_flow l t ht).hasCovAt (ht.eventually_time S.regular)

namespace Patch

variable (P : Patch S)

lemma one : IsChart S.M 1 P.e := P.chart.of_le (by decide)

lemma physical (hl : l.base ∈ P.e.source) {w : V 4} :
    bil (P.phys.mat (P.x l)) (P.vec l) (P.vec ⟨l.base, w⟩) =
      bil (S.g.mat l.base) l.vec w :=
  (S.g.isoEmb_chart₁ P.one).bil hl _ _

lemma causal (hl : l.base ∈ P.e.source) (hp : Photon S l) :
    P.phys.causal (P.x l) (P.vec l) :=
  ((S.g.isoEmb_chart₁ P.one).causal_iff hl).mpr hp.causal

lemma cov (hl : (S.go l t).base ∈ P.e.source) {W : ℝ → V 4}
    (hw : S.M.HasCovAt S.g.mat (S.g.pos S.U l) W (S.go l t).vec 0 t) :
    let z t := P.x (S.go l t)
    let a t := P.vec (S.go l t)
    let w t := P.vec ⟨(S.go l t).base, W t⟩
    HasDerivAt z (a t) t ∧
    HasDerivAt w (-christApply P.phys.mat (z t) (a t) (w t)) t := by
  have h := ((ConnectAPI.hasCov_chart_iff (S.metric (P.source hl)) P.chart hl).mp hw).2
  rw [Matrix.mulVec_zero, ConnectAPI.hasCov_flat_iff, zero_sub] at h
  rw [hasDerivWithinAt_univ, hasDerivWithinAt_univ] at h
  exact h

/-! ### Hessian

We record a couple of basic facts: on lowering the index we recover
the symmetric Hessian (here just minus a Christoffel component);
and the derivative along N vanishes. Both by differentiating
constant pairings using metric compatibility.
-/

variable {X : V 4}

open scoped Matrix.Norms.Elementwise in
lemma constant_pairing (hx : X ∈ P.e.target) (v : V 4)
    {f : V 4 → V 4} (hf : DifferentiableAt ℝ f X)
    {a : ℝ} (hc : ∀ z ∈ P.e.target, y (f z) = a) :
    bil (P.h X) (f X) (P.Hess X v) =
      -bil (P.h X) (fderiv ℝ f X v + P.Γ X v (f X)) (P.N X) := by
  have e : (fun z => bil (P.h z) (f z) (P.N z)) =ᶠ[𝓝 X] fun _ => a :=
    (P.e.open_target.eventually_mem hx).mono fun _ h => ((P.optical h).dual _).trans (hc _ h)
  have o := P.optical hx
  have eq := fderiv_bil (o.metric.contDiffAt.differentiableAt (by decide)) hf o.diff v
  rw [e.fderiv_eq, fderiv_const_apply, zero_apply, o.metric.bil_fderiv] at eq
  rw [PatchData.Hess, bil_add_left, bil_add_right]
  rarith [eq]

public lemma down (hx : X ∈ P.e.target) (v w : V 4) :
    bil (P.h X) w (P.Hess X v) = -y (P.Γ X v w) := by
  rw [P.constant_pairing hx v (differentiableAt_const w) (fun _ _ => rfl),
    fderiv_const_apply, zero_apply, zero_add, (P.optical hx).dual]

public lemma generator (hx : X ∈ P.e.target) : P.Hess X (P.N X) = 0 := by
  have o := P.optical hx
  apply ext_bil_right o.metric.det_ne
  intro v
  rw [bil_zero_right, P.down hx, PatchData.Γ,
    o.metric.christApply_symm, ← P.down hx]
  have h := P.constant_pairing hx v o.diff (fun _ h => (P.optical h).null)
  rw [bil_comm o.metric.isSymm _ (P.N X)] at h
  exact eq_zero_of_neg_eq h.symm

/-! ### Connection -/

lemma physical_metric {z} (hz : z ∈ P.e.target) :
    IsMetricAt 1 P.phys.mat z :=
  P.e.right_inv hz ▸
    (S.metric (P.source (P.e.map_target hz))).inChart P.chart (P.e.map_target hz)

local notation "heightL" => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)

lemma smoothΩ (S : Scene) : ContDiff ℝ 1 S.Ω :=
  (heightL).contDiff.div_const _

lemma derivΩ (S : Scene) (z w : V 4) :
    fderiv ℝ S.Ω z w = y w / S.c := by
  change fderiv ℝ (fun x => heightL x / S.c) z w = _
  simp only [div_eq_mul_inv]
  rw [((heightL).hasFDerivAt.mul_const S.c⁻¹).fderiv]
  exact mul_comm _ _

lemma grad {z} (hz : z ∈ P.e.target) :
    gradUp P.h S.Ω z = S.c⁻¹ • P.N z := by
  have o := P.optical hz
  have comp : (fun i => pd i S.Ω z) = P.h z *ᵥ (S.c⁻¹ • P.N z) := by
    ext i
    rw [pd, derivΩ, ← o.dual, bil, single_dotProduct,
      one_mul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [gradUp, comp, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ o.metric.isUnit_det, Matrix.one_mulVec]

lemma connection {z} (hz : z ∈ P.e.target) (v w : V 4) :
    -christApply P.phys.mat z v w =
      (y z)⁻¹ • (y v • w + y w • v - bil (P.h z) v w • P.N z) - P.Γ z v w := by
  have o := P.optical hz
  have hΩ : S.Ω z ≠ 0 := (div_pos o.pos S.positive).ne'
  have h := o.metric.conformal_christApply (P.physical_metric hz)
    (smoothΩ S).contDiffAt hΩ
    ((P.e.open_target.eventually_mem hz).mono (fun _ hx => (P.optical hx).conformal)) v w
  rw [P.grad hz, derivΩ, derivΩ] at h
  rw [eq_sub_iff_add_eq, add_comm, ← sub_eq_add_neg]
  apply smul_right_injective _ hΩ
  dsimp only
  rw [PatchData.Γ, h, Scene.Ω, smul_smul _ (y z)⁻¹, div_eq_inv_mul (y z), mul_assoc,
    mul_inv_cancel₀ o.pos.ne', mul_one, smul_sub, smul_add]
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul,
    smul_comm (bil (P.h z) v w) S.c⁻¹]

/-! ### Scaled velocity -/

variable {k : ℝ}

lemma rate_pos (hk : 0 < k) (hl : l.base ∈ P.e.source) :
    0 < rate k (P.x l) :=
  Affine.rate_pos hk (P.optical (P.e.map_source hl)).pos

lemma scale (hk : 0 < k) (hl : l.base ∈ P.e.source) :
    rate k (P.x l) • P.scaled k l = P.vec l :=
  smul_inv_smul₀ (P.rate_pos hk hl).ne' _

lemma scaled_cov (hk : 0 < k) (hl : (S.go l t).base ∈ P.e.source) {W : ℝ → V 4}
    (hw : S.M.HasCovAt S.g.mat (S.g.pos S.U l) W (S.go l t).vec 0 t) :
    let z t := P.x (S.go l t)
    let r := rate k (z t)
    let v := P.scaled k (S.go l t)
    let w t := P.vec ⟨(S.go l t).base, W t⟩
    D r z v t ∧ D r w (-christApply P.phys.mat (z t) v (w t)) t := by
  intro z r v w
  have e : r • v = P.vec (S.go l t) := P.scale hk hl
  rw [D, D, e, smul_neg, ← christApply_smul_left, e]
  exact P.cov hl hw

lemma null (hl : l.base ∈ P.e.source) (hp : Photon S l) :
    bil (P.h (P.x l)) (P.vec l) (P.vec l) = 0 := by
  have he : bil (P.phys.mat (P.x l)) (P.vec l) (P.vec l) = 0 :=
    (P.physical hl).trans hp.null
  rw [(P.optical (P.e.map_source hl)).conformal, smul_bil, he, mul_zero]

public lemma rate_D {r : ℝ} {z : ℝ → V 4} {v : V 4}
    (h : D r z v t) (hy : y (z t) ≠ 0) (k : ℝ) :
    D r (fun t => rate k (z t)) (rate k (z t) * ((y (z t))⁻¹ * (y v + y v))) t := by
  have hd : HasDerivAt (fun t => y (z t) / k) ((r * y v) / k) t :=
    (h.coord 1).real.div_const k
  change HasDerivAt (fun t => (y (z t) / k) ^ 2) _ t
  simp only [rate, smul_eq_mul, pow_two]
  refine (hd.mul hd).congr_deriv ?_
  rarith [mul_inv_cancel₀ hy * (r * y (z t) * y v / k / k)]

public lemma step (hk : 0 < k) (hp : Photon S l)
    (ht : S.g.Lives S.U l t) (hl : (S.go l t).base ∈ P.e.source) :
    Step P (fun t => P.x (S.go l t)) (fun t => P.scaled k (S.go l t))
      (rate k (P.x (S.go l t))) t := by
  let z t := P.x (S.go l t)
  let r t := rate k (z t)
  let v := P.scaled k (S.go l t)
  have hr : 0 < r t := P.rate_pos hk hl
  have hz : z t ∈ P.e.target := P.e.map_source hl
  have null' : bil (P.h (z t)) v v = 0 := by
    simp only [z, v, scaled, bil_smul_left, bil_smul_right, P.null hl (hp.go ht), mul_zero]
  obtain ⟨dx, dh⟩ := P.scaled_cov hk hl (cov_ray ht)
  refine ⟨hz, (P.causal hl (hp.go ht)).smul (inv_pos.mpr hr).le, null', hr, dx, ?_⟩
  -- Differentiate actual velocity divided by rate. In rewriting
  -- via conformal change, the multiple of N vanishes (null),
  -- and the remaining correction cancels the rate derivative.
  have dr := rate_D dx (P.optical hz).pos.ne' k
  refine (dr.invsmul dh hr.ne').congr ?_
  change (r t)⁻¹ • (-christApply P.phys.mat (z t) v (P.vec (S.go l t)) -
    (r t * ((y (z t))⁻¹ * (y v + y v))) • v) = -P.Γ (z t) v v
  have e : r t • v = P.vec (S.go l t) := P.scale hk hl
  rw [← e, christApply_smul_right, ← smul_neg, mul_smul, ← smul_sub, inv_smul_smul₀ hr.ne',
    P.connection hz, null', zero_smul, sub_zero, ← add_smul, smul_smul]
  exact sub_sub_cancel_left _ _

public lemma change_v (Q : Patch S) (hl : l.base ∈ P.e.source) (hq : l.base ∈ Q.e.source) :
    P.dtransition Q (P.x l) (P.vec l) = Q.vec l := by
  have h := P.one.symm_cdAt (P.e.map_source hl)
  rw [dtransition, x, ← matCL_symm_mulVec, ← jac_flat, transition,
    jac_comp _ (Q.one.cdAt (by rw [P.e.left_inv hl]; exact hq)) h,
    P.e.left_inv hl, vec, Tangent.coord, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    P.one.jac_left_inv hl, Matrix.mul_one]
  rfl

end Patch

namespace Arrival

variable (a : Arrival S)

lemma metric (t) (ht : t ∈ a.I) : S.M.IsMetricAt 1 S.g.mat (a.η t) :=
  S.metric (Lor.Lives.pos_mem (a.lives ht))

lemma parallel_ray : a.Parallel (fun t => (a.ray t).vec) :=
  fun _ ht => ⟨_, (cov_ray (a.lives ht)).within⟩

public lemma exists_parallel (t) (ht : t ∈ a.I) (w : V 4) :
    ∃ W, a.Parallel W ∧ W t = w :=
  ParallelAPI.exists_parallel S.regular.reg₂ a.metric
    (fun _ ht => (Lor.Lives.cdAt_path (a.lives ht) S.regular le_rfl (by decide)).cdWithinAt)
    a.interval.isPreconnected ht _

end Arrival

namespace Test

variable {a : Arrival S} {W : ℝ → V 4} (h : Test a W)
include h

lemma cov (hn : a.I ∈ 𝓝 t) :
    S.M.HasCovAt S.g.mat a.η W (a.ray t).vec 0 t := by
  have e : vel S.M a.η t = (a.ray t).vec :=
    HasVelAt.vel (cov_ray (a.lives (mem_of_mem_nhds hn))).hasVel
  rw [← e]
  exact ParallelAPI.hasCovAt h.parallel hn

public lemma pair (ht : t ∈ a.I) : a.pair W t = a.pair W 0 :=
  ParallelAPI.bil_eq a.parallel_ray h.parallel a.metric a.interval.isPreconnected ht a.zero

public lemma neg : a.pair W 0 < 0 := by
  obtain ⟨t, ht, initial, transverse⟩ := h.init
  have hg := S.regular.good _ (Lor.Lives.pos_mem (a.lives ht))
  have eta := a.light.go (a.lives ht)
  rw [← h.pair ht]
  apply (hg.bil_causal eta.causal initial.causal).lt_of_ne
  intro he
  obtain ⟨r, hr⟩ := hg.collinear eta.null.le eta.ne initial.null.le he
  exact transverse r hr

public lemma light (ht : t ∈ a.I) : Photon S (a.launch W t) := by
  obtain ⟨_, ht₀, initial, _⟩ := h.init
  have hn : bil (S.g.mat (a.η t)) (W t) (W t) = 0 :=
    (ParallelAPI.bil_eq h.parallel h.parallel a.metric a.interval.isPreconnected ht ht₀).trans
      initial.null
  have hneg : bil (S.g.mat (a.η t)) (a.ray t).vec (W t) < 0 :=
    (h.pair ht).trans_lt h.neg
  have hg := S.regular.good _ (Lor.Lives.pos_mem (a.lives ht))
  refine ⟨hg.causal_of_bil_neg (a.light.go (a.lives ht)).causal hn.le hneg, hn, ?_⟩
  change W t ≠ 0
  intro he
  exact hneg.ne (by rw [he, bil_zero_right])

public lemma step (hn : a.I ∈ 𝓝 t) (hx : a.η t ∈ a.start.e.source) :
    ParallelStep a.start a.x a.v (a.w W) (a.pair W 0) (rate S.c (a.x t)) t := by
  have ht := mem_of_mem_nhds hn
  have s : Step a.start a.x a.v (rate S.c (a.x t)) t :=
    a.start.step S.positive a.light (a.lives ht) hx
  have he : bil (a.start.h (a.x t)) (a.v t) (a.w W t) = a.pair W 0 := by
    rw [s.optical.conformal, smul_bil, Arrival.v, bil_smul_left,
      mul_inv_cancel_left₀ (show S.Ω (a.x t) ^ 2 ≠ 0 from s.pos.ne')]
    exact (a.start.physical hx).trans (h.pair ht)
  refine ⟨s, he, a.start.null hx (h.light ht), ?_⟩
  rw [← he, ← a.start.connection s.target]
  exact (a.start.scaled_cov S.positive hx (h.cov hn)).2

end Test

end

/-!
## Resolving a null vector

Write a null w as bN + σ dev, at a scale σ > 0. Thus
  w_y = σ dev_y,   -2 b dev_y = σ h(dev,dev).
Includes the derivative formula along a geodesic. We'll specialize
to σ = y for the transport estimate, and σ = √y (then dev will be
called the deviation) for tracking the launched ray.
-/

@[expose] public section

open SmoothBranching.Coord

namespace Patch

def dev (P : Patch S) (x w : V 4) (b σ : ℝ) : V 4 :=
  σ⁻¹ • (w - b • P.N x)

def deviation (P : Patch S) (x w : V 4) (b : ℝ) : V 4 :=
  P.dev x w b √(y x)

variable {P : Patch S} {x w : V 4} {b σ : ℝ}

lemma resolve (P : Patch S) (x w : V 4) (b : ℝ) (hσ : σ ≠ 0) :
    w = σ • P.dev x w b σ + b • P.N x := by
  rw [dev, smul_inv_smul₀ hσ, sub_add_cancel]

lemma height_dev (o : P.Optical x) (w : V 4) (b : ℝ) (hσ : σ ≠ 0) :
    y w = σ * y (P.dev x w b σ) := by
  have h : y w = σ * y (P.dev x w b σ) + b * y (P.N x) :=
    congrArg y (P.resolve x w b hσ)
  rwa [o.null, mul_zero, add_zero] at h

lemma null_dev (o : P.Optical x) (hw : bil (P.h x) w w = 0) (b : ℝ) (hσ : σ ≠ 0) :
    let d := P.dev x w b σ
    σ * bil (P.h x) d d = -2 * b * y d := by
  rw [P.resolve x w b hσ, bil_add_self o.metric.isSymm, bil_smul_smul,
    bil_smul_smul, bil_smul_left, bil_smul_right, o.dual, o.dual,
    o.null, mul_zero, add_zero, pow_two] at hw
  intro d
  apply mul_left_cancel₀ hσ
  rarith [hw]

lemma deviation_eq (P : Patch S) (w : V 4) (b : ℝ) (hx : 0 < y x) :
    P.deviation x w b = √(y x) • P.dev x w b (y x) := by
  rw [deviation, dev, dev, smul_smul]
  congr 1
  apply mul_left_cancel₀ (Real.sqrt_pos_of_pos hx).ne'
  rw [mul_inv_cancel₀ (Real.sqrt_pos_of_pos hx).ne', ← mul_assoc, Real.mul_self_sqrt hx.le,
    mul_inv_cancel₀ hx.ne']

end Patch

/-- In covariant derivatives:
σ ∇ dev = ∇ w - σ' dev - (b ∇ N + b' N). -/
lemma Step.d_dev {P : Patch S} {x v w : ℝ → V 4} {r t : ℝ}
    (s : Step P x v r t) {σ b : ℝ → ℝ} {σ' b' : ℝ} {F : V 4}
    (dw : D r w (F - P.Γ (x t) (v t) (w t)) t)
    (db : D r b b' t) (dσ : D r σ σ' t) (hσ : σ t ≠ 0) :
    D r (fun t => P.dev (x t) (w t) (b t) (σ t))
      ((σ t)⁻¹ •
        ((F - σ' • P.dev (x t) (w t) (b t) (σ t))
          - (b t • P.Hess (x t) (v t) + b' • P.N (x t))) -
        P.Γ (x t) (v t) (P.dev (x t) (w t) (b t) (σ t))) t := by
  refine (dσ.invsmul (dw.sub (db.smul s.dN)) hσ).congr ?_
  rw [Patch.dev, PatchData.Γ, christApply_smul_right, christApply_sub_right,
    christApply_smul_right, ← smul_sub, smul_sub (b t)]
  congr 1
  abel

end

/-!
## Notation for implicit constants

`O l g f` says f is big O of g along l (g real). `O l 1 f` for bounded.
For uniform estimates we also use this on principal filters.
`mul`, `smul` for a bounded second factor; primed versions
for a bounded first factor.
-/

@[expose] public section

open Asymptotics

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

abbrev O (l : Filter ι) (g : ι → ℝ) (f : ι → E) := f =O[l] g

namespace O

variable {l : Filter ι} {g k a b : ι → ℝ} {f h : ι → E}

lemma refl (l : Filter ι) (g : ι → ℝ) : O l g g := isBigO_refl _ _

lemma trans (hf : O l g f) (hg : O l k g) : O l k f :=
  IsBigO.trans hf hg

lemma eq (hf : O l g f) (he : ∀ᶠ i in l, h i = f i) : O l g h :=
  hf.congr' (EventuallyEq.symm he) .rfl

lemma bd {c} (hf : Tendsto f l (𝓝 c)) : O l 1 f :=
  hf.isBigO_one ℝ

lemma const (c : E) : O l 1 (fun _ => c) := bd tendsto_const_nhds

lemma mono (ha : O l g a) (hf : ∀ᶠ i in l, ‖f i‖ ≤ a i) : O l g f :=
  (IsBigO.of_bound 1 (hf.mono fun _ hi =>
    (hi.trans (le_abs_self _)).trans_eq (one_mul _).symm)).trans ha

lemma norm (hf : O l g f) : O l g (fun i => ‖f i‖) := hf.norm_left

lemma add (hf : O l g f) (hh : O l g h) : O l g (fun i => f i + h i) := IsBigO.add hf hh

lemma neg (hf : O l g f) : O l g (fun i => -f i) := hf.neg_left

lemma sub (hf : O l g f) (hh : O l g h) : O l g (fun i => f i - h i) := IsBigO.sub hf hh

lemma smul [NormedSpace ℝ E] (ha : O l g a) (hf : O l 1 f) :
    O l g (fun i => a i • f i) :=
  (IsBigO.smul ha hf).congr (fun _ => rfl) (fun _ => mul_one _)

lemma smul' [NormedSpace ℝ E] (ha : O l 1 a) (hf : O l g f) :
    O l g (fun i => a i • f i) :=
  (IsBigO.smul ha hf).congr (fun _ => rfl) (fun _ => one_mul _)

lemma mul (ha : O l g a) (hb : O l 1 b) : O l g (fun i => a i * b i) := ha.smul hb

lemma mul' (ha : O l 1 a) (hb : O l g b) : O l g (fun i => a i * b i) := ha.smul' hb

lemma prod {p : ι → F} (hf : O l g f) (hp : O l g p) : O l g (fun i => (f i, p i)) :=
  (hf.norm.add hp.norm).mono (Eventually.of_forall fun _ => max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

lemma fst {p : ι → E × F} (hp : O l g p) : O l g (fun i => (p i).1) :=
  hp.norm.mono (Eventually.of_forall fun _ => le_max_left _ _)

lemma snd {p : ι → E × F} (hp : O l g p) : O l g (fun i => (p i).2) :=
  hp.norm.mono (Eventually.of_forall fun _ => le_max_right _ _)

/-! ### Patch estimates -/

variable {P : Patch S} {x v w : ι → V 4}
variable (ho : ∀ᶠ i in l, P.Optical (x i))
include ho

lemma normal : O l 1 (fun i => P.N (x i)) :=
  (const P.C).mono (ho.mono fun _ o => o.bounded_N)

lemma bilinear (hv : O l 1 v) (hw : O l g w) :
    O l g (fun i => bil (P.h (x i)) (v i) (w i)) :=
  (((const P.C).mul hv.norm).mul' hw.norm).mono (ho.mono fun _ o => o.bounded _ _)

/-- Singular Γ always controlled when multiplied by √y. -/
lemma gamma (hv : O l 1 v) (hw : O l g w) :
    O l g (fun i => √(y (x i)) • P.Γ (x i) (v i) (w i)) := by
  apply (((const P.C).mul hv.norm).mul' hw.norm).mono
  filter_upwards [ho] with i o
  have h := Real.sqrt_pos_of_pos o.pos
  rw [norm_smul, Real.norm_of_nonneg h.le]
  apply (mul_le_mul_of_nonneg_left (o.christ _ _) h.le).trans
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h.ne']

lemma mixed (hs : O l g (fun i => √(y (x i)))) (hv : O l 1 v) :
    O l g (fun i => P.Hess (x i) (v i) - (P.ψ (x i) * y (v i)) • P.N (x i)) :=
  (((const P.C).mul' hs).mul hv.norm).mono (ho.mono fun _ o => o.mixed _)

end O

end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine

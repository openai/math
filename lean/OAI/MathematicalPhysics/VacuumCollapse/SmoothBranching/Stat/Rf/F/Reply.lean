module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.SeedLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Laws of the auxiliary response

Interface separating the construction with auxiliary stress from the
symbol analysis. Recall the role in the physical system:

* Evolve the auxiliary potential and the time component of current.
* Given the coframe, prescribed tensor, spatial gradient of the potential
  and that momentum, solve for the temporal derivative and the full current.
* Use the conservation law itself to evolve the momentum.

Here are the regularity, symmetry, hyperbolicity and cancellation qualities
we ask of that response. See also `Canvas.Valid` for the consistency with
the effective solution.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open CEFE.Wave

structure Reply where
  resp : Response
  /-- From gradient of the auxiliary potential to current (in
  absence of prescribed stress). -/
  principal : Mat 4 4 → Frm (V 4) →L[ℝ] Current
  /-- Factor reducing the second-order operator to a scalar-wave
  operator in each component (at principal order). -/
  factor : Mat 4 4 → V 4 →L[ℝ] V 4

namespace Reply
open scoped VRing
variable (r : Reply)

def mo (m : Mat 4 4) (k w : V 4) : V 4 :=
  r.principal m (long4 k w) 0

def base (m : Mat 4 4) (w : V 4) :=
  r.mo m (join 1 0) w

def unbase (m : Mat 4 4) (p : V 4) :=
  (r.resp m (0, 0, p)).1

def planeAsk (m : Mat 4 4) (σ : Bool) (ξ : V 3) (w : V 4) : Request :=
  (0, long3 ξ w, r.mo m (root m σ ξ) w)

/-- Auxiliary cross term in the outgoing left wave test. The variation
of the response is at fixed request, only varying the coframe. -/
def mixedTest (m : Mat 4 4) (Ω : ℝ)
    (σ : Bool) (ξ : V 3) (v : Pol) (l : V 4)
    (q : Request) (τ : Bool) (η : V 3) : V 4 :=
  let f := waveE m Ω (size m σ ξ) (normal m σ ξ) v l
  let a := aWave m σ ξ v
  let d := fderiv ℝ (fun t => r.resp t q) m (legsMat f)
  contract3 η (tail d.2) +
    Ω • w13 LorAlg.act a (r.resp m q).2 +
    r.mo m (root m (!τ) η) d.1

structure Law : Prop where
  lin (m) : Lin (r.resp m)
  cd (p : Mat 4 4 × Request) : TimeFrame p.1 →
    ContDiffAt ℝ ∞ (fun y => r.resp y.1 y.2) p
  cd_principal (m) : TimeFrame m → ContDiffAt ℝ ∞ r.principal m
  cd_factor (m) : TimeFrame m → ContDiffAt ℝ ∞ r.factor m
  momentum {m} (hm : TimeFrame m) (q) :
    (r.resp m q).2 0 = q.2.2
  symmetric {m} (hm : TimeFrame m) {q : Request} (hs : q.1.IsSymm) :
    asymSource (colegs m) (r.resp m q).2 = 0
  absent {m} (hm : TimeFrame m) (p g) :
    (r.resp m (0,g,p)).2 = r.principal m (join (r.resp m (0,g,p)).1 g)
  reduce {m} (hm : TimeFrame m) (k w) :
    r.factor m (contract4 k (r.principal m (long4 k w))) =
      bil (metric m)⁻¹ k k • w
  /-- At a fixed test request. This cancellation is needed in subprincipal
  transport of a gravity wave through a background carrying auxiliary matter. -/
  mixed {m} (hm : Adapt m) (Ω : ℝ) (σ : Bool)
      {ξ} (hξ : ξ ≠ 0) (v l)
      {q : Request} (hs : q.1.IsSymm) :
    r.mixedTest m Ω σ ξ v l q σ ξ = 0
  /-- Angular order two in wave-wave-wave interaction. -/
  angular {m} (hm : Adapt m) (Ω : ℝ) (σ τ υ : Bool)
      {p q : ℝ → V 3} {v : ℝ → Pol} {l w : ℝ → V 4} {z}
      (dp : DifferentiableAt ℝ p z) (dq : DifferentiableAt ℝ q z)
      (dv : DifferentiableAt ℝ v z) (dl : DifferentiableAt ℝ l z)
      (dw : DifferentiableAt ℝ w z)
      (hp : p z ≠ 0) (hq : q z ≠ 0) (hs : p z + q z ≠ 0)
      (align : normal m σ (p z) = normal m τ (q z))
      (gap : let f t := root m σ (p t) + root m τ (q t) -
              root m υ (p t + q t); f z = 0 ∧ HasDerivAt f 0 z) :
    let f t := r.mixedTest m Ω σ (p t) (v t) (l t)
      (r.planeAsk m τ (q t) (w t)) υ (p t + q t)
    f z = 0 ∧ HasDerivAt f 0 z

/-! ## The two waves -/

lemma bi_long : Bi (long4 (E := V 4)) := by
  constructor <;> intro <;> apply Lin.mk <;> intros <;> vring

lemma bi_mo (m) : Bi (r.mo m) := by
  have h := (lin_eval 0).comp (r.principal m).toLinearMap.isLinear
  exact ⟨fun w => h.comp (bi_long.left w), fun k => h.comp (bi_long.right k)⟩

lemma lin_base (m) : Lin (r.base m) := (r.bi_mo m).right _

variable {r}

namespace Law
variable {m : Mat 4 4} (h : r.Law)
include h

lemma lin_unbase (m) : Lin (r.unbase m) := by
  have h₁ : Lin (fun p : V 4 => ((0,0,p) : Request)) :=
    lin_zero.pair (lin_zero.pair lin_id)
  exact lin_fst.comp ((h.lin m).comp h₁)

variable (hm : TimeFrame m)
include hm

lemma right_inv (w) : r.base m (r.unbase m w) = w := by
  erw [base, mo, show ∀ v : V 4, long4 (join 1 0) v = join v 0 by intro; vring,
    unbase, ← h.absent hm, h.momentum hm]

lemma base_injective : Function.Injective (r.base m) := by
  exact ((r.lin_base m).mk' _).injective_iff_surjective.mpr fun y =>
    ⟨_, h.right_inv hm y⟩

lemma left_inv (w) : r.unbase m (r.base m w) = w :=
  h.base_injective hm (h.right_inv hm _)

lemma factor_injective : Function.Injective (r.factor m) := by
  let k : V 4 := join 1 0
  let t := bil (metric m)⁻¹ k k
  have ht : t ≠ 0 := by
    have e (A : Mat 4 4) : bil A k k = A 0 0 := by vring
    rw [show t = _ from e _]
    exact (sliced hm).inv_neg.ne
  refine (r.factor m).toLinearMap.injective_iff_surjective.mpr fun x =>
    ⟨_, (h.reduce hm k (t⁻¹ • x)).trans (smul_inv_smul₀ ht _)⟩

lemma resp_gradient (g : Frm (V 4)) :
    r.resp m (0,tail g,r.principal m g 0) = (g 0,r.principal m g) := by
  let p := r.principal m g 0
  let q : Request := (0,tail g,p)
  let a := (r.resp m q).1
  have eq : (r.resp m q).2 = r.principal m (join a (tail g)) := h.absent hm p _
  have e (v : V 4) : long4 (join 1 0) (v - g 0) = join v (tail g) - g := by vring
  have hz : r.base m (a - g 0) = 0 := by
    rw [base, mo, e, map_sub, Pi.sub_apply, ← eq, h.momentum hm]
    exact sub_self _
  have ha : a = g 0 :=
    sub_eq_zero.mp (h.base_injective hm (hz.trans (r.lin_base m).zero.symm))
  refine Prod.ext ha (eq.trans (congrArg _ ?_))
  rw [ha]
  vring

lemma resp_plane (σ : Bool) (ξ : V 3) (w : V 4) :
    r.resp m (r.planeAsk m σ ξ w) =
      (phi m σ ξ • w,r.principal m (long4 (root m σ ξ) w)) := by
  have hx := h.resp_gradient hm (long4 (root m σ ξ) w)
  rw [show tail (long4 (root m σ ξ) w) = long3 ξ w from congrArg (long3 · w) (tail_root m σ ξ)] at hx
  exact hx

lemma divergence_plane (σ : Bool) {ξ : V 3} (hξ : ξ ≠ 0) (w : V 4) :
    phi m σ ξ • r.mo m (root m σ ξ) w +
      contract3 ξ (tail (r.resp m (r.planeAsk m σ ξ w)).2) = 0 := by
  rw [h.resp_plane hm, phi, mo]
  have e (k : V 4) (Y : Current) :
      k 0 • Y 0 + contract3 (tail k) (tail Y) = contract4 k Y := by vring
  have e' := e (root m σ ξ)
  rw [tail_root] at e'
  apply h.factor_injective hm
  rw [e', h.reduce hm, null hm hξ, zero_smul, map_zero]

end Law

lemma mo_sub (r : Reply) (m : Mat 4 4) (σ τ : Bool) (ξ : V 3) (w : V 4) :
    r.mo m (root m σ ξ) w - r.mo m (root m τ ξ) w =
      (phi m σ ξ - phi m τ ξ) • r.base m w := by
  have eq : root m σ ξ - root m τ ξ = (phi m σ ξ - phi m τ ξ) • join 1 0 := by
    rw [root_join, root_join m τ]
    generalize phi m σ ξ = p
    generalize phi m τ ξ = q
    vring
  let f := ((r.bi_mo m).left w).cl
  change f _ - f _ = _ • f _
  rw [← map_sub, eq, map_smul]

namespace Law

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z}
  {m : Z → Mat 4 4} (h : r.Law)
  (dm : ContDiffAt ℝ ∞ m z) (hm : TimeFrame (m z))
include h dm hm

lemma cd_resp {q : Z → Request} (dq : ContDiffAt ℝ ∞ q z) :
    ContDiffAt ℝ ∞ (fun x => r.resp (m x) (q x)) z :=
  (h.cd _ hm).comp z (dm.prodMk dq)

lemma cd_mo {k w : Z → V 4} (dk : ContDiffAt ℝ ∞ k z)
    (dw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun x => r.mo (m x) (k x) (w x)) z :=
  (lin_eval 0).cd (((h.cd_principal _ hm).comp z dm).clm_apply (bi_long.cd dk dw))

lemma cd_unbase {p : Z → V 4} (dp : ContDiffAt ℝ ∞ p z) :
    ContDiffAt ℝ ∞ (fun x => r.unbase (m x) (p x)) z :=
  (h.cd_resp dm hm (contDiffAt_const.prodMk (contDiffAt_const.prodMk dp))).fst

end Law
end Reply

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

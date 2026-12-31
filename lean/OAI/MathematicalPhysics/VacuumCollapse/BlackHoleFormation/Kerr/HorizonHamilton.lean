module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound.JBoundSegment
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Solving a redshifted Hamilton–Jacobi equation

Pure analysis for the auxiliary horizon construction. After a few
jet estimates, we prove comparison, quasilinear transport existence,
Hamilton–Jacobi solution, and the perturbative theorem `HJ.near_double`,
in that order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section
public section
open SmoothBranching

/-! Additional elementary jet bounds. -/

section
namespace JBound
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {k : ℕ} {f : E → F} {A B : ℝ}

lemma zero : JBound k (fun _ => (0 : F)) x 0 :=
  (const _).mono (norm_zero (E := F)).le

lemma prodMk' {g : E → G} (hf : JBound k f x A) (hg : JBound k g x B) :
    JBound k (fun z => (f z, g z)) x (max A B) :=
  (hf.mono (le_max_left ..)).prodMk (hg.mono (le_max_right ..))

/-- Restore zero-order value after centering. -/
lemma uncenter {a : F} (h : JBound k (fun y => f y - a) x A) (hv : ‖f x‖ ≤ A) :
    JBound k f x A := by
  refine ⟨h.plus_center, ?_⟩
  cases k with
  | zero => exact jnorm_zero.le.trans hv
  | succ k =>
    rw [jnorm_succ']
    have he : fderiv ℝ (fun y => f y - a) = fderiv ℝ f := funext fun _ => fderiv_sub_const _
    exact max_le hv (he ▸ h.der.bound)

lemma proj₂ {p : E × F} (ha : 1 ≤ A) (hp : ‖p.2‖ ≤ A) : JBound k Prod.snd p A :=
  ((subtract (x := p)).snd.mono ha).uncenter hp

lemma smul {g : E → ℝ} (hg : JBound k g x A) (hf : JBound k f x B) :
    JBound k (fun z => g z • f z) x (2^k * A * B) :=
  hg.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le

lemma exists_bound_near {S : Set E} {q : E × F → G} (hs : IsCompact S)
    (hq : ∀ x ∈ S, ContDiffAt ℝ k q (x,0)) :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ S, ∀ y, ‖y‖ ≤ δ → JBound k q (x,y) C := by
  obtain ⟨C, hC, h⟩ := exists_bound (k := k) (f := q)
    (hs.prod (isCompact_singleton (x := 0))) (by
      rintro ⟨x,y⟩ ⟨hx, (hy : y = 0)⟩
      rw [hy]
      exact hq x hx)

  have hev : ∀ᶠ y in 𝓝 0, ∀ x ∈ S, JBound k q (x,y) (C+1) := by
    apply hs.eventually_forall_of_forall_eventually
    intro x hx
    have hx' := h (x,0) ⟨hx, rfl⟩
    have hn := hx'.cd.continuousAt_jnorm.eventually
      (ge_mem_nhds (hx'.bound.trans_lt (lt_add_one C)))
    exact (continuous_swap.tendsto ((0 : F),x)).eventually
      (((hx'.cd.eventually (by simp)).and hn).mono fun _ hp => JBound.mk hp.1 hp.2)
  obtain ⟨δ, hd, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hev
  exact ⟨δ, hd, C+1, by positivity, fun x hx y hy => he (mem_closedBall_zero_iff.mpr hy) x hx⟩

end JBound
end

namespace Horizon.HJ

open Filter Set Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Redshifted transport on a half-space

Maximum principle, including higher-order and with a small exponential
weight, for a transport operator with positive forward instability.
Used for the horizon equation (VI, OH): linearize Hamilton-Jacobi
between two bounded solutions and control the difference even in
the highest derivative of interest (with a spare derivative). No
initial data needed; boundedness acts as a future boundary condition.

We specialize to a half-space with the time and dimension needed later;
the rate `red` of 1/4 is for Schwarzschild of mass 1.
-/

section

abbrev X := ℝ × (Fin 3 → ℝ)

@[expose] def half : Set X := {x | -0.01 < x.1}

lemma open_half : IsOpen half := isOpen_lt continuous_const continuous_fst

lemma convex_half : Convex ℝ half :=
  (convex_Ioi _).linear_preimage (LinearMap.fst ..)

@[expose] def e : X := (1, 0)

@[expose] def red : ℝ := 1/4

@[expose] def weight (t s : ℝ) := Real.exp (0.01 * (s - t))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Transport along `e + b` with zeroth-order term. -/
@[expose] def adv (b : X → X) (u : X → Y) (x : X) :=
  fderiv ℝ u x (e + b x) - red • u x

private def cone (x : X) := {y : X | ‖y - x‖ ≤ 2 * (y.1 - x.1)}

private lemma cone_time {x y} (h : y ∈ cone x) : x.1 ≤ y.1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) (by norm_num))

private lemma cone_tangent {x y} (hy : y ∈ cone x) {v : X} (hv : ‖v‖ ≤ 2 * v.1) :
    v ∈ posTangentConeAt (cone x) y := by
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change ‖y + t • v - x‖ ≤ 2 * ((y.1 + t * v.1) - x.1)
  rw [add_sub_right_comm]
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact (add_le_add hy (mul_le_mul_of_nonneg_left hv ht.le)).trans (by ring_nf; exact le_rfl)

omit [NormedSpace ℝ Y] in
private lemma max_exists {x : X} {u : X → Y} {M r : ℝ} (hr : 0 < r) (hx : r ≤ ‖u x‖)
    (hc : ContinuousOn u (cone x)) (hb : ∀ y ∈ cone x, ‖u y‖ ≤ M) :
    ∃ y ∈ cone x, r * weight x.1 y.1 ≤ ‖u y‖ ∧
      IsMaxOn (fun z => ‖u z‖ - r * weight x.1 z.1) (cone x) y := by
  let f z := ‖u z‖ - r * weight x.1 z.1
  have hfx : 0 ≤ f x := by
    simpa only [f, weight, sub_self, mul_zero, Real.exp_zero, mul_one, sub_nonneg] using hx
  let K := Metric.closedBall x (200 * (M / r)) ∩ cone x
  have hK : IsCompact K := (isCompact_closedBall ..).inter_right
    (isClosed_le (continuous_id.sub continuous_const).norm
      (continuous_const.mul (continuous_fst.sub continuous_const)))
  have captures z (hz : z ∈ cone x) (h : 0 ≤ f z) : z ∈ K := by
    have hle : Real.exp (0.01 * (z.1 - x.1)) ≤ M / r :=
      (le_div_iff₀' hr).mpr ((sub_nonneg.mp h).trans (hb z hz))
    have h' := (Real.add_one_le_exp _).trans hle
    refine ⟨Metric.mem_closedBall.mpr ?_, hz⟩
    rw [dist_eq_norm]
    exact le_trans hz (by linarith only [h'])
  have hxK := captures x (by simp [cone]) hfx
  have hcf : ContinuousOn f K :=
    (hc.norm.mono inter_subset_right).sub
      ((continuous_const.mul
        ((continuous_const.mul (continuous_fst.sub continuous_const)).rexp)).continuousOn)
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hcf
  have hfy : 0 ≤ f y := hfx.trans (hmax hxK)
  refine ⟨y, hy.2, sub_nonneg.mp hfy, fun z hz => ?_⟩
  exact (le_total (f z) 0).elim (·.trans hfy) fun h => hmax (captures z hz h)

/-- Directional derivative test at the maximum. -/
private lemma max_test {x y : X} {u : X → Y} {r : ℝ}
    (hm : IsMaxOn (fun z => ‖u z‖ - r * weight x.1 z.1) (cone x) y)
    (hd : DifferentiableAt ℝ u y) {v} (hv : v ∈ posTangentConeAt (cone x) y) :
    red * ‖u y‖ - ‖fderiv ℝ u y v - red • u y‖ ≤ r * (weight x.1 y.1 * (0.01 * v.1)) := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (u y)
  change L (u y) = ‖u y‖ at he
  have hle (w : Y) : L w ≤ ‖w‖ :=
    (le_abs_self _).trans ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL))
  have hg : IsMaxOn (fun z => L (u z) - r * weight x.1 z.1) (cone x) y := by
    intro z hz
    simp only [mem_ofPred_eq, he]
    exact (sub_le_sub_right (hle _) _).trans (hm hz)
  have hw := (((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).hasFDerivAt (x := y)).sub_const x.1)
    |>.const_smul (0.01 : ℝ) |>.exp |>.const_smul r
  have hj := hg.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (((L.hasFDerivAt.comp y hd.hasFDerivAt).sub hw).hasFDerivWithinAt) hv

  apply le_trans (b := L (fderiv ℝ u y v)) _ (sub_nonpos.mp hj)
  rw [sub_le_comm, ← he, ← smul_eq_mul, ← map_smul, ← map_sub, norm_sub_rev]
  exact hle _

lemma norm_e : ‖e‖ = 1 := by simp [e, Prod.norm_def]

lemma forward {w : X} (hw : ‖w‖ ≤ 1/4) :
    0 ≤ (e + w).1 ∧ (e + w).1 ≤ 2 ∧ ‖e + w‖ ≤ 2 * (e + w).1 := by
  have h1 := abs_le.mp ((norm_fst_le w).trans hw)
  have hn := norm_add_le e w
  rw [norm_e] at hn
  have : (e + w).1 = 1 + w.1 := rfl
  rw [this]
  constructor
  · linarith only [h1.1]
  constructor
  · linarith only [h1.2]
  · linarith only [h1.1, hn, hw]

lemma compare_value {x : X} {b : X → X} {u : X → Y} {d M : ℝ} (hd : 0 ≤ d)
    (hb : ∀ y : X, x.1 ≤ y.1 → ‖b y‖ ≤ 1/4)
    (hu : ∀ y : X, x.1 ≤ y.1 → DifferentiableAt ℝ u y)
    (hM : ∀ y : X, x.1 ≤ y.1 → ‖u y‖ ≤ M)
    (h : ∀ y : X, x.1 ≤ y.1 → ‖adv b u y‖ ≤ 0.1 * ‖u y‖ + d * weight x.1 y.1) :
    ‖u x‖ ≤ 10 * d := by
  by_contra! hx
  have hr := lt_of_le_of_lt (by positivity : 0 ≤ 10 * d) hx
  obtain ⟨y, hy, hr', hm⟩ := max_exists hr le_rfl
    (fun z hz => (hu z (cone_time hz)).continuousAt.continuousWithinAt)
    (fun z hz => hM z (cone_time hz))
  have ht := cone_time hy
  have hv := forward (hb y ht)
  have hj : (1/4) * ‖u y‖ - ‖adv b u y‖ ≤ ‖u x‖ * weight x.1 y.1 * 0.02 := by
    apply (max_test hm (hu y ht) (cone_tangent hy hv.2.2)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hv.2.1])
      (mul_nonneg hr.le (Real.exp_pos _).le)
  have hw : 0 < weight x.1 y.1 := Real.exp_pos _
  linarith only [mul_pos hr hw, hr', hj, h y ht, mul_lt_mul_of_pos_right hx hw]

@[expose] def duo (u : X → Y) (x : X) := (u x, fderiv ℝ u x)

variable {x : X} {u : X → Y} {b : X → X} {k : ℕ}

lemma duo_bound {M} (hu : JBound (k+1) u x M) : JBound k (duo u) x M :=
  (hu.of_le k.le_succ).prodMk hu.der

lemma jnorm_duo (hu : ContDiffAt ℝ (k+1 : ℕ) u x) :
    jnorm k (duo u) x = jnorm (k+1) u x := by
  have h := duo_bound (JBound.own hu)
  apply le_antisymm h.bound
  have h' := JBound.own h.cd
  exact jnorm_succ'.le.trans (max_le h'.fst.val h'.snd.bound)

/-- Commutator with one derivative. -/
lemma comm_adv (hu : ContDiffAt ℝ 2 u x) (hb : DifferentiableAt ℝ b x) :
    adv b (fderiv ℝ u) x =
      fderiv ℝ (adv b u) x - (fderiv ℝ u x).comp (fderiv ℝ b x) := by
  have du := hu.differentiableAt (by decide)
  have ddu := (hu.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have ha := (ddu.hasFDerivAt.clm_apply (hb.hasFDerivAt.const_add e)).sub
    (du.hasFDerivAt.const_smul red)
  have he : (fderiv ℝ (fderiv ℝ u) x).flip (e + b x) = fderiv ℝ (fderiv ℝ u) x (e + b x) :=
    ContinuousLinearMap.ext fun v => hu.isSymmSndFDerivAt (by simp) v _
  rw [he] at ha
  rw [show fderiv ℝ (adv b u) x = _ from ha.fderiv]
  rw [add_sub_assoc, add_sub_cancel_left]
  rfl

lemma adv_pair {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {w : X → Z}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    adv b (fun y => (u y, w y)) x = (adv b u x, adv b w x) := by
  rw [adv, (hu.hasFDerivAt.prodMk hw.hasFDerivAt).fderiv]
  rfl

lemma adv_sub {w : X → Y} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    adv b (u - w) x = adv b u x - adv b w x := by
  rw [adv, fderiv_sub hu hw, sub_apply, Pi.sub_apply, smul_sub,
    sub_sub_sub_comm]
  rfl

private lemma duo_adv_bound {B Q}
    (hb : JBound (k+1) b x B) (hu : ContDiffAt ℝ (k+1+1 : ℕ) u x)
    (hq : JBound (k+1) (adv b u) x Q) :
    JBound k (adv b (duo u)) x (Q + 2^k * jnorm (k+1) u x * B) := by
  have h := JBound.own (k := k+1) (hu.of_le (Nat.cast_le.mpr (Nat.le_succ _)))
  have comm := h.der.clm_comp hb.der
  apply (((hq.of_le k.le_succ).mono (le_add_of_nonneg_right comm.nonneg)).prodMk
    (hq.der.sub comm)).congr
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le
    (Nat.cast_le.mpr (show 2 ≤ k + 1 + 1 by omega))
  have hb1 := (hb.of_le (show 1 ≤ k + 1 by omega)).cd
  filter_upwards [hu2.eventually (by decide), hb1.eventually (by decide)] with y hy hby
  rw [← comm_adv hy (hby.differentiableAt (by decide))]
  exact adv_pair (hy.differentiableAt (by decide))
    ((hy.fderiv_right (m := 1) le_rfl).differentiableAt (by decide))

/-- Weighted jet comparison. Even order `k` is controlled linearly,
using one spare solution derivative. -/
theorem compare (k : ℕ) :
    ∃ ε > 0, ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {b : X → X} {u : X → Y} {x : X} {d M : ℝ},
      0 ≤ d →
      (∀ y : X, x.1 ≤ y.1 → JBound k b y ε) →
      (∀ y : X, x.1 ≤ y.1 → JBound (k+1) u y M) →
      (∀ y : X, x.1 ≤ y.1 →
        JBound k (adv b u) y (ε * jnorm k u y + d * weight x.1 y.1)) →
      jnorm k u x ≤ 10 * d := by
  induction k with
  | zero =>
    refine ⟨0.1, by norm_num, ?_⟩
    intro Y _ _ b u x d M hd hb hu h
    rw [jnorm_zero]
    refine compare_value hd (fun y hy => (hb y hy).val.trans (by norm_num))
      (fun y hy => (hu y hy).cd.differentiableAt (by decide))
      (fun y hy => (hu y hy).val) fun y hy => ?_
    simpa only [jnorm_zero] using (h y hy).val
  | succ k ih =>
    obtain ⟨η, hη, c⟩ := ih
    let ε := η / (1 + 2^k)
    have heq : η = ε * (1 + 2^k) := (div_mul_cancel₀ _ (by positivity)).symm
    have he : ε ≤ η := div_le_self hη.le (le_add_of_nonneg_right (by positivity))
    refine ⟨ε, by unfold ε; positivity, ?_⟩
    intro Y _ _ b u x d M hd hb hu h
    have eq (y : X) (hy : x.1 ≤ y.1) :=
      jnorm_duo ((hu y hy).of_le (k+1).le_succ).cd
    rw [← eq x le_rfl]
    refine c hd (fun y hy => ((hb y hy).of_le k.le_succ).mono he)
      (fun y hy => duo_bound (hu y hy)) (fun y hy => ?_)
    apply (duo_adv_bound (hb y hy) (hu y hy).cd (h y hy)).mono
    rw [eq y hy, heq]
    exact le_of_eq (by ring)

end

/-!
## Redshifted quasilinear transport existence

We seek a bounded classical solution in the time half-space of
`Du(e+b(x,u)) = red*u + q(x,u)`. Small finite jets of `b,q` suffice;
there is no loss issue beyond a single derivative for compactness.
Approximate invariance under small forward steps by iterating a
discounted Euler operator. Sharp jet composition near translations
makes the unit ball invariant; there is also contraction in C⁰.
-/

section

variable {Y Z : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Unit bounds throughout the half space. -/
@[expose] def UnitJet (k : ℕ) (u : X → Y) :=
  ∀ x ∈ half, JBound k u x 1

/-- Small bounds throughout a unit bundle. -/
@[expose] def Small (k : ℕ) (b : X × Y → Z) (ε : ℝ) :=
  ∀ x ∈ half, ∀ y, ‖y‖ ≤ 1 → JBound k b (x,y) ε

variable {u : X → Y} {b : X × Y → X} {q : X × Y → Y} {k : ℕ} {h ε : ℝ}

lemma UnitJet.of_le {j} (hu : UnitJet k u) (hj : j ≤ k) : UnitJet j u :=
  fun x hx => (hu x hx).of_le hj

lemma UnitJet.duo (hu : UnitJet (k+1) u) : UnitJet k (duo u) :=
  fun x hx => duo_bound (hu x hx)

namespace Small

variable {f : X × Y → Z}

lemma mono {δ} (hf : Small k f ε) (he : ε ≤ δ) : Small k f δ :=
  fun x hx y hy => (hf x hx y hy).mono he

lemma of_le {j} (hf : Small k f ε) (hj : j ≤ k) : Small j f ε :=
  fun x hx y hy => (hf x hx y hy).of_le hj

lemma graph (hf : Small k f ε) (hu : UnitJet k u) {x} (hx : x ∈ half) :
    JBound k (fun x => f (x, u x)) x (jetFactor k 1 * ε) :=
  (hf x hx _ (hu x hx).val).comp_graph (hu x hx)

end Small

private def nextPt (b : X × Y → X) (h : ℝ) (u : X → Y) (x : X) :=
  x + h • (e + b (x, u x))

private def update (b : X × Y → X) (q : X × Y → Y) (h : ℝ) (u : X → Y) (x : X) :=
  (1 - h * red) • u (nextPt b h u x) - h • q (x, u x)

private lemma next_half (hh : 0 ≤ h) (he : ε ≤ 1/4) (hb : Small k b ε)
    (hu : UnitJet k u) {x} (hx : x ∈ half) : nextPt b h u x ∈ half :=
  lt_add_of_lt_of_nonneg hx
    (mul_nonneg hh (forward ((hb x hx _ (hu x hx).val).val.trans he)).1)

private lemma discount (hh : h ∈ Ioc 0 1) : 0 ≤ 1 - h * red := by
  unfold red
  linarith only [hh.2]

private lemma discount_est (hh : h ∈ Ioc 0 1) {A B M : ℝ}
    (hM : 0 ≤ M) (hA : A ≤ 1/16) (hB : B ≤ 1/16) :
    (1 - h * red) * (M + h * (A * M)) + h * (B * M) ≤ (1 - h/8) * M := by
  have := discount hh
  have hh0 := hh.1.le
  calc
    _ ≤ (1 - h * red) * (M + h * ((1/16) * M)) + h * ((1/16) * M) := by gcongr
    _ ≤ _ := by
      unfold red
      linarith only [mul_nonneg (sq_nonneg h) hM]

private lemma eventually_mul (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), A * ε ≤ B :=
  (continuousAt_const.mul continuousAt_id).continuousWithinAt.eventually
    (ge_mem_nhds ((mul_zero _).trans_lt hB))

private lemma preserves (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (k : ℕ) :
    ∃ ε > 0, ε ≤ 1/16 ∧ ∀ {b : X × Y → X} {q : X × Y → Y} {u : X → Y} {h : ℝ},
      Small k b ε → Small k q ε → h ∈ Ioc 0 1 →
      UnitJet k u → UnitJet k (update b q h u) := by
  obtain ⟨C, hC, comp⟩ := JBound.comp_shift_estimate X k
  have hs (s : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s * ε ≤ 1/16 :=
    eventually_mul s (by norm_num)
  let J := jetFactor k 1
  obtain ⟨ε, he, hq', hb'⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/16))).and ((hs J).and (hs (C * J)))).exists
  refine ⟨ε, he.1, he.2, ?_⟩
  intro b q u h hb hq hh hu x hx
  have hy := hu _ (next_half hh.1.le (he.2.trans (by norm_num)) hb hu hx)
  have eq (y : X) : nextPt b h u y = y + h • b (y, u y) + h • e := by
    rw [nextPt, add_comm e, smul_add, add_assoc]
  have hx' : JBound k (fun y => u (nextPt b h u y)) x (1 + C * (h * (J * ε)) * 1) := by
    simp only [eq] at hy ⊢
    exact comp _ ((hb.graph hu hx).scale hh.1.le)
      ((mul_le_of_le_one_left (hb.graph hu hx).nonneg hh.2).trans (hq'.trans (by norm_num))) hy
  apply ((hx'.scale (discount hh)).sub ((hq.graph hu hx).scale hh.1.le)).mono
  calc
    _ = (1 - h * red) * (1 + h * (C * J * ε * 1)) + h * (J * ε * 1) := by
      dsimp only [J]; ring
    _ ≤ 1 := (discount_est hh zero_le_one hb' hq').trans (by linarith only [hh.1])

lemma jlip {S : Set Y} (hc : Convex ℝ S) {f : Y → Z}
    (hf : ∀ y ∈ S, JBound 1 f y ε) {w z : Y} (hw : w ∈ S) (hz : z ∈ S) :
    ‖f w - f z‖ ≤ ε * ‖w - z‖ :=
  hc.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hf y hy).cd.differentiableAt (by decide))
    (fun y hy => (hf y hy).der.val) hz hw

private lemma Small.lip {f : X × Y → Z} (hf : Small 1 f ε)
    {x} (hx : x ∈ half) {w z : Y} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) {M} (hd : ‖w-z‖ ≤ M) :
    ‖f (x,w) - f (x,z)‖ ≤ ε * M := by
  have hc : Convex ℝ (half ×ˢ Metric.closedBall (0 : Y) 1) :=
    convex_half.prod (convex_closedBall 0 1)
  apply (jlip (w := (x,w)) (z := (x,z)) (f := f) hc
    (fun p hp => hf p.1 hp.1 p.2 (mem_closedBall_zero_iff.mp hp.2))
    ⟨hx, mem_closedBall_zero_iff.mpr hw⟩ ⟨hx, mem_closedBall_zero_iff.mpr hz⟩).trans
  refine mul_le_mul_of_nonneg_left ?_ (hf x hx w hw).nonneg
  simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    using hd

private lemma contract {v : X → Y} {M} (he : ε ≤ 1/16)
    (hb : Small 1 b ε) (hq : Small 1 q ε) (hh : h ∈ Ioc 0 1)
    (hu : UnitJet 1 u) (hv : UnitJet 1 v) (hd : ∀ x ∈ half, ‖u x - v x‖ ≤ M) :
    ∀ x ∈ half, ‖update b q h u x - update b q h v x‖ ≤ (1 - h/8) * M := by
  intro x hx
  have hu0 := (hu x hx).val
  have hv0 := (hv x hx).val
  let y := nextPt b h u x
  let z := nextPt b h v x
  have hy : y ∈ half := next_half hh.1.le (he.trans (by norm_num)) hb hu hx
  have hz : z ∈ half := next_half hh.1.le (he.trans (by norm_num)) hb hv hx
  have h1 : ‖u y - v z‖ ≤ M + h * (ε * M) := by
    apply (norm_sub_le_norm_sub_add_norm_sub (u y) (v y) (v z)).trans
    apply add_le_add (hd y hy)
    apply (jlip convex_half hv hy hz).trans
    rw [one_mul]
    simp only [y, z, nextPt, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hh.1.le]
    exact mul_le_mul_of_nonneg_left (hb.lip hx hu0 hv0 (hd x hx)) hh.1.le
  rw [update, update, sub_sub_sub_comm, ← smul_sub, ← smul_sub]
  apply (norm_sub_le ..).trans
  apply le_trans _ (discount_est hh ((norm_nonneg _).trans (hd x hx)) he he)

  rw [norm_smul, norm_smul, Real.norm_of_nonneg (discount hh), Real.norm_of_nonneg hh.1.le]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (discount hh))
    (mul_le_mul_of_nonneg_left (hq.lip hx hu0 hv0 (hd x hx)) hh.1.le)

private lemma approx (hk : 1 ≤ k) (he : ε ≤ 1/16)
    (hb : Small k b ε) (hq : Small k q ε) (hh : h ∈ Ioc 0 1)
    (pres : ∀ {u}, UnitJet k u → UnitJet k (update b q h u)) :
    ∃ u, UnitJet k u ∧ ∀ x ∈ half, ‖update b q h u x - u x‖ ≤ h^2 := by
  have aux (n : ℕ) :
      ∃ u, UnitJet k u ∧ ∀ x ∈ half, ‖update b q h u x - u x‖ ≤ (1-h/8)^n := by
    induction n with
    | zero =>
      have hz : UnitJet k (fun _ => (0 : Y)) :=
        fun _ _ => (JBound.const 0).mono (by simp)
      refine ⟨_, hz, fun x hx => ?_⟩
      rw [sub_zero, pow_zero]
      exact (pres hz x hx).val
    | succ n ih =>
      obtain ⟨u, hu, hd⟩ := ih
      rw [pow_succ']
      exact ⟨_, pres hu, contract he (hb.of_le hk) (hq.of_le hk) hh
        ((pres hu).of_le hk) (hu.of_le hk) hd⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos hh.1 2)
    (sub_lt_self (1 : ℝ) (by linarith only [hh.1] : 0 < h / 8))
  obtain ⟨u, hu, hd⟩ := aux n
  exact ⟨u, hu, fun x hx => (hd x hx).trans hn.le⟩

private lemma limit_eq {L : Filter ℝ} [L.NeBot] (hp : L ≤ 𝓝[>] 0)
    {U : ℝ → X → Y} {x} (hf : TendsCAt 1 L U u x)
    (hb : ContinuousAt b (x, u x)) (hq : ContinuousAt q (x, u x))
    (hr : ∀ᶠ h in L, ‖update b q h (U h) x - U h x‖ ≤ h^2) :
    adv (fun x => b (x, u x)) u x = q (x, u x) := by
  let y h := nextPt b h (U h) x
  let R h := h⁻¹ • (U h (y h) - U h x) - red • U h (y h) - q (x, U h x)
  have h0 : Tendsto (fun h => h) L (𝓝 0) :=
    tendsto_id.mono_right (hp.trans nhdsWithin_le_nhds)
  have hpos : ∀ᶠ h in L, 0 < h := hp self_mem_nhdsWithin
  have hR : Tendsto R L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hpos, hr] with h hh hr
    have eq : h • R h = update b q h (U h) x - U h x := by
      unfold R y update
      rw [smul_sub, smul_sub, smul_inv_smul₀ hh.ne', smul_smul, sub_smul, one_smul]
      abel
    rw [← eq, norm_smul, Real.norm_of_nonneg hh.le, sq] at hr
    exact le_of_mul_le_mul_left hr hh
  have ht : Tendsto (fun h => (x, U h x)) L (𝓝 (x, u x)) :=
    tendsto_const_nhds.prodMk_nhds (hf.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds))
  have hv : Tendsto (fun h => e + b (x, U h x)) L (𝓝 (e + b (x, u x))) :=
    tendsto_const_nhds.add (hb.tendsto.comp ht)
  have hy : Tendsto y L (𝓝 x) := by
    simpa only [zero_smul, add_zero] using! (h0.smul hv).const_add x
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ?_ hR
  have hs := hf.tendsto_slope tendsto_const_nhds hv
    (tendsto_nhdsWithin_iff.mpr ⟨h0, hpos.mono fun _ hh => hh.ne'⟩)
  exact (hs.sub (tendsto_const_nhds.smul (hf.tendsto.comp (tendsto_id.prodMk hy)))).sub
    (hq.tendsto.comp ht)

/-- Solve quasilinear transport in the half-space. -/
theorem transport (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (k : ℕ) (hk : 1 ≤ k) :
    ∃ ε > 0, ∀ {b : X × Y → X} {q : X × Y → Y},
      Small (k+1) b ε → Small (k+1) q ε →
      ∃ u, UnitJet k u ∧ ∀ x ∈ half, adv (fun y => b (y, u y)) u x = q (x, u x) := by
  obtain ⟨ε, he, he', pres⟩ := preserves Y (k+1)
  refine ⟨ε, he, ?_⟩
  intro b q hb hq
  let p := Ultrafilter.of (𝓝[>] (0 : ℝ))
  let L : Filter ℝ := p
  have hp : L ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hh : ∀ᶠ h in L, h ∈ Ioc (0 : ℝ) 1 := hp (Ioc_mem_nhdsGT one_pos)
  obtain ⟨U, hU⟩ := (hh.mono fun h h' => approx (by omega) he' hb hq h' (pres hb hq h')).choice
  let u x := limUnder L (fun h => U h x)
  have hc (x) (hx : x ∈ half) : TendsCAt k L U u x := by
    refine TendsCAt.ascoli (p := p) (B := 1) ?_
    filter_upwards [tendsto_fst.eventually hU,
      tendsto_snd.eventually (open_half.eventually_mem hx)] with z hz hm
    exact ⟨(hz.1 _ hm).cd, (hz.1 _ hm).bound⟩
  have hu : UnitJet k u := by
    intro x hx
    refine ⟨(hc x hx).contDiffAt, le_of_tendsto
      (((hc x hx).tendsto_jnorm le_rfl).comp (tendsto_id.prodMk tendsto_const_nhds)) ?_⟩
    exact hU.mono fun _ hz => ((hz.1.of_le k.le_succ) x hx).bound
  refine ⟨u, hu, fun x hx => ?_⟩
  exact limit_eq hp ((hc x hx).of_le (Nat.cast_le.mpr hk))
    (hb x hx _ (hu x hx).val).cd.continuousAt
    (hq x hx _ (hu x hx).val).cd.continuousAt
    (hU.mono fun _ hz => hz.2 x hx)

end

/-!
## Redshifted Hamilton-Jacobi

Solve `Du(e) - red*u = F(x, u, Du)` (bounded future solution).
Here `F` is small including derivatives. Solve the usual prolonged
system for `(u,p)` and enforce contact by the comparison estimate.
We include stability with an exponential weight on forcing
differences in high jets.
-/

section

open ContinuousLinearMap

abbrev Mom := X →L[ℝ] ℝ
abbrev Phase := ℝ × Mom
abbrev State := X × Phase

structure Solves (k : ℕ) (F : State → ℝ) (u : X → ℝ) : Prop where
  unit : UnitJet k u
  eqn : ∀ x ∈ half, fderiv ℝ u x e - red * u x = F (x, duo u x)

variable {F : State → ℝ} {k : ℕ} {ε : ℝ} {u : X → ℝ}

section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma dim_dual : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq]
  exact Subspace.dual_finrank_eq

private def bidual : E ≃ₗᵢ[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := by
  let f : E →ₗᵢ[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := NormedSpace.inclusionInDoubleDualLi ℝ
  exact LinearIsometryEquiv.ofSurjective f
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by rw [dim_dual, dim_dual])).mp f.injective)

end

private lemma restrict_bound {E Y Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → (Y →L[ℝ] ℝ)} {x} (hf : JBound k f x ε)
    (i : Z →L[ℝ] Y) (hi : ‖i‖ ≤ 1) :
    JBound k (fun y => (f y).comp i) x ε := by
  refine hf.clm ((compL ℝ Z Y ℝ).flip i) ?_
  apply opNorm_le_bound _ zero_le_one
  exact fun g => (opNorm_comp_le ..).trans
    ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans (mul_comm _ _).le)

abbrev Cov := State →L[ℝ] ℝ

private def base (L : Cov) : Mom := L.comp (inl ..)
private def valPart (L : Cov) : ℝ →L[ℝ] ℝ := (L.comp (inr ..)).comp (inl ..)
/-- Negative coefficient of momentum. -/
private def drift (L : Cov) : X :=
  -(bidual X).symm ((L.comp (inr ..)).comp (inr ..))

private lemma drift_eq (L : Cov) (p : Mom) :
    p (drift L) = - L (0, 0, p) := by
  rw [drift, map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun
    ((bidual X).apply_symm_apply ((L.comp (inr ..)).comp (inr ..))) p)

private lemma components (L : Cov) (v : X) (a : ℝ) (p : Mom) :
    L (v, a, p) = base L v + valPart L a - p (drift L) := by
  rw [drift_eq, sub_neg_eq_add]
  change _ = L (v, 0) + L (0, a, 0) + _
  rw [← map_add, ← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f : E → Cov}

private lemma valPart_bound (hf : JBound k f x ε) :
    JBound k (fun y => valPart (f y)) x ε :=
  restrict_bound (restrict_bound hf _ (norm_inr_le_one ..)) _ (norm_inl_le_one ..)

private lemma drift_bound (hf : JBound k f x ε) :
    JBound k (fun y => drift (f y)) x ε :=
  ((restrict_bound (restrict_bound hf _ (norm_inr_le_one ..)) _ (norm_inr_le_one ..)).clm _
    (bidual X).symm.toLinearIsometry.norm_toContinuousLinearMap_le).neg

end

private def b (F : State → ℝ) (s : State) := drift (fderiv ℝ F s)

private def q (F : State → ℝ) (s : State) : Phase :=
  (F s + s.2.2 (b F s),
    base (fderiv ℝ F s) + (valPart (fderiv ℝ F s)).comp s.2.2)

private lemma b_small (h : Small (k+1) F ε) : Small k (b F) ε :=
  fun x hx y hy => drift_bound (h x hx y hy).der

private lemma q_small (h : Small (k+1) F ε) :
    Small k (q F) (ε + 2^k * 2 * ε) := by
  intro x hx y hy
  have hf := h x hx y hy
  have hp : JBound k (fun s : State => s.2.2) (x,y) 2 := by
    have hk := JBound.subtract (k := k) (x := (x,y))
    rw [← one_add_one_eq_two (R := ℝ)]
    apply (hk.snd.add ((JBound.const y).mono hy)).snd.congr
    exact Eventually.of_forall fun s => congrArg Prod.snd (sub_add_cancel s.2 y).symm
  have hm := restrict_bound hf.der _ (norm_inl_le_one ..)
  exact ((hf.of_le k.le_succ).add (hp.clm_apply (b_small h x hx y hy))).prodMk
    ((hm.add ((valPart_bound hf.der).clm_comp hp)).mono (by exact le_of_eq (by ring)))

section Contact

/-- Contact defect transport. -/
private lemma defect {p : X → Mom} {x} {β : X → X}
    (hu : ContDiffAt ℝ 2 u x) (hp : DifferentiableAt ℝ p x)
    (hb : DifferentiableAt ℝ β x) (hf : DifferentiableAt ℝ F (x, u x, p x))
    (hbv : β x = b F (x, u x, p x))
    (he : adv β u =ᶠ[𝓝 x] fun y => F (y, u y, p y) + p y (β y))
    (he' : adv β p x = (q F (x, u x, p x)).2) :
    adv β (fderiv ℝ u - p) x =
      (valPart (fderiv ℝ F (x, u x, p x))).comp (fderiv ℝ u x - p x) -
      (fderiv ℝ u x - p x).comp (fderiv ℝ β x) := by
  have du := hu.differentiableAt (by decide)
  have ddu := (hu.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have dh := ((hf.hasFDerivAt.comp x
    ((hasFDerivAt_id ..).prodMk (du.hasFDerivAt.prodMk hp.hasFDerivAt))).add
    (hp.hasFDerivAt.clm_apply hb.hasFDerivAt)).congr_of_eventuallyEq he
  rw [adv_sub ddu hp, comm_adv hu hb, dh.fderiv, he']
  refine ContinuousLinearMap.ext fun v => ?_
  let L := fderiv ℝ F (x, u x, p x)
  let a := fderiv ℝ u x
  let w := fderiv ℝ β x v
  let r := fderiv ℝ p x v
  change L (v, a v, r) + (p x w + r (β x)) - a w -
      (base L v + valPart L (p x v)) =
    valPart L (a v - p x v) - (a w - p x w)
  change β x = drift L at hbv
  rw [hbv, components L, map_sub]
  abel

private lemma realize (hk : 2 ≤ k)
    (h : Small 2 F ε) (he : ε ≤ 0.05) (he' : jetFactor 1 1 * ε ≤ 0.05)
    {U : X → Phase} (hU : UnitJet k U)
    (hEq : ∀ x ∈ half, adv (fun y => b F (y, U y)) U x = q F (x, U x)) :
    Solves k F (fun x => (U x).1) := by
  let u x := (U x).1
  let p x := (U x).2
  let β x := b F (x, U x)
  let r := fderiv ℝ u - p
  have hu : UnitJet k u := fun x hx => (hU x hx).fst
  have hu' := hu.of_le hk
  have hp : UnitJet 1 p := fun x hx => (hU.of_le (by omega) x hx).snd
  have hr (x) (hx : x ∈ half) : JBound 1 r x (1 + 1) :=
    (hu' x hx).der.sub (hp x hx)
  have eq (x) (hx : x ∈ half) : (adv β u x, adv β p x) = q F (x, U x) := by
    rw [← adv_pair ((hu' x hx).cd.differentiableAt (by decide))
      ((hp x hx).cd.differentiableAt (by decide))]
    exact hEq x hx
  have hb {x} (hx : x ∈ half) : JBound 1 β x 0.05 :=
    ((b_small h).graph (hU.of_le (by omega)) hx).mono he'
  have hf (x) (hx : x ∈ half) : ‖adv β r x‖ ≤ 0.1 * ‖r x‖ := by
    have hh := h x hx _ (hU x hx).val
    unfold r
    rw [defect (hu' x hx).cd ((hp x hx).cd.differentiableAt (by decide))
      ((hb hx).cd.differentiableAt (by decide))
      (F := F) (hh.cd.differentiableAt (by decide)) rfl
      ((open_half.eventually_mem hx).mono fun y hy => congrArg Prod.fst (eq y hy))
      (congrArg Prod.snd (eq x hx))]
    apply (norm_sub_le ..).trans
    calc
      _ ≤ 0.05 * ‖r x‖ + ‖r x‖ * 0.05 :=
        add_le_add
          ((opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_right
            ((valPart_bound hh.der).val.trans he) (norm_nonneg _)))
          ((opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (hb hx).der.val (norm_nonneg _)))
      _ = 0.1 * ‖r x‖ := by ring
  refine ⟨hu, fun x hx => ?_⟩
  have hxy (y : X) (hy : x.1 ≤ y.1) : y ∈ half := lt_of_lt_of_le hx hy
  have hd : fderiv ℝ u x = p x := by
    apply sub_eq_zero.mp
    change r x = 0
    apply norm_le_zero_iff.mp
    rw [← mul_zero (10 : ℝ)]
    refine compare_value le_rfl (fun y hy => (hb (hxy y hy)).val.trans (by norm_num))
      (fun y hy => (hr y (hxy y hy)).cd.differentiableAt (by decide))
      (fun y hy => (hr y (hxy y hy)).val) fun y hy => ?_
    rw [zero_mul, add_zero]
    exact hf y (hxy y hy)
  change fderiv ℝ u x e - red * u x = F (x, u x, fderiv ℝ u x)
  have heq : fderiv ℝ u x (e + β x) - red * u x = F (x, u x, p x) + p x (β x) :=
    congrArg Prod.fst (eq x hx)
  rw [hd, map_add, add_sub_right_comm] at heq
  rw [hd]
  exact add_right_cancel heq

end Contact

theorem solve (k : ℕ) (hk : 2 ≤ k) :
    ∃ ε > 0, ∀ {F : State → ℝ}, Small (k+2) F ε → ∃ u, Solves k F u := by
  obtain ⟨δ, hd, h⟩ := transport Phase k (by omega)
  have hr : 0 < (0.05 : ℝ) := by norm_num
  obtain ⟨ε, ⟨he, he'⟩, hj, hq⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min hd hr))).and
      ((eventually_mul (jetFactor 1 1) hr).and
        (eventually_mul (1 + 2^(k+1)*2) hd))).exists
  refine ⟨ε, he, fun {F} hf => ?_⟩
  rw [add_mul, one_mul] at hq
  obtain ⟨U, hU, heq⟩ := h ((b_small hf).mono (le_min_iff.mp he').1)
    ((q_small hf).mono hq)
  exact ⟨_, realize hk (hf.of_le (by omega)) (le_min_iff.mp he').2 hj hU heq⟩

variable {G : State → ℝ} {v : X → ℝ}

private def slope (F : State → ℝ) (u v : X → ℝ) (x : X) :=
  segDeriv F (x, duo v x) (x, duo u x)

private lemma linearize (hf : Small (k+1) F ε)
    (hu : Solves (k+1) F u) (hv : Solves (k+1) G v) {x} (hx : x ∈ half) :
    JBound k (slope F u v) x (jetFactor k 1 * ε) ∧
    adv (fun y => drift (slope F u v y)) (u-v) x =
      valPart (slope F u v x) (u x - v x) + (F-G) (x, duo v x) := by
  have seg : ∀ z ∈ segment ℝ (x, duo v x) (x, duo u x), JBound (k+1) F z ε := by
    have hc := convex_half.prod (convex_closedBall (0 : Phase) 1)
    intro z hz
    have hm := hc.segment_subset ⟨hx, mem_closedBall_zero_iff.mpr (hv.unit.duo x hx).val⟩
      ⟨hx, mem_closedBall_zero_iff.mpr (hu.unit.duo x hx).val⟩ hz
    exact hf _ hm.1 _ (mem_closedBall_zero_iff.mp hm.2)
  constructor
  · exact JBound.seg_center (hv.unit.duo x hx).center_graph
      (hu.unit.duo x hx).center_graph seg

  have hs : slope F u v x (x - x, u x - v x, fderiv ℝ u x - fderiv ℝ v x) =
      F (x, duo u x) - F (x, duo v x) := by
    refine segDeriv_apply_sub (u := (x, duo v x)) (v := (x, duo u x)) ?_
    exact fun z hz => ((seg z hz).of_le (show 1 ≤ k+1 by omega)).cd
  rw [sub_self, components, map_zero, zero_add] at hs
  have du := ((hu.unit x hx).of_le (show 1 ≤ k+1 by omega)).cd.differentiableAt (by decide)
  have dv := ((hv.unit x hx).of_le (show 1 ≤ k+1 by omega)).cd.differentiableAt (by decide)
  rw [adv, fderiv_sub du dv, map_add, add_sub_right_comm,
    sub_apply, Pi.sub_apply, smul_eq_mul, mul_sub, sub_sub_sub_comm,
    hu.eqn x hx, hv.eqn x hx, Pi.sub_apply, sub_eq_iff_eq_add.mp hs]

  abel

/-- One-sided stability: smallness of `F` and bounds on `F-G` evaluated
at the second solution suffice. -/
theorem stable (k : ℕ) :
    ∃ ε > 0, ∀ {F G : State → ℝ} {u v : X → ℝ},
      Small (k+1) F ε → Solves (k+1) F u → Solves (k+1) G v →
      ∀ {x} {d : ℝ}, x ∈ half → 0 ≤ d →
      (∀ y : X, x.1 ≤ y.1 →
        JBound k (fun z => (F-G) (z, duo v z)) y (d * weight x.1 y.1)) →
      JBound k (u-v) x (10 * d) := by
  obtain ⟨δ, hδ, c⟩ := compare k
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, he, he1, he2⟩ := (hpos.and ((eventually_mul (jetFactor k 1) hδ).and
    (eventually_mul (2^k * jetFactor k 1) hδ))).exists
  refine ⟨ε, he, ?_⟩
  rw [mul_assoc] at he2
  intro F G u v hf hu hv x d hx hd hm
  have hy (y : X) (ht : x.1 ≤ y.1) : y ∈ half := lt_of_lt_of_le hx ht
  have hw (y : X) (ht : x.1 ≤ y.1) : JBound (k+1) (u-v) y (1+1) :=
    (hu.unit y (hy y ht)).sub (hv.unit y (hy y ht))
  refine ⟨((hw x le_rfl).of_le k.le_succ).cd, c (b := fun z => drift (slope F u v z))
    hd (fun y ht => (drift_bound (linearize hf hu hv (hy y ht)).1).mono he1) hw ?_⟩
  intro y ht
  have hm0 := hy y ht
  have hval := (valPart_bound (linearize hf hu hv hm0).1).clm_apply
    (JBound.own (((hw y ht).of_le k.le_succ).cd))
  refine ((hval.mono (mul_le_mul_of_nonneg_right he2 (jnorm_nonneg ..))).add (hm y ht)).congr ?_
  exact (open_half.eventually_mem hm0).mono fun _ hz => (linearize hf hu hv hz).2

end

/-!
## Hamilton-Jacobi near a double zero

For the graph equation on the cylinder the flux in Schwarzschild,
after separating off the redshift term, has a **double zero** on
the zero section. The actual flux is close in finite jets. Rescale
the unknown so the whole flux is small, and apply the redshifted
solution and comparison theorems.
-/

section

/-- Unscaled equation. -/
structure Tiny (k : ℕ) (a : ℝ) (F : State → ℝ) (u : X → ℝ) : Prop where
  jet : ∀ x ∈ half, JBound k u x a
  eqn : ∀ x ∈ half, fderiv ℝ u x e - red * u x = F (x, duo u x)

section Scaling

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Bounds on a phase bundle. -/
@[expose] def OnBundle (k : ℕ) (σ : ℝ) (F : X × P → ℝ) (C : ℝ) :=
  ∀ x ∈ half, ∀ y, ‖y‖ ≤ σ → JBound k F (x,y) C

private def stretch (a : ℝ) (s : X × P) : X × P := (s.1, a • s.2)

private def scaled (a : ℝ) (F : X × P → ℝ) (s : X × P) :=
  a⁻¹ • F (stretch a s)

variable {F G : X × P → ℝ} {k : ℕ} {a σ C : ℝ} {x : X} {y : P}

private lemma stretch_bound (ha : a ∈ Icc (0 : ℝ) 1) (hy : ‖y‖ ≤ 1) :
    JBound k (fun s => stretch a s - (x,0)) (x,y) 1 := by
  have h := (JBound.subtract (k := k) (x := (x,y))).fst
  have h' := (JBound.proj₂ (p := (x,y)) (k := k) le_rfl hy).scale ha.1
  exact (h.prodMk (h'.mono ((mul_one _).le.trans ha.2))).congr
    (.of_forall fun _ => Prod.ext rfl (sub_zero _))

private lemma stretch_norm (ha : 0 ≤ a) (hy : ‖y‖ ≤ 1) : ‖a • y‖ ≤ a := by
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact mul_le_of_le_one_right ha hy

private lemma fiber_convex (x : X) (a : ℝ) :
    Convex ℝ ({x} ×ˢ Metric.closedBall (0 : P) a) :=
  (convex_singleton _).prod (convex_closedBall _ _)

private lemma scaled_bound (ha : a ∈ Ioc (0 : ℝ) 1)
    (h : OnBundle k a F C) : Small k (scaled a F) (a⁻¹ * (jetFactor k 1 * C)) :=
  fun _ hx _ hy => (JBound.comp_center (f := stretch a)
    (h _ hx _ (stretch_norm ha.1.le hy)) _ (stretch_bound ⟨ha.1.le, ha.2⟩ hy)).scale
      (inv_nonneg.mpr ha.1.le)

private lemma derivative_small (ha : a ∈ Icc (0 : ℝ) 1)
    (h : OnBundle (k+2) a F C) (hz : ∀ x ∈ half, fderiv ℝ F (x,0) = 0)
    (hx : x ∈ half) (hy : ‖y‖ ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 a) :
    JBound k (fun s => fderiv ℝ F (stretch r s)) (x,y)
      (2^k * (jetFactor k 1 * C) * a) := by
  have hb (p : X × P) (hp : p ∈ segment ℝ (stretch 0 (x,y)) (stretch r (x,y))) :
      JBound (k+1) (fderiv ℝ F) p C := by
    have h0 : ‖(0 : ℝ) • y‖ ≤ a := by simpa only [zero_smul, norm_zero] using ha.1
    have hc := (fiber_convex x a).segment_subset (x := stretch 0 (x,y)) (y := stretch r (x,y))
      ⟨rfl, mem_closedBall_zero_iff.mpr h0⟩
      ⟨rfl, mem_closedBall_zero_iff.mpr ((stretch_norm hr.1 hy).trans hr.2)⟩ hp
    exact (h p.1 ((show p.1 = x from hc.1) ▸ hx) p.2
      (mem_closedBall_zero_iff.mp hc.2)).der
  have hd : JBound k (fun s => stretch r s - stretch 0 s) (x,y) a := by
    have hr' := (JBound.proj₂ (p := (x,y)) (k := k) le_rfl hy).scale hr.1
    apply ((JBound.zero.mono ha.1).prodMk (hr'.mono ((mul_one _).le.trans hr.2))).congr
    exact .of_forall fun _ => by simp only [stretch, zero_smul, Prod.mk_sub_mk, sub_self, sub_zero]

  apply (JBound.seg_difference (f := stretch 0) (g := stretch r)
    (stretch_bound (left_mem_Icc.mpr zero_le_one) hy)
    (stretch_bound ⟨hr.1, hr.2.trans ha.2⟩ hy) hb hd).congr
  filter_upwards [continuousAt_fst.eventually (open_half.eventually_mem hx)] with s hs
  have e : stretch 0 s = (s.1,0) := by rw [stretch, zero_smul]
  rw [e, hz _ hs, sub_zero]

private lemma scaled_double (ha : a ∈ Ioc (0 : ℝ) 1)
    (h : OnBundle (k+2) a F C)
    (hz : ∀ x ∈ half, F (x,0) = 0 ∧ fderiv ℝ F (x,0) = 0) :
    Small k (scaled a F) ((2^k * (2^k * (jetFactor k 1 * C))) * a) := by
  intro x hx y hy
  let f (s : X × P) : X × P := (s.1,0)
  have he (s : X × P) (t : ℝ) :
      AffineMap.lineMap (f s) (stretch a s) t = stretch (t*a) s := by
    simp only [f, stretch, AffineMap.lineMap_apply_module', Prod.mk_sub_mk, sub_self,
      sub_zero, Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, add_zero, smul_smul]
  have ht' {t} (ht : t ∈ Icc (0 : ℝ) 1) : t * a ∈ Icc 0 a :=
    ⟨mul_nonneg ht.1 ha.1.le, mul_le_of_le_one_left ha.1.le ht.2⟩
  have hb {t} (ht : t ∈ Icc (0 : ℝ) 1) :=
    h x hx _ ((stretch_norm (ht' ht).1 hy).trans (ht' ht).2)
  have hj : JBound k (fun s => segDeriv F (f s) (stretch a s)) (x,y)
      (2^k * (jetFactor k 1 * C) * a) := by
    simp only [segDeriv, he]
    apply JBound.integral (f := fun p => fderiv ℝ F (stretch (p.2*a) p.1))
    · intro t ht
      exact ((hb ht).der.of_le k.le_succ).cd.comp ((x,y),t)
        (contDiffAt_fst.fst.prodMk
          ((contDiffAt_snd.mul contDiffAt_const).smul contDiffAt_fst.snd))
    · exact fun t ht => (derivative_small ⟨ha.1.le, ha.2⟩ h
        (fun w hw => (hz w hw).2) hx hy (ht' ht)).bound
  have hid := JBound.seg_identity (f := f) (g := stretch a) (x := (x,y)) (H := F)
    (continuousAt_fst.prodMk_nhds continuousAt_const)
    (continuousAt_fst.prodMk ((continuousAt_const (y := a)).smul continuousAt_snd)) (by
      rw [segment_eq_image_lineMap]
      rintro _ ⟨t, ht, rfl⟩
      rw [he]
      exact ((hb ht).of_le (show 1 ≤ k+2 by omega)).cd)
  have hh := hj.clm_apply ((JBound.zero.mono zero_le_one).prodMk (JBound.proj₂ le_rfl hy))
  rw [mul_one, ← mul_assoc] at hh
  apply hh.congr
  filter_upwards [hid, continuousAt_fst.eventually (open_half.eventually_mem hx)]
    with s hs hsh
  have e : stretch a s - f s = a • (0, s.2) := by
    simp only [stretch, f, Prod.mk_sub_mk, sub_self, sub_zero, Prod.smul_mk, smul_zero]
  rw [show F (f s) = 0 from (hz s.1 hsh).1, sub_zero, e, map_smul] at hs
  rw [scaled, hs, inv_smul_smul₀ ha.1.ne']

end Scaling

variable {F : State → ℝ} {k : ℕ} {a σ C : ℝ}
variable {u v : X → ℝ}

private lemma scaled_iff (ha : 0 < a) (hk : 1 ≤ k) :
    Solves k (scaled a F) u ↔ Tiny k a F (a • u) := by
  have back (h : Tiny k a F (a • u)) : UnitJet k u := by
    intro x hx
    have hh : JBound k (a⁻¹ • a • u) x (a⁻¹ * a) :=
      (h.jet x hx).scale (inv_nonneg.mpr ha.le)
    rwa [inv_smul_smul₀ ha.ne', inv_mul_cancel₀ ha.ne'] at hh
  have eqn (hu : UnitJet k u) (x) (hx : x ∈ half) :
      fderiv ℝ u x e - red * u x = scaled a F (x, duo u x) ↔
      fderiv ℝ (a • u) x e - red * (a • u) x = F (x, duo (a • u) x) := by
    have hd := (hu.of_le hk x hx).cd.differentiableAt (by decide)
    rw [scaled, duo, duo, fderiv_const_smul hd, smul_apply, Pi.smul_apply]
    change (_ = a⁻¹ * _ ↔ a * _ - red * (a * _) = _)
    rw [mul_left_comm red a (u x), ← mul_sub]
    exact eq_inv_mul_iff_mul_eq₀ ha.ne'
  exact ⟨fun h => ⟨fun x hx => ((h.unit x hx).scale ha.le).mono (mul_one _).le,
      fun x hx => (eqn h.unit x hx).mp (h.eqn x hx)⟩,
    fun h => ⟨back h, fun x hx => (eqn (back h) x hx).mpr (h.eqn x hx)⟩⟩

/-- Output estimate against any other tiny solution. -/
@[expose] def Stable (k : ℕ) (a C : ℝ) (F : State → ℝ) (u : X → ℝ) : Prop :=
  ∀ {G v}, Tiny (k+1) a G v →
    ∀ {x} {d : ℝ}, x ∈ half → 0 ≤ d →
    (∀ y : X, x.1 ≤ y.1 → ∀ p, ‖p‖ ≤ a → JBound k (F-G) (y,p) (d * weight x.1 y.1)) →
    JBound k (u-v) x (C*d)

private lemma transfer (k : ℕ) :
    ∃ ε > 0, ∃ C > 0, ∀ {a}, a ∈ Ioc (0 : ℝ) 1 →
      ∀ {F u}, Small (k+1) (scaled a F) ε →
      Solves (k+1) (scaled a F) u → Stable k a C F (a • u) := by
  let J := jetFactor k 1
  have hJ : 0 < J := jetFactor_pos ..
  obtain ⟨ε, he, st⟩ := stable k
  refine ⟨ε, he, 10 * J, by positivity, ?_⟩
  intro a ha F u hf hu G w hw x d hx hd hm
  let v := a⁻¹ • w
  have hvw : a • v = w := smul_inv_smul₀ ha.1.ne' _
  have hv : Solves (k+1) (scaled a G) v :=
    (scaled_iff ha.1 (by omega)).mpr (by rwa [hvw])
  have hm' (y : X) (ht : x.1 ≤ y.1) :
      JBound k (fun z => (scaled a F - scaled a G) (z, duo v z)) y
        (a⁻¹ * (J*d) * weight x.1 y.1) := by
    have hy : y ∈ half := lt_of_lt_of_le hx ht
    have hp := ((hv.unit.duo y hy).scale ha.1.le).mono (mul_one _).le
    have hh := (hm y ht _ hp.val).comp_graph (hp.mono ha.2)
    rw [mul_assoc, mul_assoc]
    apply (hh.scale (inv_nonneg.mpr ha.1.le)).congr
    exact .of_forall fun z => (smul_sub a⁻¹ (F _) (G _)).symm
  have h0 : 0 ≤ a⁻¹ * (J*d) :=
    mul_nonneg (inv_nonneg.mpr ha.1.le) (mul_nonneg hJ.le hd)
  have hh : JBound k (a • (u - v)) x (a * (10 * (a⁻¹ * (J*d)))) :=
    (st hf hu hv hx h0 hm').scale ha.1.le
  rwa [smul_sub, hvw, mul_left_comm a, mul_inv_cancel_left₀ ha.1.ne', ← mul_assoc] at hh

/-- Robust tiny solutions. `ref` is the residual flux at Schwarzschild.
The phase radius `a` is fixed first; then the allowable perturbation `δ`. -/
theorem near_double (k : ℕ) (hk : 1 ≤ k) (hσ : 0 < σ)
    {ref : State → ℝ} (hr : OnBundle (k+5) σ ref C)
    (hz : ∀ x ∈ half, ref (x,0) = 0 ∧ fderiv ℝ ref (x,0) = 0) :
    ∃ a ∈ Ioc 0 σ, ∃ δ > 0, ∃ K > 0, ∀ F, OnBundle (k+3) a (F-ref) δ →
      ∃ u, Tiny (k+1) a F u ∧ Stable k a K F u := by
  obtain ⟨ε, he, so⟩ := solve (k+1) (by omega)
  obtain ⟨ε', he', K, hK, st⟩ := transfer k
  let J := jetFactor (k+3) 1
  have hpos : 0 < min ε ε' / 2 := half_pos (lt_min he he')
  obtain ⟨a, ⟨ha, ha'⟩, ha''⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min hσ one_pos))).and
      (eventually_mul (2^(k+3) * (2^(k+3) * (J*C))) hpos)).exists
  obtain ⟨haσ, ha1⟩ := le_min_iff.mp ha'
  have hI : a ∈ Ioc (0 : ℝ) 1 := ⟨ha, ha1⟩
  have h0 : Small (k+3) (scaled a ref) (min ε ε' / 2) :=
    (scaled_double hI (fun x hx y hy => hr x hx y (hy.trans haσ)) hz).mono ha''

  obtain ⟨δ, hd, hd'⟩ :=
    ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
      (eventually_mul (a⁻¹ * J) hpos)).exists
  refine ⟨a, ⟨ha, haσ⟩, δ, hd, K, hK, fun F hf => ?_⟩
  rw [mul_assoc] at hd'
  have h1 := (scaled_bound hI hf).mono hd'
  have h2 : Small (k+3) (scaled a F) (min ε ε') := by
    intro x hx y hy
    apply (((h1 x hx y hy).add (h0 x hx y hy)).mono (add_halves _).le).congr
    exact .of_forall fun s => by simp only [scaled, ← smul_add, Pi.sub_apply, sub_add_cancel]
  obtain ⟨u, hu⟩ := so (h2.mono (min_le_left ..))
  exact ⟨_, (scaled_iff ha (by omega)).mp hu, st hI
    ((h2.of_le (by omega)).mono (min_le_right ..)) hu⟩

end

end Horizon.HJ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

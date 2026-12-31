module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Wave
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Jacobi
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Carrier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Transport on the central ray

Suppose the real matrix part has good propagation in one direction.
Combining this with the
half-density estimate gives a directional right inverse preserving
`decay`. Also, solutions approximate to order r agree with exact
transport up to order r if seeded this closely.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
  Stabilization.Branching.Rig.Probe.Gaussian.BJ
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced
open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! Variation estimates on open lanes. -/

section

namespace Variation
open SmoothBranching.Micro.Extensions

open SmoothBranching.Micro
variable {ι : Type} [Fintype ι]

open scoped SmoothBranching.FastInstances.Normed
variable {R : ℝ → Matrix ι ι ℝ} {c : ℝ → ℂ} {f v : ℝ → ι → ℂ} {s t : ℝ} {I : Set ℝ}

lemma mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v w : ℝ → E}
    (h : ∀ g ∈ uIcc s t, HasDerivAt v (w g) g) :
    ∃ g ∈ uIcc s t, ‖v t - v s‖ ≤ ‖w g‖ * |t - s| := by
  wlog he : s ≤ t generalizing s t
  · rw [uIcc_comm, norm_sub_rev, abs_sub_comm]
    exact this (uIcc_comm t s ▸ h) (not_le.mp he).le
  obtain rfl | hs := he.eq_or_lt
  · exact ⟨s, left_mem_uIcc, by simp⟩
  rw [uIcc_of_le he] at h ⊢
  obtain ⟨L, hn, heq⟩ := exists_dual_vector'' ℝ (v t - v s)
  obtain ⟨g, hg, eq⟩ := exists_hasDerivAt_eq_slope (fun u => L (v u)) (fun u => L (w u)) hs
    (L.continuous.comp_continuousOn (fun _ hx => (h _ hx).continuousAt.continuousWithinAt))
    (fun _ hx => L.hasFDerivAt.comp_hasDerivAt _ (h _ (Ioo_subset_Icc_self hx)))
  refine ⟨g, Ioo_subset_Icc_self hg, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hs), ← div_le_iff₀ (sub_pos.mpr hs)]
  rw [← map_sub, heq, RCLike.ofReal_real_eq_id, id_eq] at eq
  rw [← eq]
  exact (le_abs_self _).trans (L.le_of_opNorm_le hn _ |>.trans_eq (one_mul _))

lemma upper_endpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E}
    (op : IsOpen I) (pc : IsPreconnected I) (hf : ContinuousOn f I)
    (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivAt (fun u => ∫ g in s..u, f g) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (pc.ordConnected.uIcc_subset hs ht)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter op t ht) (hf.continuousAt (op.mem_nhds ht))

structure Regular (I : Set ℝ) (R : ℝ → Matrix ι ι ℝ) (c : ℝ → ℂ) : Prop where
  op : IsOpen I
  pc : IsPreconnected I
  matrix : ContinuousOn R I
  scalar : ContinuousOn c I

def Sol (R : ℝ → Matrix ι ι ℝ) (c : ℝ → ℂ) (f v : ℝ → ι → ℂ) (t : ℝ) : Prop :=
  HasDerivAt v (cx (R t) *ᵥ v t + c t • v t + f t) t

lemma Sol.sub {v' f' : ℝ → ι → ℂ} (h : Sol R c f v t) (h' : Sol R c f' v' t) :
    Sol R c (f - f') (v - v') t := by
  unfold Sol at *
  refine (HasDerivAt.sub h h').congr_deriv ?_
  simp only [Pi.sub_apply, Matrix.mulVec_sub, smul_sub]
  abel

lemma Regular.solve (h : Regular I R c) (hf : ContinuousOn f I) (hs : s ∈ I) (v₀ : ι → ℂ) :
    ∃ v, v s = v₀ ∧ ∀ t ∈ I, Sol R c f v t := by
  have hM : ContinuousOn (fun t => cmatVecL (cx (R t)) +
      c t • ContinuousLinearMap.id ℝ (ι → ℂ)) I :=
    (cmatVecL.continuous.comp_continuousOn (cxL.continuous.comp_continuousOn h.matrix)).add
      (h.scalar.smul continuousOn_const)
  obtain ⟨v, hv, hv'⟩ := exists_linear_ode h.pc hM hf hs v₀
  exact ⟨v, hv, fun t ht => (hv' t ht).hasDerivAt (h.op.mem_nhds ht)⟩

lemma Regular.solve_on (h : Regular I R c) {a b : ℝ} (sub : Icc a b ⊆ I)
    (hf : ContinuousOn f (Icc a b)) (hs : s ∈ Icc a b) (v₀ : ι → ℂ) :
    ∃ v, v s = v₀ ∧ ∀ t ∈ Icc a b, Sol R c f v t := by
  have hc : Continuous (IccExtend (hs.1.trans hs.2) ((Icc a b).domRestrict f)) :=
    hf.domRestrict.comp continuous_projIcc
  obtain ⟨v, hv, hv'⟩ := h.solve hc.continuousOn (sub hs) v₀
  refine ⟨v, hv, fun t ht => ?_⟩
  specialize hv' t (sub ht)
  unfold Sol at hv'
  rw [IccExtend_of_mem _ _ ht] at hv'
  exact hv'

variable [DecidableEq ι]

lemma mvt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E}
    (pc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (h : ∀ g ∈ I, HasDerivAt v 0 g) :
    v s = v t := by
  obtain ⟨_, _, hw⟩ := mvt (fun g hg => h g (pc.ordConnected.uIcc_subset hs ht hg))
  rw [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hw
  exact hw.symm

lemma transpose_reciprocity (op : IsOpen I) (pc : IsPreconnected I)
    (h : ContinuousOn R I) (hs : s ∈ I) (ht : t ∈ I) :
    ampAlong (fun u => -(R u)ᵀ) t s = (ampAlong R s t)ᵀ := by
  let A := fun u => -(R u)ᵀ
  have hA : ContinuousOn A I := h.matrix_transpose.neg
  let g := fun u => (ampAlong A t u)ᵀ * ampAlong R s u

  have ge : g s = g t := by
    apply mvt_zero pc hs ht
    intro u hu
    have B := (ampAlong_hasDerivWithinAt pc hA ht hu).hasDerivAt (op.mem_nhds hu)
    have C := (ampAlong_hasDerivWithinAt pc h hs hu).hasDerivAt (op.mem_nhds hu)
    refine (B.matrix_transpose.cmat_mul C).congr_deriv ?_
    simp [A, mul_assoc]
  simpa [g, ampAlong_self] using congrArg Matrix.transpose ge

lemma reverse_deriv (op : IsOpen I) (pc : IsPreconnected I)
    (h : ContinuousOn R I) (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivAt (fun u => ampAlong R u t) (-(ampAlong R s t * R s)) s := by
  have ha : ContinuousOn (fun x => -(R x)ᵀ) I := h.matrix_transpose.neg
  have B := (ampAlong_hasDerivWithinAt pc ha ht hs).hasDerivAt (op.mem_nhds hs)
  refine (B.matrix_transpose.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [transpose_reciprocity op pc h hs ht]
  · filter_upwards [op.mem_nhds hs] with u hu
    simp only [transpose_reciprocity op pc h hu ht, Matrix.transpose_transpose]

def factor (c : ℝ → ℂ) (s t : ℝ) : ℂ :=
  Complex.exp (∫ u in s..t, c u)

def prop (R : ℝ → Matrix ι ι ℝ) (c : ℝ → ℂ) (s t : ℝ) (v₀ : ι → ℂ) :=
  factor c s t • (cx (ampAlong R s t) *ᵥ v₀)

lemma Regular.reverse (h : Regular I R c) (hs : s ∈ I) (ht : t ∈ I) (hv : Sol R c f v s) :
    HasDerivAt (fun u => prop R c u t (v u)) (prop R c s t (f s)) s := by
  have ha : HasDerivAt (fun u => cx (ampAlong R u t))
      (-(cx (ampAlong R s t) * cx (R s))) s := by
    rw [← cx_mul, show ∀ A : Matrix ι ι ℝ, -(cx A) = cx (-A) from fun A => (map_neg cxL A).symm]
    exact cxL.hasFDerivAt.comp_hasDerivAt s (reverse_deriv h.op h.pc h.matrix hs ht)
  have he : HasDerivAt (fun u => factor c u t) (factor c s t * -c s) s := by
    unfold factor
    simp only [intervalIntegral.integral_symm t]
    exact (upper_endpoint h.op h.pc h.scalar ht hs).neg.cexp
  refine (he.smul (ha.cmat_vec hv)).congr_deriv ?_
  simp only [prop, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_smul, smul_add, smul_neg, mul_neg, neg_smul, mul_smul]
  abel

lemma Regular.estimate (h : Regular I R c) (hs : s ∈ I) (ht : t ∈ I)
    (hv : ∀ u ∈ uIcc s t, Sol R c f v u) :
    ∃ u ∈ uIcc s t, ‖v t‖ ≤ ‖prop R c s t (v s)‖ + ‖prop R c u t (f u)‖ * |t - s| := by
  obtain ⟨u, hu, he⟩ := mvt fun u hu =>
    h.reverse (h.pc.ordConnected.uIcc_subset hs ht hu) ht (hv u hu)
  rw [show prop R c t t (v t) = v t by simp [prop, factor, ampAlong_self]] at he
  rw [norm_sub_rev] at he
  exact ⟨u, hu, (norm_le_norm_add_norm_sub _ (v t)).trans (add_le_add le_rfl he)⟩

lemma Regular.zero (h : Regular I R c) (hs : s ∈ I) (ht : t ∈ I) (hv₀ : v s = 0)
    (hv : ∀ u ∈ uIcc s t, Sol R c f v u) (hf : ∀ u ∈ uIcc s t, f u = 0) :
    v t = 0 := by
  obtain ⟨u, hu, he⟩ := h.estimate hs ht hv
  simpa [prop, hv₀, hf u hu] using he

end Variation

end

/-!
The half-density is controlled in both directions. As in
`RigM.Probe.Jacobi` but with unscaled derivatives, the divergence
term integrates to the combination of label volume and frequency
on the ray.
-/

section

open scoped SmoothBranching.FastInstances.Normed
open _root_.Matrix

local notation "J" => Fin 3

namespace Density

section

variable (b : BackgroundE) (φ : V 4 → ℂ)

def comp (i : Ix) (x : V 4) := b.velocity φ x i
local notation "c" => comp b φ

def strain (x : V 4) : Matrix J J ℂ :=
  of fun i j => c i.succ x * (pd j.succ (c 0) x / c 0 x) - pd j.succ (c i.succ) x

def mass (l : Lane) (w : Labels) (t : ℝ) :=
  ‖c 0 (l.z t) / (spatial w (l.z t)).det‖

end

section
variable {b : BackgroundE} {l : Lane} {φ : V 4 → ℂ} {t : ℝ} (s : Spot b l φ t)
include s

local notation "x" => l.z t
local notation "q" => b.q l t
local notation "c" => comp b φ
local notation "adv" => Wave.adv (b.velocity φ (l.z t))

lemma dc (i) : DifferentiableAt ℝ (c i) x := differentiableAt_pi.mp s.dv i

lemma ne : c 0 x ≠ 0 := by rw [comp, s.q_eq]; exact s.neC

lemma strain_trace : adv (c 0) x / c 0 x - (strain b φ x).trace = b.divergence φ x := by
  have e : b.divergence φ x = ∑ i, pd i (c i) x :=
    Finset.sum_congr rfl fun i _ => (pd_apply s.dv i).symm
  rw [e]
  change (∑ i, c i x * pd i (c 0) x) / _ - _ = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => pd i (c i) x),
    add_div, mul_div_cancel_left₀ _ (ne s), Finset.sum_div]
  simp [strain, trace, Finset.sum_sub_distrib, mul_div_assoc]
  abel

private lemma path {f : V 4 → ℂ} (hf : DifferentiableAt ℝ f x) :
    Rate q (fun u => f (l.z u)) (adv f x) t := by
  rw [s.adv_eq hf, Rate, inv_smul_smul₀ s.ne]
  exact (hf.comp t s.pos.differentiableAt).hasDerivAt

variable {w : Labels}

lemma strain_spatial (i j : J) (hw : ContDiffAt ℝ 2 (w i) x)
    (he : advected b φ (w i) x = 0) (he' : pd j.succ (advected b φ (w i)) x = 0) :
    adv (pd j.succ (w i)) x = (spatial w x * strain b φ x) i j := by
  have hw' (k) : DifferentiableAt ℝ (pd k (w i)) x :=
    (hw.pd k (m := 1) (by decide)).differentiableAt (by decide)
  have sym (k) : pd j.succ (pd k (w i)) x = pd k (pd j.succ (w i)) x := by
    rw [pd_pd_eq hw, pd_pd_eq hw, hw.isSymmSndFDerivAt (by simp)]
  change (∑ k, c k x * pd k (w i) x) = 0 at he
  change pd j.succ (fun y => ∑ k, (c k * pd k (w i)) y) x = 0 at he'
  rw [pd_fun_sum (fun k _ => (dc s k).mul (hw' k))] at he'
  simp only [pd_mul (dc s _) (hw' _), sym, Finset.sum_add_distrib] at he'
  let a := pd j.succ (c 0) x / c 0 x
  calc adv (pd j.succ (w i)) x
    _ = a * (∑ k, c k x * pd k (w i) x) - ∑ k, pd j.succ (c k) x * pd k (w i) x := by
      rw [he, mul_zero, ← he', add_sub_cancel_left]; rfl
    _ = _ := by
      unfold a
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, ← mul_assoc,
        div_mul_cancel₀ _ (ne s), sub_self, zero_add, mul_apply]
      simp only [strain, spatial, of_apply]
      exact Finset.sum_congr rfl fun k _ => by ring

lemma mass_deriv (Δ : V 4 → Mat 4 4) (hw : ∀ i, ContDiffAt ℝ 2 (w i) x)
    (he : ∀ i, advected b φ (w i) x = 0 ∧ ∀ j : J, pd j.succ (advected b φ (w i)) x = 0)
    (hd : (spatial w x).det ≠ 0) :
    HasDerivAt (mass b φ l w) (-2 * (b.scalar l φ Δ t).re * mass b φ l w t) t := by
  have dw : Rate q (fun u => spatial w (l.z u)) (spatial w x * strain b φ x) t := by
    change HasDerivAt (fun u i j => pd j.succ (w i) (l.z u))
      (fun i j => q⁻¹ • (spatial w x * strain b φ x) i j) t
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    rw [← strain_spatial s i j (hw i) (he i).1 ((he i).2 j)]
    exact path s (((hw i).pd j.succ (m := 1) (by decide)).differentiableAt (by decide))
  have r : Rate q (mass b φ l w) (mass b φ l w t * (b.divergence φ x).re) t := by
    rw [← strain_trace s]
    unfold mass
    refine Jacobi.size (Jacobi.quotient (a := _ / _) ?_ (Jacobi.det_rate dw) hd)
      (div_ne_zero (ne s) hd)
    rw [mul_div_cancel₀ _ (ne s)]
    exact path s (dc s 0)
  refine HasDerivAt.congr_deriv r ?_
  simp [BackgroundE.scalar, BackgroundE.divRate]
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, Complex.div_ofReal_re, Complex.neg_re]
  ring

end

open Variation in
lemma integrate {I : Set ℝ} (op : IsOpen I) (pc : IsPreconnected I)
    {m : ℝ → ℝ} {c : ℝ → ℂ} {s t : ℝ} (hc : ContinuousOn c I)
    (hm : ∀ u ∈ I, HasDerivAt m (-2 * (c u).re * m u) u) (hs : s ∈ I) (ht : t ∈ I) :
    m s = ‖factor c s t‖ ^ 2 * m t := by
  have h (u) (hu : u ∈ I) : HasDerivAt (fun x => ‖factor c s x‖ ^ 2 * m x) 0 u := by
    simp_rw [factor, Complex.norm_exp]
    have a := upper_endpoint op pc hc hs hu
    have b := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u a).exp.pow 2).mul (hm u hu)
    refine b.congr_deriv ?_
    simp
    ring
  simpa [factor] using mvt_zero pc hs ht h

end Density

namespace Labeled

open Variation Density
variable [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane}
  {φ : Hy (V 4 → ℂ)} {w : Hy Labels} {Δ : Hy (V 4 → Mat 4 4)} {s t : Hy ℝ}
  (p : Labeled b l φ w) (h : Base b l)
include p h

omit [Zoom.Slow] in
lemma mass_bound (ht : Ev (t ∈ l.interval)) : mass b φ l w t ≐[subp] 1 := by
  have e : Ev (‖comp b φ 0 (l.z t)‖ = |b.q l t|) := by
    filter_upwards [p.velocity_time, ht] with i e ht
    rw [Density.comp, e _ ht, Complex.norm_real, Real.norm_eq_abs]
  simp only [mass, norm_div]
  ugrow [e, h.q ht, p.labels.det ht]

lemma factor_bound (hd : OnTube l 1 Δ) (hs : Ev (s ∈ l.interval)) (ht : Ev (t ∈ l.interval)) :
    ‖factor (b.scalar l φ Δ) s t‖ ≐[subp] 1 := by
  have he : Ev (mass b φ l w s = ‖factor (b.scalar l φ Δ) s t‖ ^ 2 * mass b φ l w t) := by
    have nd : Ev (∀ g ∈ l.interval, ‖(spatial w (l.z g)).det‖ ≠ 0) := by
      refine ev_forall.mpr fun _ => ev_imp.mpr fun hg => ?_
      ugrow [p.labels.det hg]
    filter_upwards [hs, ht, h.cont_scalar p.toPhase hd, p.spot h, h.center, nd,
      eventually_all.mpr (fun i => (p.labels.slow i).cd 2), eventually_all.mpr p.moving]
      with k hs ht hc hp cen nd hw hm
    refine integrate isOpen_Ioo isPreconnected_Ioo
      (fun g hg => (hc _ hg).continuousWithinAt) (fun g hg => ?_) hs ht
    exact mass_deriv (hp _ hg) _ (fun i => hw i _ (cen _ hg)) (fun i => hm i _ hg)
      (norm_ne_zero_iff.mp (nd _ hg))
  ugrow [he, p.mass_bound h hs, p.mass_bound h ht]

end Labeled

end

open scoped SmoothBranching.FastInstances.Normed
open Variation Wave SmoothBranching.Micro

/-! ### Directional solver -/

inductive Way
| forward
| backward

def Way.precedes : Way → ℝ → ℝ → Prop
  | .forward => fun s t => s ≤ t
  | .backward => fun s t => t ≤ s

def Way.mute (d : Way) (t : ℝ) : Mute :=
  match d with
  | .forward => ⟨Iio t, isOpen_Iio⟩
  | .backward => ⟨Ioi t, isOpen_Ioi⟩

lemma Way.precedes_middle {d : Way} {s t u : ℝ} (h : d.precedes s t)
    (hu : u ∈ uIcc s t) : d.precedes u t := by
  cases d with
  | forward =>
    rw [uIcc_of_le h] at hu
    exact hu.2
  | backward =>
    rw [uIcc_of_ge h] at hu
    exact hu.1

lemma Way.hit {l : Lane} (d : Way) {a : ℝ} (ha : a ∈ l.interval) :
    ∃ s ∈ l.interval, s ∈ d.mute a := by
  cases d with
  | forward =>
    obtain ⟨s, hs, hs'⟩ := exists_between ha.1
    exact ⟨s, ⟨hs, hs'.trans ha.2⟩, hs'⟩
  | backward =>
    obtain ⟨s, hs, hs'⟩ := exists_between ha.2
    exact ⟨s, ⟨ha.1.trans hs, hs'⟩, hs⟩

lemma Way.convex (d : Way) (a : ℝ) : IsPreconnected (d.mute a : Set ℝ) := by
  cases d
  · exact isPreconnected_Iio
  · exact isPreconnected_Ioi

lemma Way.starts {d : Way} {a s t : ℝ} (hs : s ∈ d.mute a) (ht : t ∉ d.mute a) :
    d.precedes s t := by
  cases d
  · exact (show s < a from hs).le.trans (not_lt.mp ht)
  · exact (not_lt.mp ht).trans (show a < s from hs).le

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {b : BackgroundE} {l : Lane} {φ : V 4 → ℂ} {t : ℝ}

lemma Spot.sol_iff (s : Spot b l φ t) {A : CF ι} (ha : DifferentiableAt ℝ A (l.z t))
    (N : Op ι) (href : (N (l.z t)).a = b.a (l.z t)) (Δ : V 4 → Mat 4 4)
    (f : ℝ → ι → ℂ) :
    Sol (b.rate l N) (b.scalar l φ Δ) f (A ∘ l.z) t ↔
      b.drive l t • lead φ N Δ A (l.z t) = f t := by
  rw [s.leading ha _ href, sub_eq_iff_eq_add', Sol]
  exact ⟨HasDerivAt.deriv, (ha.comp t s.pos.differentiableAt).hasDerivAt.congr_deriv⟩
end

variable [Zoom] [Depth]

def Damped (d : Way) (l : Hy Lane) (R : Hy (ℝ → Matrix ι ι ℝ)) : Prop :=
  ∀ ⦃s t : Hy ℝ⦄, Ev (s ∈ l.interval) → Ev (t ∈ l.interval) → Ev (d.precedes s t) →
    ‖ampAlong R s t‖ ≲[subp] Real.exp (-|t-s|)

structure Stable (d : Way) (b : Hy BackgroundE) (l : Hy Lane)
    (φ : Hy (V 4 → ℂ)) (w : Hy Labels) (N L : Hy (Op ι)) (Δ : Hy (V 4 → Mat 4 4)) : Prop where
  base : Base b l
  phase : Labeled b l φ w
  model : Model b l N L Δ
  damped : Damped d l (b.rate l N)

variable [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane} {φ : Hy (V 4 → ℂ)}
  {w : Hy Labels} {N L : Hy (Op ι)} {Δ : Hy (V 4 → Mat 4 4)} {s t : Hy ℝ}

lemma Base.drive_jet (h : Base b l) (ht : Ev (t ∈ l.interval)) :
    AllJetAt subp 1 (b.drive l) t := by
  unfold BackgroundE.drive
  have e : Ev (‖(2:ℂ) * b.q l t‖ = 2 * |b.q l t|) := .of_forall (by intro; simp)
  bjet [h.q_jet ht, h.q ht, e]

lemma Base.cont_drive (h : Base b l) : Ev (ContinuousOn (b.drive l) l.interval) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (h.drive_jet ht 0).cd.mono fun j => j.continuousAt.continuousWithinAt

lemma Base.rate_jet (h : Base b l) (hn : OnTube l 1 N) (ht : Ev (t ∈ l.interval)) :
    AllJetAt subp 1 (b.rate l N) t := by
  have dv : AllJetAt subp 1 (fun t => rayDiv (b.jet (l.z t))) t :=
     (h.z ht).comp_left (h.coeff (fun _ => rayDiv_cd contDiffAt_id) (h.mem ht))
  have bn : AllJetAt subp 1 (fun t => (N (l.z t)).b) t :=
    (h.z ht).comp_left (hn (h.mem ht)).snd.fst
  change AllJetAt subp 1 (fun t => (2 * b.q l t)⁻¹ •
      ((rayDiv (b.jet (l.z t)) ⬝ᵥ l.ξ t) • 1 - ∑ i, l.ξ t i • (N (l.z t)).b i)) t
  have jm : AllJetAt subp 1 (fun t => ∑ i, l.ξ t i • (N (l.z t)).b i) t :=
    .sum fun i _ => (((h.ξ ht).apply i).smul (bn.apply i)).mono (by ugrow [])
  bjet [dv, jm, h.q_jet ht, h.q ht, h.ξ ht]

lemma Base.cont_rate (h : Base b l) (hn : OnTube l 1 N) :
    Ev (ContinuousOn (b.rate l N) l.interval) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (h.rate_jet hn ht 0).cd.mono fun j => j.continuousAt.continuousWithinAt

namespace Stable

variable {d : Way} (h : Stable d b l φ w N L Δ)
  {f v : Hy (ℝ → ι → ℂ)}
include h

local notation "R" => b.rate l N
local notation "C₀" => b.scalar l φ Δ

lemma scalar (ht : Ev (t ∈ l.interval)) : AllJetAt subp 1 C₀ t :=
  h.base.scalar_jet h.phase.toPhase h.model.leading ht

lemma regular : Ev (Variation.Regular l.interval R C₀) := by
  filter_upwards [h.base.cont_rate h.model.base,
    h.base.cont_scalar h.phase.toPhase h.model.leading] with i hr hc
  exact ⟨l.isOpen, isPreconnected_Ioo, hr, fun _ hx => (hc _ hx).continuousWithinAt⟩

lemma prop_bound (hs : Ev (s ∈ l.interval)) (ht : Ev (t ∈ l.interval))
    (hd : Ev (d.precedes s t)) (v₀ : Hy (ι → ℂ)) :
    ‖prop R C₀ s t v₀‖ ≲[subp] Real.exp (-|t-s|) * ‖v₀‖ := by
  unfold prop
  change ‖factor C₀ s t • cmatVecL (cxL (ampAlong R s t)) v₀‖ ≲[subp] _
  vgrow [h.damped hs ht hd, h.phase.factor_bound h.base h.model.leading hs ht]

lemma estimate_core (hs : Ev (s ∈ l.interval)) (ht : Ev (t ∈ l.interval))
    (hd : Ev (d.precedes s t)) (hv : Ev (∀ u ∈ uIcc s t, Sol R C₀ f v u))
    {a : Hy ℝ} (h₀ : ‖prop R C₀ s t (v s)‖ ≲[subp] a)
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      Real.exp (-|t-u|) * ‖f u‖ ≲[subp] a) :
    ‖v t‖ ≲[subp] a := by
  have e : Ev (∃ u ∈ uIcc s t,
      ‖v t‖ ≤ ‖prop R C₀ s t (v s)‖ + ‖prop R C₀ u t (f u)‖ * |t-s|) := by
    filter_upwards [h.regular, hs, ht, hv] with i hr hs ht hv using hr.estimate hs ht hv
  obtain ⟨u, e⟩ := ev_exists.mp e
  have hu := e.mono And.left
  have hm : Ev (u ∈ l.interval) := by
    filter_upwards [h.regular, hs, ht, hu] with i hr hs ht hu using
      hr.pc.ordConnected.uIcc_subset hs ht hu
  have hp := h.prop_bound hm ht ((hd.and hu).mono fun x => Way.precedes_middle x.1 x.2) (f u)
  ugrow [e.mono And.right, h₀, hp, hf u hu, h.base.time_bound hs, h.base.time_bound ht]

lemma estimate (hs : Ev (s ∈ l.interval)) (ht : Ev (t ∈ l.interval))
    (hd : Ev (d.precedes s t)) (hv : Ev (∀ u ∈ uIcc s t, Sol R C₀ f v u))
    {a : Hy ℝ} (h₀ : ‖v s‖ ≲[subp] a)
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → ‖f u‖ ≲[subp] a) :
    ‖v t‖ ≲[subp] a := by
  have e (u : Hy ℝ) : Ev (0 ≤ Real.exp (-|t-u|) ∧ Real.exp (-|t-u|) ≤ 1) :=
    .of_forall ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩
  refine h.estimate_core hs ht hd hv ?_ fun u hu => ?_
  · ugrow [h₀, h.prop_bound hs ht hd (v s), e s]
  · ugrow [hf u hu, e u]

variable {a : Hy ℝ}

lemma mute_bound (hs : Ev (s ∈ l.interval)) (hsm : Ev (s ∈ d.mute a))
    (hv : Ev (∀ u ∈ l.interval, Sol R C₀ f v u))
    (quiet : Ev (∀ u ∈ l.interval, u ∈ d.mute a → v u = 0))
    (hf : ∀ u : Hy ℝ, Ev (u ∈ l.interval) → ‖f u‖ ≲[subp] decay u)
    (ht : Ev (t ∈ l.interval)) :
    ‖v t‖ ≲[subp] decay t := by
  by_cases ht' : Ev (t ∈ d.mute a)
  · have e : Ev (v t = 0) := by filter_upwards [quiet, ht, ht'] with i using fun q => q _
    vgrow [e]
  have hd : Ev (d.precedes s t) :=
    (hsm.and (ev_not.mpr ht')).mono fun e => Way.starts e.1 e.2
  have sub : Ev (uIcc s t ⊆ l.interval) :=
    (hs.and ht).mono fun e => isPreconnected_Ioo.ordConnected.uIcc_subset e.1 e.2
  apply h.estimate_core hs ht hd ((hv.and sub).mono fun e u hu => e.1 u (e.2 hu))
  · have e : Ev (prop R C₀ s t (v s) = 0) := by
      filter_upwards [quiet, hs, hsm] with i q hs hsm
      simp [q _ hs hsm, prop]
    vgrow [e]
  · intro u hu
    have e : Ev (0 ≤ Real.exp (-|t-u|) * decay u ∧
        Real.exp (-|t-u|) * decay u ≤ decay t) := .of_forall (by
      intro
      rw [decay, decay, ← Real.exp_add, Real.exp_le_exp]
      exact ⟨by positivity, by
        linarith only [le_abs_self (t-u), abs_nonneg (t-u)]⟩)
    ugrow [e, hf _ ((sub.and hu).mono fun p => p.1 p.2)]

lemma full_jet (ht : Ev (t ∈ l.interval))
    (hv : Ev (∀ u ∈ l.interval, Sol R C₀ f v u))
    (hf : AllJetAt subp (decay t) f t) (hb : ‖v t‖ ≲[subp] decay t) :
    AllJetAt subp (decay t) v t := by
  apply jet_ode (g := fun t => cx (R t) *ᵥ v t + C₀ t • v t + f t) hb
  · exact (ht.and hv).mono fun e =>
      eventually_of_mem (isOpen_Ioo.mem_nhds e.1) fun _ x => e.2 _ x
  intro k j
  have m := ((h.base.rate_jet h.model.base ht k).map cxL).bilinear cmatVecL j (.const _)
  have g := (h.scalar ht k).bilinear (ContinuousLinearMap.lsmul ℝ ℂ) j (.const _)
  exact ((m.add g).mono (by ugrow [])).add (hf k)

lemma fading (ha : Ev (a ∈ l.interval))
    (jf : ∀ u : Hy ℝ, Ev (u ∈ l.interval) → AllJetAt subp (decay u) f u)
    (qf : Ev (∀ u ∈ l.interval, u ∈ d.mute a → f u = 0)) :
    ∃ v : Hy (ℝ → ι → ℂ), Ev (∀ u ∈ l.interval, Sol R C₀ f v u) ∧
      Fades l (d.mute a) (fun x => v (x 0)) := by
  obtain ⟨s, hs⟩ := ev_exists.mp (ha.mono fun a => Way.hit d a)
  obtain ⟨hs, hsm⟩ := ev_and.mp hs
  have cf : Ev (ContinuousOn f l.interval) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu =>
      (jf u hu 0).cd.mono fun j => j.continuousAt.continuousWithinAt

  have e : Ev (∃ v, v s = 0 ∧ ∀ u ∈ l.interval, Sol R C₀ f v u) := by
    filter_upwards [h.regular, cf, hs] with i r c hs using r.solve c hs 0
  obtain ⟨v, e⟩ := ev_exists.mp e
  obtain ⟨vs, hv⟩ := ev_and.mp e
  have qv : Ev (∀ u ∈ l.interval, u ∈ d.mute a → v u = 0) := by
    filter_upwards [h.regular, hs, hsm, qf, vs, hv] with i r hs hsm qf vs hv t ht hm
    have sub := r.pc.ordConnected.uIcc_subset hs ht
    exact r.zero hs ht vs (fun u hu => hv _ (sub hu))
      (fun u hu => qf _ (sub hu) ((d.convex a).ordConnected.uIcc_subset hsm hm hu))
  refine ⟨v, hv, ?_, qv.mono fun q x hx => q _ hx.1⟩
  intro x hx
  have ht := hx.mono And.left
  exact ((AllJetAt.id (h.base.tube_bound hx)).apply 0).comp_left
    (h.full_jet ht hv (jf _ ht)
      (h.mute_bound hs hsm hv qv (fun u hu => (jf _ hu).val) ht))

lemma center (ha : Ev (a ∈ l.interval)) : Model.Center l φ N Δ (d.mute a) := by
  intro F hF
  let f : Hy (ℝ → ι → ℂ) := fun t => b.drive l t • F (l.z t)
  have jf (u : Hy ℝ) (hu : Ev (u ∈ l.interval)) : AllJetAt subp (decay u) f u := by
    have e : Ev (decay (l.z u 0) = decay u) :=
      (h.base.ray.and hu).mono fun a => congrArg _ (a.1 _ a.2).time
    unfold f
    bjet [h.base.drive_jet hu, (h.base.z hu).comp_left (hF.decay (h.base.mem hu)), e]
  have qf : Ev (∀ u ∈ l.interval, u ∈ d.mute a → f u = 0) := by
    filter_upwards [h.base.center, h.base.ray, hF.quiet] with i cen ray q u hu hm
    simp [f, q _ (cen _ hu) ((ray _ hu).time.symm ▸ hm)]
  obtain ⟨v, hv, hA⟩ := h.fading ha jf qf
  let A : Hy (CF ι) := fun x => v (x 0)
  refine ⟨A, hA, ?_⟩
  filter_upwards [h.phase.spot h.base, h.base.center, hv, hA.cd 1, h.model.ref_eq]
    with i spot cen hv ja ref t ht
  have eq : A ∘ l.z =ᶠ[𝓝 t] v := by
    filter_upwards [l.isOpen.mem_nhds ht] with u hu
    exact congrArg v (spot _ hu).time
  apply smul_right_injective _ (spot _ ht).drive_ne
  apply ((spot _ ht).sol_iff ((ja _ (cen _ ht)).differentiableAt (by simp))
    _ (ref _ (cen _ ht)) _ f).mp
  change Sol _ _ _ (A ∘ l.z) _
  rw [Sol, eq.eq_of_nhds]
  exact HasDerivAt.congr_of_eventuallyEq (hv _ ht) eq

/-- Invert modulo tiny error, retaining support in the temporal direction. -/
lemma invert (ha : Ev (a ∈ l.interval)) {F : Hy (CF ι)} (hF : Fades l (d.mute a) F) :
    ∃ A : Hy (CF ι), Fades l (d.mute a) A ∧ ∀ x : Hy (V 4), Ev (x ∈ l.tube r) →
      NullJet (fun y => scaled r φ L A y - F y) x :=
  h.model.solve h.base h.phase (h.center ha) hF

end Stable

/-! ### Comparison to exact solutions -/

def forcing (b : BackgroundE) (l : Lane) (φ : V 4 → ℂ) (N : Op ι)
    (Δ : V 4 → Mat 4 4) (A : CF ι) (t : ℝ) : ι → ℂ :=
  b.drive l t • lead φ N Δ A (l.z t)

namespace Stable

variable {d : Way} (h : Stable d b l φ w N L Δ)
  {A : Hy (CF ι)}
include h

lemma ray (ha : OnTube l 1 A) :
    Ev (∀ u ∈ l.interval,
      Sol (b.rate l N) (b.scalar l φ Δ) (forcing b l φ N Δ A) (A ∘ l.z) u) := by
  filter_upwards [h.phase.spot h.base, h.base.center, ha.cd 1, h.model.ref_eq]
    with i spot cen ha ref u hu
  exact ((spot _ hu).sol_iff ((ha _ (cen _ hu)).differentiableAt (by simp))
    _ (ref _ (cen _ hu)) _ _).mpr rfl

lemma discrepancy (ha : OnTube l 1 A) (ht : Ev (t ∈ l.interval)) (g : Hy (ι → ℂ))
    (he : ‖b.drive l t • scaled r φ L A (l.z t) - g‖ ≲[subp] r) :
    ‖forcing b l φ N Δ A t - g‖ ≲[subp] r := by
  have hx := h.base.mem ht
  have e : Ev (forcing b l φ N Δ A t - g = b.drive l t • scaled r φ L A (l.z t) - g -
      b.drive l t • (scaled r φ L A (l.z t) - lead φ N Δ A (l.z t))) :=
    .of_forall (by intro; rw [forcing, smul_sub]; abel)
  vgrow [e, he, (h.base.drive_jet ht).val,
    (h.model.difference h.base h.phase hx (ha hx)).val]

lemma small_forcing (ha : OnTube l 1 A) (ht : Ev (t ∈ l.interval))
    (he : ‖scaled r φ L A (l.z t)‖ ≲[subp] r) :
    ‖forcing b l φ N Δ A t‖ ≲[subp] r := by
  simpa using h.discrepancy ha ht 0 (by vgrow [he, (h.base.drive_jet ht).val])

lemma compare (ha : OnTube l 1 A)
    (hs : Ev (s ∈ l.interval)) (ht : Ev (t ∈ l.interval)) (hd : Ev (d.precedes s t))
    {f v : Hy (ℝ → ι → ℂ)} (hv : Ev (∀ u ∈ uIcc s t, Sol (b.rate l N) (b.scalar l φ Δ) f v u))
    (hv₀ : ‖A (l.z s) - v s‖ ≲[subp] r)
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → Ev (u ∈ l.interval) →
      ‖forcing b l φ N Δ A u - f u‖ ≲[subp] r) :
    ‖A (l.z t) - v t‖ ≲[subp] r := by
  have sub : Ev (uIcc s t ⊆ l.interval) :=
    (hs.and ht).mono fun e => isPreconnected_Ioo.ordConnected.uIcc_subset e.1 e.2
  refine h.estimate hs ht hd (v := A ∘ l.z - v) (f := forcing b l φ N Δ A - f) ?_ hv₀
    (fun u hu => hf u hu ((sub.and hu).mono fun e => e.1 e.2))
  filter_upwards [h.ray ha, hv, sub] with i r v sub u hu using
    (r _ (sub hu)).sub (v u hu)

end Stable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

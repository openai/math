module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.Contracting
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNearest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIterFix

-- internal

/-!
# A local inverse with symbol bounds

`IsChart` packages symbol bounds and a condition on the derivative
at the center, enough for a two-sided inverse at a given radius.
Second derivative control makes the linearization accurate
throughout that radius: do Picard iteration with the linear
inverse fixed at the center (`right_near`). Once the inverse and
its regularity are established, `Drift.inverse` supplies bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology Metric
open scoped FastAdditive
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Gauge

variable {P : Gauge} {s r : ℋ ℝ} {x z w : ℋ E}

theorem Dom.on_segment {v : ℋ E}
    (hz : P.Dom (z-x) r) (hw : P.Dom (w-x) r) (hv : Ev (v ∈ segment ℝ z w)) :
    P.Dom (v-x) r := /-impl-/ by
  have d : P.Dom (w-z) r := by simpa using hw.sub hz
  simpa using (d.segment_left hv).add hz

omit [NormedSpace ℝ E] in
theorem dom_fixed_point [CompleteSpace E] {T : ℋ (E → E)}
    (hx : P.Dom (T x - x) r)
    (hc : ∀ z w : ℋ E, P.Dom (z-x) r → P.Dom (w-x) r →
      Ev (dist (T z) (T w) ≤ 1/2 * dist z w)) :
    ∃ z : ℋ E, P.Dom (z-x) r ∧ Ev (T z = z) := /-impl-/ by
  let R : ℋ ℝ := 2 * ‖T x - x‖
  have near (z : ℋ E) (hz : Ev (z ∈ closedBall x R)) : P.Dom (z-x) r :=
    (hx.norm.const_mul 2).mono_left (hz.mono fun h =>
      le_trans (by rw [← dist_eq_norm]; exact h : ‖z-x‖ ≤ R) (le_abs_self _))
  have hev : Ev (∀ z ∈ closedBall x R, ∀ w ∈ closedBall x R,
      dist (T z) (T w) ≤ 1/2 * dist z w) :=
    Ev.forall_imp.mpr fun z hz =>
      Ev.forall_imp.mpr fun w hw => hc z w (near z hz) (near w hw)
  have hf : Ev (HalfFixed T (closedBall x R) (iterFix T x)) :=
    hev.mono fun h => iterFix_ball h (by simp [R, dist_eq_norm])
  exact ⟨_, near _ (hf.mono fun h => h.mem), hf.mono fun h => h.eq⟩

omit [NormedSpace ℝ E] in
private theorem small (h : ¬ P.Dom (1 : ℋ ℝ) s)
    (hz : P.Dom z (s * r)) : Ev (‖z‖ ≤ 1/4 * |r|) := by
  by_contra hn
  have hb : P.Dom r ‖z‖ :=
    Dom.of_const (C := 4) ((Ev.not_iff.mpr hn).mono fun h => by
      rw [abs_norm, Real.norm_eq_abs]
      linarith only [h])
  have hnz : Ev (‖z‖ ≠ 0) := (Ev.not_iff.mpr hn).mono fun h =>
    ((show (0 : ℝ) ≤ 1/4 * |r| by positivity).trans_lt (lt_of_not_ge h)).ne'
  exact h (Dom.mul_cancel_right (by simpa using hz.norm.trans (hb.mul_left s)) hnz)

variable {ι κ : Type} [Axes E ι]

/-- Hypotheses for inverting on an isotropic `r`-ball in the gauge:
radius strictly smaller than the inverse cost `s⁻¹`; throughout
the ball, `Drift` at size `s⁻¹` through order `k` (at least 2); and
a bounded inverse derivative at the center. -/
structure IsChart (P : Gauge) (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) (s r : ℋ ℝ) : Prop where
  order : 2 ≤ k
  cost : Ev (s ≠ 0)
  radius : Ev (r ≠ 0)
  strict : ¬ P.Dom (1 : ℋ ℝ) (s*r)
  drift (z : ℋ E) : P.Dom (z-x) r → P.Drift k f z (fun _ => s) s⁻¹
  regular : ∃ L : ℋ (F →L[ℝ] E), P.Dom L 1 ∧
    Ev (Function.LeftInverse L (fderiv ℝ f x) ∧ Function.Injective L)

namespace IsChart
open scoped EO

variable {k : ℕ∞} {f : ℋ (E → F)} {y : ℋ F}
variable (h : P.IsChart k f x s r)
include h

private theorem one : 1 ≤ k := le_trans (by norm_num) h.order

variable [Fintype ι]

omit [Fintype ι] in
private theorem pd_drift (hz : P.Dom (z-x) r) (i : ι) :
    P.Sym 1 (pd i f) z (fun _ => s) 1 :=
  ((h.drift z hz).pd i h.order).mono
    (Dom.refl.congr_right (h.cost.mono fun hi => inv_mul_cancel₀ hi))

theorem upper (hz : P.Dom (z-x) r) (hw : P.Dom (w-x) r) :
    P.Dom (f z - f w) ‖z-w‖ := by
  simpa only [one_mul] using dom_segment fun v hv =>
    ⟨(h.drift v (hw.on_segment hz hv)).uc.diff h.one,
      fun i => (h.pd_drift (hw.on_segment hz hv) i).val⟩

theorem maps (hz : P.Dom (z-x) r) : P.Dom (f z - f x) r :=
  (h.upper hz (by simpa using Dom.zero)).trans hz.norm

private theorem perturbation (hz : P.Dom (z-x) r) (v : ℋ E) :
    P.Dom (fderiv ℝ f z v - fderiv ℝ f x v) (s*r*‖v‖) := /-impl-/ by
  have hp (i : ι) : P.Dom (pd i f z - pd i f x) (s*r) := by
    simpa only [one_mul] using hz.iso_segment
      (fun w hw => (h.pd_drift (hz.segment_left hw) i).drift)
  simp_rw [fderiv_eq_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  exact Dom.sum _ fun i _ =>
    ((Dom.self_norm.clm (Axes.coord i)).smul (hp i)).congr_right (Ev.all (mul_comm ..))

theorem secant (hz : P.Dom (z-x) r) (hw : P.Dom (w-x) r) :
    P.Dom (f z - f w - fderiv ℝ f x (z-w)) (s*r*‖z-w‖) := /-impl-/ by
  refine remainder_segment fun v hv => ?_
  have hv := hw.on_segment hz hv
  exact ⟨(h.drift v hv).uc.diff h.one, h.perturbation hv _⟩

variable {v : ℋ E} {L : ℋ (F →L[ℝ] E)}

omit [Fintype ι] in
private theorem approximate (hl : P.Dom L 1) (he : Ev (Function.LeftInverse L (fderiv ℝ f x)))
    (hv : P.Dom (y - fderiv ℝ f x v) (s*r*‖v‖)) :
    Ev (‖L y - v‖ ≤ 1/4 * ‖v‖) := by
  have h' := hl.eval hv
  simp only [one_mul] at h'
  evt [small h.strict h', he] with hs he
  rwa [abs_norm, map_sub, he] at hs

omit [Fintype ι] in
private theorem lower_aux (hv : P.Dom (y - fderiv ℝ f x v) (s*r*‖v‖)) :
    P.Dom v ‖y‖ := by
  obtain ⟨L, hl, he⟩ := h.regular
  have hb : P.Dom (L y) ‖y‖ := by simpa using hl.eval (Dom.self_norm (x := y))
  refine Dom.trans (Dom.of_const (C := 2) ?_) hb.norm
  evt [h.approximate hl (he.mono fun h => h.1) hv] with hv
  rw [abs_norm]
  linarith only [hv, norm_sub_norm_le v (L y), norm_sub_rev v (L y), norm_nonneg v]

theorem lower (hz : P.Dom (z-x) r) (hw : P.Dom (w-x) r) :
    P.Dom (z-w) ‖f z - f w‖ :=
  h.lower_aux (h.secant hz hw)

theorem lower_deriv (hz : P.Dom (z-x) r) (v : ℋ E) :
    P.Dom v ‖fderiv ℝ f z v‖ :=
  h.lower_aux (h.perturbation hz v)

theorem inj (hz : P.Dom (z-x) r) (hw : P.Dom (w-x) r)
    (he : Ev (f z = f w)) : Ev (z = w) := by
  obtain ⟨_, _, hd⟩ := (h.lower hz hw).factor
  evt [hd, he]
  simpa [he, sub_eq_zero] using hd.2

theorem left (hz : P.Dom (z-x) r) : Ev (localInv f x (f z) = z) := by
  have hu : Ev (∀ w, f w = f z → dist w x ≤ dist z x → w = z) :=
    Ev.forall_imp.mpr fun w he => Ev.imp_iff.mpr fun hd =>
      h.inj (hz.mono_left (by simpa [dist_eq_norm] using hd)) hz he
  exact hu.mono fun hi => localInv_eq rfl hi

theorem right_near (hy : P.Dom (y-f x) r) :
    P.Dom (localInv f x y - x) r ∧ Ev (f (localInv f x y) = y) := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  have := FiniteDimensional.complete ℝ E
  obtain ⟨L, hl, he⟩ := h.regular
  let T : ℋ (E → E) := fun z => z - L (f z - y)
  have hx : P.Dom (T x - x) r := by
    simpa only [T, map_sub, sub_sub_cancel_left, neg_sub, one_mul] using hl.eval hy
  obtain ⟨z, hz, ht⟩ := dom_fixed_point hx fun z w hz hw => by
    evt [h.approximate hl (he.mono fun h => h.1) (h.secant hz hw)] with h
    unfold T
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_comm, ← map_sub, sub_sub_sub_cancel_right,
      norm_sub_rev]
    exact h.trans (by gcongr; norm_num)
  have hy : Ev (f z = y) := by
    evt [he, ht]
    simpa only [T, map_sub, sub_eq_self, sub_eq_zero, he.2.eq_iff] using ht
  have eq : Ev (localInv f x y = z) := by
    evt [hy, h.left hz] with hy he
    rwa [← hy]
  exact ⟨hz.congr (eq.mono fun e => by rw [e]),
    (hy.and eq).mono fun p => by rw [p.2, p.1]⟩

omit h [Axes E ι] [Fintype ι] [NormedSpace ℝ E] in
private theorem on_neighborhood {p : ℋ (E → Prop)}
    (hr : Ev (r ≠ 0)) (hz : P.Dom (z-x) r)
    (hp : ∀ w : ℋ E, P.Dom (w-x) r → Ev (p w)) :
    Ev (∀ᶠ w in 𝓝 z, p w) := by
  have he : Ev (∀ w ∈ closedBall z |r|, p w) := by
    refine Ev.forall_imp.mpr fun w hw => hp _ ?_
    have hw : P.Dom (w-z) r := Dom.of_le (by simpa [dist_eq_norm] using hw)
    simpa using hw.add hz
  evt [he, hr]
  filter_upwards [closedBall_mem_nhds z (abs_pos.mpr hr)] using he

theorem left_germ (hz : P.Dom (z-x) r) :
    Ev (∀ᶠ w in 𝓝 z, localInv f x (f w) = w) :=
  on_neighborhood h.radius hz fun _ => h.left

theorem right_germ (hy : P.Dom (y-f x) r) :
    Ev (∀ᶠ v in 𝓝 y, f (localInv f x v) = v) :=
  on_neighborhood h.radius hy fun _ hv => (h.right_near hv).2

theorem bij (hz : P.Dom (z-x) r) : Ev (Function.Bijective (fderiv ℝ f z)) := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  have hi : Ev (∀ v, fderiv ℝ f z v = 0 → v = 0) := by
    refine Ev.forall_imp.mpr fun v hv => ?_
    obtain ⟨_, _, hd⟩ := (h.lower_deriv hz v).factor
    evt [hd, hv]
    simpa [hv] using hd.2
  obtain ⟨L, _, he⟩ := h.regular
  evt [hi, he]
  have hi : Function.Injective (fderiv ℝ f z) := (injective_iff_map_eq_zero _).mpr hi
  have hs := LinearMap.surjective_of_injective
    (f := (L.comp (fderiv ℝ f z)).toLinearMap) (he.2.comp hi)
  refine ⟨hi, fun v => ?_⟩
  obtain ⟨u, hu⟩ := hs (L v)
  exact ⟨u, he.2 hu⟩

omit h [Axes E ι] [Fintype ι] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.UCAt.inverse [FiniteDimensional ℝ E] {g : ℋ (F → E)}
    (hf : UCAt k f x) (hk : 1 ≤ k)
    (hb : Ev (Function.Bijective (fderiv ℝ f x)))
    (hg : Ev (∀ᶠ z in 𝓝 x, g (f z) = z)) :
    UCAt k g (f x) := by
  have := FiniteDimensional.complete ℝ E
  intro n hn
  have hm : ((max n 1 : ℕ) : ℕ∞) ≤ k := by enat_omega
  evt [hf _ hm, hf.diff hk, hb, hg] with hf hd hb hg
  let L := (LinearEquiv.ofBijective
    (fderiv ℝ f x).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt f L.toContinuousLinearMap x := hd.hasFDerivAt
  have hpos : (((max n 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_zero_of_lt (le_max_right n 1))
  refine CAt.lower ?_ (Nat.cast_le.mpr (le_max_left n 1))
  exact (hf.to_localInverse hd hpos).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt' hd hpos).localInverse_unique hg)

theorem uc (hy : P.Dom (y-f x) r) : UCAt k (localInv f x) y := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  obtain ⟨hz, he⟩ := h.right_near hy
  have hc := (h.drift _ hz).uc.inverse h.one (h.bij hz) (h.left_germ hz)
  intro n hn
  evt [hc n hn, he] with hc he
  rwa [he] at hc

theorem inv [Axes F κ] [Fintype κ] (hy : P.Dom (y-f x) r) :
    P.Drift k (localInv f x) y (fun _ => s) s⁻¹ :=
  let hz := (h.right_near hy).1
  (h.drift _ hz).inverse h.cost (h.uc hy) (h.right_germ hy) (h.lower_deriv hz)

end IsChart
end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

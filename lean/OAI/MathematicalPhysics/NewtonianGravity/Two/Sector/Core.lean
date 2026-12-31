module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

/-!
# Sectorial end model: analytic data and contour

This file has two parts. First we construct the momentum contour. Then we
introduce the analytic ODE system and the hypothesis we isolate for W4.

## The contour of real phase increment (W3)

`t` denotes (reference) phase increment; `p` is corrected
outer radial momentum. We generate the
contour directly by the ODE, using invariant cones rather than an explicit
inverse formula. This gives an angular aperture a bit larger than the one
needed for Watson uniqueness. The disk conclusion through time of order
`ρ⁻³` feeds the disk approximants of W4.

Key bootstrap: `p` in a cone implies `1/D` in a slightly wider cone (by
integration), hence `D` there, improving `p` via `p² = w² + 2D`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

@[expose] public section

/-- Denominator (*manuscript* `D_*`) at the limiting action. -/
def D (w p : ℂ) : ℂ := (p ^ 2 - w ^ 2) / 2

/-- Contour velocity. `k` is the reciprocal of `κ e'(L*)`. -/
def vel (k w p : ℂ) : ℂ := -(k * D w p ^ 2)

/-- The hypotheses up to time `t` (cut `c`, coefficient `k` near `a`, speed `w`). -/
structure Adm (a c : ℝ) (k w : ℂ) (t : ℝ) : Prop where
  apos : 0 < a
  cpos : 0 < c
  near : ‖k - a‖ ≤ a / 100
  small : ‖w‖ ≤ c / 10
  time : 0 ≤ t
  cases : 5 / 6 * ‖w‖ ≤ w.re ∨ a * t * ‖w‖ ^ 3 ≤ 1 / 10000

end

variable {a c : ℝ} {k w z : ℂ} {s t : ℝ}

public lemma Adm.mono (h : Adm a c k w t) (hs : s ∈ Icc 0 t) : Adm a c k w s :=
  { h with
    time := hs.1
    cases := h.cases.imp_right fun ht => by est [h.apos, hs.2, ht] }

/-! ### The ODE -/

private def ode : VF ((ℂ × ℂ) × ℂ) where
  dom := univ
  isOpen := isOpen_univ
  vec x := (0, vel x.1.1 x.1.2 x.2)
  contDiff := ContDiff.contDiffOn (by unfold vel D; cd)

/-- The contour starting at the cut. -/
public def contour (c : ℝ) (k w : ℂ) (t : ℝ) : ℂ :=
  (ode.flow t ((k, w), c)).2

public lemma contour_zero (c : ℝ) (k w : ℂ) : contour c k w 0 = c := by
  rw [contour, VF.flow_zero]

private abbrev valid (c : ℝ) (k w : ℂ) (t : ℝ) : Prop :=
  t ∈ ode.times ((k, w), c)

private lemma valid.mono (v : valid c k w t) (hs : s ∈ Icc 0 t) : valid c k w s :=
  ode.uIcc_subset_times v (Icc_subset_uIcc hs)

private lemma flow_eq (c : ℝ) (k w : ℂ) (t : ℝ) :
    ode.flow t ((k, w), c) = ((k, w), contour c k w t) :=
  Prod.ext (ode.eq_of_first_integral (f := Prod.fst) (fun _ _ => differentiableAt_fst)
    (by intros; rw [fderiv_fst]; rfl) t ((k, w), c)) rfl

private lemma valid.deriv (v : valid c k w t) :
    HasDerivAt (contour c k w) (vel k w (contour c k w t)) t := by
  have hd := ode.hasDerivAt_flow v
  rw [flow_eq] at hd
  exact hd.snd

private lemma valid.nonzero (v : valid c k w t) (h : D w c ≠ 0) :
    D w (contour c k w t) ≠ 0 := by
  intro he
  have eq : ode.vec ((k, w), contour c k w t) = 0 := by
    exact Prod.ext rfl (show vel _ _ _ = 0 by simp [vel, he])
  have hv := ode.flow_neg v
  rw [flow_eq, (ode.flow_equilibrium (mem_univ _) eq _).2] at hv
  rw [show contour c k w t = c from congrArg Prod.snd hv] at he
  contradiction

private def invD (c : ℝ) (k w : ℂ) (t : ℝ) : ℂ := (D w (contour c k w t))⁻¹

private lemma valid.inv_deriv (v : valid c k w t) (h : D w c ≠ 0) :
    HasDerivAt (invD c k w) (k * contour c k w t) t := by
  have hd : HasDerivAt (fun s => D w (contour c k w s))
      (contour c k w t * vel k w (contour c k w t)) t := by
    unfold D
    cd [v.deriv]
    vector
  refine (hd.inv (v.nonzero h)).congr_deriv ?_
  rw [vel]
  field_simp [v.nonzero h]

/-! ### Cone estimates -/

/-- This cone works for `D`, with a slightly narrower cone used for `p`. -/
private abbrev InCone (z : ℂ) : Prop := 3 / 4 * ‖z‖ ≤ z.re

private lemma InCone.add (hz : InCone z) (hw : InCone w) : InCone (z + w) := by
  unfold InCone at *
  rw [Complex.add_re]
  est [hz, hw]

private lemma InCone.inv (hz : InCone z) : InCone z⁻¹ := by
  unfold InCone at *
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, norm_inv]
  est [hz]

private lemma re_sq (z : ℂ) : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
  rw [Complex.sq_norm]
  vector

private lemma InCone.norm_add (hz : InCone z) (hw : InCone w) : ‖z‖ ≤ ‖z + w‖ := by
  have hi {z : ℂ} (hz : InCone z) : |z.im| ≤ z.re := by
    unfold InCone at *
    est [hz, show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by rw [Complex.sq_norm]; vector]
  have eq : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z.re * w.re + z.im * w.im) := by
    simp only [Complex.sq_norm]
    vector
  est [eq, hi hz, hi hw]

private lemma Adm.mul_est (h : Adm a c k w t) (z : ℂ) :
    ‖k * z‖ ≤ (101 / 100) * a * ‖z‖ ∧ a * z.re - a / 100 * ‖z‖ ≤ (k * z).re := by
  have hk : ‖k‖ ≤ (101 / 100) * a := by
    est [norm_le_norm_sub_add k a, h.near, Complex.norm_real a, Real.norm_of_nonneg h.apos.le]
  constructor
  · rw [norm_mul]
    est [hk]
  · have he := Complex.re_le_norm (-((k - a) * z))
    rw [norm_neg, norm_mul, Complex.neg_re] at he
    have e : ((k - a) * z).re = (k * z).re - a * z.re := by vector
    rw [e] at he
    est [he, h.near]

private lemma Adm.kp (h : Adm a c k w t) (hz : 4 / 5 * ‖z‖ ≤ z.re) :
    InCone (k * z) ∧ a * z.re / 2 ≤ (k * z).re := by
  unfold InCone
  constructor <;> est [h.mul_est z, hz, h.apos]

private lemma Adm.speed (h : Adm a c k w t) (hz : InCone (D w z)) :
    ‖vel k w z‖ ≤ 10 * -(vel k w z).re := by
  have ha := h.apos
  have h := h.mul_est (D w z ^ 2)
  rw [re_sq, norm_pow] at h
  rw [vel, norm_neg, Complex.neg_re]
  unfold InCone at hz
  est [ha, h, hz]

private lemma d_re (w z : ℂ) :
    (D w z).re = ((z ^ 2).re - (w ^ 2).re) / 2 := by unfold D; vector

private lemma d_norm (w z : ℂ) :
    ‖D w z‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 ∧ ‖z‖ ^ 2 - ‖w‖ ^ 2 ≤ 2 * ‖D w z‖ := by
  rw [D, norm_div, Complex.norm_ofNat]
  constructor <;> est [norm_pow z 2, norm_pow w 2]

private lemma Adm.start (h : Adm a c k w t) : InCone (D w c) ∧ D w c ≠ 0 := by
  have up := (d_norm w c).1
  rw [Complex.norm_real, Real.norm_of_nonneg h.cpos.le] at up
  have lo : (c ^ 2 - ‖w‖ ^ 2) / 2 ≤ (D w c).re := by
    rw [d_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    est [Complex.re_le_norm (w ^ 2), norm_pow w 2]
  have pos : 0 < ‖D w c‖ := by
    est [lo, Complex.re_le_norm (D w c), h.cpos, h.small]
  refine ⟨?_, norm_pos_iff.mp pos⟩
  unfold InCone
  est [up, lo, h.small]

-- The two ways to control p via p², for sector and disk respectively.
private abbrev Either (w z : ℂ) : Prop :=
  5 / 6 * ‖w‖ ≤ w.re ∨ 4 * ‖w‖ ≤ ‖z‖

private lemma improve (e : Either w z) (hz : 0 ≤ z.re) (hd : InCone (D w z))
    (hn : D w z ≠ 0) : 4 / 5 * ‖z‖ < z.re ∧ ‖w‖ ≤ 2 * ‖z‖ := by
  have hw : (3 / 8) * ‖w‖ ^ 2 - (9 / 100) * ‖z‖ ^ 2 ≤ (w ^ 2).re := by
    rw [re_sq]
    rcases e with h | h <;> est [h]
  unfold InCone at hd
  rw [d_re] at hd
  have eq := re_sq z
  constructor
  · est [eq, hw, hz, hd, (d_norm w z).2, norm_pos_iff.mpr hn]
  · est [hw, hd, Complex.re_le_norm (z ^ 2), norm_pow z 2]

private lemma cubic (e : Either w z) (hz : 4 / 5 * ‖z‖ < z.re)
    (hw : ‖w‖ ≤ 2 * ‖z‖) :
    ‖z - w‖ ^ 3 ≤ 64 * z.re * ‖D w z‖ := by
  have hp : ‖z‖ ≤ 2 * ‖z + w‖ := by
    rcases e with h | h
    · est [hz, h, Complex.add_re z w, Complex.re_le_norm (z + w)]
    · est [h]
  have he : ‖z - w‖ * ‖z + w‖ = 2 * ‖D w z‖ := by
    rw [← norm_mul, show (z - w) * (z + w) = 2 * D w z by unfold D; vector, norm_mul,
      Complex.norm_ofNat]
  est [he, hp, hw, hz]

-- In the short-time disk case the momentum cannot have got too small yet.
-- Otherwise even following it all the way back would leave it too small.
private lemma Adm.slow (h : Adm a c k w t) (hw : 0 < ‖w‖) (hz : ‖z‖ ≤ 5 * ‖w‖) :
    ‖vel k w z‖ < 1000 * a * ‖w‖ ^ 4 := by
  rw [vel, norm_neg]
  refine (h.mul_est _).1.trans_lt ?_
  rw [norm_pow]
  est [h.apos, hw, hz, (d_norm w z).1]

private lemma Adm.either (h : Adm a c k w t) (v : valid c k w t) :
    Either w (contour c k w t) := by
  rcases h.cases with sec | disk
  · exact .inl sec
  right
  by_contra! hbad
  have hw : 0 < ‖w‖ := by est [hbad]
  let B (r : ℝ) := 4 * ‖w‖ + (1000 * a * ‖w‖ ^ 4) * r
  have hB (r) : HasDerivAt B (1000 * a * ‖w‖ ^ 4) r := by
    unfold B
    cd
    simp
  have bd (r : ℝ) (hr : r ≤ t) : B r ≤ 5 * ‖w‖ := by
    unfold B
    est [h.apos, disk, hw, hr]
  let f r := contour c k w (t - r)
  have hd (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivAt f (-vel k w (f r)) r :=
    HasDerivAt.comp_const_sub _ _ (v.mono ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩).deriv
  have ht : ‖f t‖ ≤ B t := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
      (by simpa [f, B] using hbad.le) hB ?_ (right_mem_Icc.mpr h.time)
    intro r hr he
    rw [norm_neg]
    exact h.slow hw (he.trans_le (bd r hr.2.le))
  have : c ≤ 5 * ‖w‖ := by
    simpa only [f, sub_self, contour_zero, Complex.norm_real, Real.norm_of_nonneg h.cpos.le]
      using ht.trans (bd t le_rfl)
  est [this, h.small, h.cpos]

/-! ### Invariance -/

public lemma variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, ∃ u v, HasDerivWithinAt f u (Icc s t) r ∧
      HasDerivWithinAt g v (Icc s t) r ∧ ‖u‖ ≤ v) :
    ‖f t - f s‖ ≤ g t - g s := by
  choose! u v hf hg hle using h
  have hf r hr := (hf r hr).sub_const (f s)
  have hg r hr := (hg r hr).sub_const (g s)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun r hr => (hf r hr).continuousWithinAt)
    (fun r hr => (hf r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)) (by simp)
    (fun r hr => (hg r hr).continuousWithinAt)
    (fun r hr => (hg r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr))
    (fun r hr => hle r (Ico_subset_Icc_self hr)) (right_mem_Icc.mpr hst)

public lemma deriv_re {f : ℝ → ℂ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s => (f s).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h

private def narrow (z : ℂ) := 4 / 5 * ‖z‖ ≤ z.re

private lemma Adm.inv_sub (h : Adm a c k w t) (v : valid c k w t)
    (hs : s ∈ Icc 0 t) (hp : ∀ r ∈ Icc 0 t, narrow (contour c k w r)) :
    InCone (invD c k w t - invD c k w s) := by
  have mv := variation (f := invD c k w) (g := fun r => 4 / 3 * (invD c k w r).re) hs.2
  unfold InCone
  rw [Complex.sub_re]
  refine (mul_le_mul_of_nonneg_left (mv ?_) (by norm_num)).trans ?_
  · intro r hr
    have ht : r ∈ Icc 0 t := ⟨hs.1.trans hr.1, hr.2⟩
    have hd := (v.mono ht).inv_deriv h.start.2
    refine ⟨_, _, hd.hasDerivWithinAt, ((deriv_re hd).const_mul _).hasDerivWithinAt, ?_⟩
    have hc := (h.kp (hp r ht)).1
    unfold InCone at hc
    est [hc]
  · est

private lemma Adm.inv_of_narrow (h : Adm a c k w t) (v : valid c k w t)
    (hp : ∀ r ∈ Icc 0 t, narrow (contour c k w r)) :
    InCone (invD c k w t) := by
  have h0 : InCone (invD c k w 0) := by
    rw [invD, contour_zero]
    exact h.start.1.inv
  simpa only [sub_add_cancel] using
    (h.inv_sub v (left_mem_Icc.mpr h.time) hp).add h0

public lemma bootstrap {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hs : f s ≤ c)
    (h : ∀ r ∈ Icc s t, (∀ x ∈ Icc s r, f x ≤ c) → f r < c) :
    ∀ r ∈ Icc s t, f r ≤ c := by
  have hc : IsClosed ((f ⁻¹' Iic c) ∩ Icc s t) := by
    rw [inter_comm]
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  intro r hr
  refine hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs ?_ hr
  intro u hu hi
  have hu' := Ico_subset_Icc_self hu
  exact ((hf u hu').mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hu)).tendsto
    (ge_mem_nhds (h u hu' fun _ hx => hi hx))

private lemma Adm.improve (h : Adm a c k w t) (v : valid c k w t)
    (hp : ∀ r ∈ Icc 0 t, narrow (contour c k w r)) :
    4 / 5 * ‖contour c k w t‖ < (contour c k w t).re ∧ ‖w‖ ≤ 2 * ‖contour c k w t‖ := by
  refine Sector.improve (h.either v) ?_ ?_ (v.nonzero h.start.2)
  · exact (mul_nonneg (by norm_num) (norm_nonneg _)).trans (hp t ⟨h.time, le_rfl⟩)
  · simpa only [invD, inv_inv] using (h.inv_of_narrow v hp).inv

private lemma Adm.narrow (h : Adm a c k w t) (v : valid c k w t) :
    ∀ r ∈ Icc 0 t, narrow (contour c k w r) := by
  have hc : ContinuousOn (contour c k w) (Icc 0 t) :=
    fun _ hr => (v.mono hr).deriv.continuousAt.continuousWithinAt
  intro r hr
  refine sub_nonpos.mp (bootstrap ((hc.norm.const_mul (4 / 5)).sub
    (Complex.continuous_re.comp_continuousOn hc)) ?_ ?_ r hr)
  · dsimp
    rw [contour_zero, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg h.cpos.le]
    est [h.cpos]
  · intro s hs hi
    exact sub_neg.mpr ((h.mono hs).improve (v.mono hs)
      (fun _ hx => sub_nonpos.mp (hi _ hx))).1

private lemma Adm.inv (h : Adm a c k w t) (v : valid c k w t) : InCone (invD c k w t) :=
  h.inv_of_narrow v (h.narrow v)

private lemma Adm.drift_aux (h : Adm a c k w t) (v : valid c k w t) :
    ‖vel k w (contour c k w t)‖ ≤ 10 * -(vel k w (contour c k w t)).re :=
  h.speed (by simpa only [invD, inv_inv] using (h.inv v).inv)

private lemma Adm.re_mono (h : Adm a c k w t) (v : valid c k w t) (hs : s ∈ Icc 0 t) :
    (contour c k w t).re ≤ (contour c k w s).re := by
  have hd (r) (hr : r ∈ Icc 0 t) := deriv_re (v.mono hr).deriv
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) ?_
    hs (right_mem_Icc.mpr h.time) hs.2
  intro r hr
  have hr := interior_subset hr
  est [(h.mono hr).drift_aux (v.mono hr)]

private lemma Adm.bounds (h : Adm a c k w t) (v : valid c k w t) :
    (contour c k w t).re ∈ Ioc 0 c ∧ ‖contour c k w t‖ ≤ 2 * c := by
  have hle := h.re_mono v (left_mem_Icc.mpr h.time)
  rw [contour_zero, Complex.ofReal_re] at hle
  have him := (h.improve v (h.narrow v)).1
  refine ⟨⟨?_, hle⟩, ?_⟩ <;> est [hle, him]

private lemma Adm.valid (h : Adm a c k w t) : valid c k w t := by
  refine ode.mem_times_of_compact (mem_univ _)
    ((isCompact_singleton (x := (k, w))).prod (isCompact_closedBall (0 : ℂ) (2 * c)))
    (subset_univ _) ?_
  rw [uIoo_of_le h.time]
  intro u hu v
  rw [flow_eq]
  exact ⟨rfl, mem_closedBall_zero_iff.mpr ((h.mono (Ioo_subset_Icc_self hu)).bounds v).2⟩

/-! ### Conclusions -/

public section

lemma Adm.deriv (h : Adm a c k w t) :
    HasDerivAt (contour c k w) (vel k w (contour c k w t)) t :=
  h.valid.deriv

lemma Adm.re (h : Adm a c k w t) : (contour c k w t).re ∈ Ioc 0 c :=
  (h.bounds h.valid).1

lemma Adm.bound (h : Adm a c k w t) : ‖contour c k w t‖ ≤ 2 * c :=
  (h.bounds h.valid).2

/-- Drift controls speed. -/
lemma Adm.drift (h : Adm a c k w t) :
    ‖vel k w (contour c k w t)‖ ≤ 10 * -(vel k w (contour c k w t)).re :=
  h.drift_aux h.valid

lemma Adm.nz (h : Adm a c k w t) : D w (contour c k w t) ≠ 0 :=
  h.valid.nonzero h.start.2

lemma Adm.d_mono (h : Adm a c k w t) (hs : s ∈ Icc 0 t) :
    ‖D w (contour c k w t)‖ ≤ ‖D w (contour c k w s)‖ := by
  have hs' := h.mono hs
  have hi := (hs'.inv hs'.valid).norm_add (h.inv_sub h.valid hs (h.narrow h.valid))
  rw [add_sub_cancel, invD, invD, norm_inv, norm_inv] at hi
  exact (inv_le_inv₀ (norm_pos_iff.mpr hs'.nz) (norm_pos_iff.mpr h.nz)).mp hi

private lemma Adm.inv_growth (h : Adm a c k w t) :
    a * (contour c k w t).re / 2 * t ≤ ‖invD c k w t‖ := by
  have mv : ‖a * (contour c k w t).re / 2 * t - a * (contour c k w t).re / 2 * 0‖ ≤
      (invD c k w t).re - (invD c k w 0).re := by
    refine variation (f := fun r => a * (contour c k w t).re / 2 * r)
      (g := fun r => (invD c k w r).re) h.time (fun r hr => ?_)
    refine ⟨_, _, ((hasDerivAt_id' r).const_mul _).hasDerivWithinAt,
      (deriv_re ((h.mono hr).valid.inv_deriv h.start.2)).hasDerivWithinAt, ?_⟩
    rw [Real.norm_eq_abs]
    est [h.apos, h.re.1, h.re_mono h.valid hr, (h.kp (h.narrow h.valid r hr)).2]
  rw [mul_zero, sub_zero, Real.norm_eq_abs] at mv
  have h0 := h.mono (left_mem_Icc.mpr h.time)
  have hi := h0.inv h0.valid
  unfold InCone at hi
  est [hi, mv, Complex.re_le_norm (invD c k w t)]

/-- Uniform approach to speed. In the sector case this quantifies convergence
to `w` as `t → ∞`. In the disk case we have a time range such as `horizon`. -/
lemma Adm.tail (h : Adm a c k w t) :
    a * t * ‖contour c k w t - w‖ ^ 3 ≤ 128 := by
  obtain ⟨hp, hw⟩ := h.improve h.valid (h.narrow h.valid)
  have hcub := cubic (h.either h.valid) hp hw
  have hi := h.inv_growth
  rw [invD, norm_inv] at hi
  est [h.apos, h.time, hi, hcub, norm_pos_iff.mpr h.nz]

lemma Adm.analytic (h : Adm a c k w t) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => contour c x.1 x.2 t) (k, w) := by
  have hd : Differentiable ℂ ode.vec := by
    change Differentiable ℂ (fun x : (ℂ × ℂ) × ℂ => ((0 : ℂ × ℂ), vel x.1.1 x.1.2 x.2))
    unfold vel D
    cd
  have ha := DifferentiableOn.analyticOnNhd_banach (ode.differentiableOn_flow_complex
    hd.differentiableOn t)
    (ode.isOpen_source t) _ h.valid
  exact (analyticAt_snd.fun_comp ha).fun_comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

open scoped ComplexConjugate in
lemma Adm.ofReal {k w : ℝ} (h : Adm a c k w t) :
    ((contour c k w t).re : ℂ) = contour c k w t := by
  let C := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  let L := (C.prodMap C).prodMap C
  have hm (x) (_ : x ∈ ode.dom) : L (ode.vec x) = (1 : ℝ) • ode.vec (L x) := by
    rw [one_smul]
    refine Prod.ext (map_zero (C.prodMap C)) ?_
    change conj (vel x.1.1 x.1.2 x.2) = vel (conj x.1.1) (conj x.1.2) (conj x.2)
    simp only [vel, D, map_neg, map_mul, map_pow, map_div₀, map_sub, map_ofNat]
  have he := (ode.flow_map ode 1 L (fun _ _ => mem_univ _) hm h.valid).2
  have h0 : L ((k, w), c) = (((k : ℂ), (w : ℂ)), (c : ℂ)) :=
    Prod.ext (Prod.ext (Complex.conj_ofReal _) (Complex.conj_ofReal _)) (Complex.conj_ofReal _)
  rw [one_mul, h0] at he
  have he' : contour c k w t = conj (contour c k w t) := congrArg Prod.snd he
  vector [he']

lemma Adm.right {k w : ℝ} (h : Adm a c k w t) :
    (contour c k w t).re ∈ Ioc w c := by
  refine ⟨?_, h.re.2⟩
  have hd : 0 < (D w (contour c k w t)).re :=
    (show 0 < 3 / 4 * ‖D w (contour c k w t)‖ by
      est [norm_pos_iff.mpr h.nz]).trans_le (show InCone _ by
        simpa only [invD, inv_inv] using (h.inv h.valid).inv)
  rw [← h.ofReal, d_re, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re] at hd
  est [hd, h.re.1]

private lemma Adm.dist_le {ε : ℝ} (he : 0 < ε) (h : Adm a c k w t)
    (ht : 128 ≤ a * t * ε ^ 3) : dist (contour c k w t) w ≤ ε := by
  have hp : 0 < a * t := by est [ht, he]
  rw [dist_eq_norm]
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) he.le
    (le_of_mul_le_mul_left (h.tail.trans ht) hp)

lemma Adm.eventual_tail (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ {c k w}, Adm a c k w t → dist (contour c k w t) w ≤ ε := by
  refine ⟨128 / (a * ε ^ 3), ?_⟩
  intro t ht c k w h
  exact h.dist_le he (by est [ha, ht, he])

lemma Adm.tendsto (ha : 0 < a) (h : ∀ t ≥ 0, Adm a c k w t) :
    Tendsto (contour c k w) atTop (𝓝 w) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨T, hT⟩ := Adm.eventual_tail ha (half_pos he)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 0]
    with t ht h0 using (hT t ht (h t h0)).trans_lt (half_lt_self he)

variable {ρ : ℝ}

/-- The time where we will splice in the disk approximation. -/
@[expose] def horizon (a ρ : ℝ) : ℝ := 1 / (a * ρ ^ 3)

lemma horizon_pos (ha : 0 < a) (hr : 0 < ρ) : 0 < horizon a ρ := by
  unfold horizon; positivity

lemma Adm.disk (ha : 0 < a) (hc : 0 < c) (hk : ‖k - a‖ ≤ a / 100) (hr : 0 < ρ)
    (hrc : ρ ≤ c) (hw : ‖w‖ ≤ ρ / 100) :
    Adm a c k w (horizon a ρ) :=
  ⟨ha, hc, hk, by est [hw, hrc], (horizon_pos ha hr).le, .inr (by unfold horizon; est [ha, hr, hw])⟩

lemma Adm.after (h : Adm a c k w t) (hr : 0 < ρ) (ht : horizon a ρ ≤ t)
    (hw : ‖w‖ ≤ ρ / 100) : ‖contour c k w t‖ < 8 * ρ := by
  have he : 0 < 6 * ρ := by positivity
  unfold horizon at ht
  est [h.dist_le he (by est [ht, h.apos, hr]), hw, hr]

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

end

/-!
## A sectorial end system and the weighted norm

Isolate the analytic problem of W3–4. See `Model`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

class CB (E : Type) where
  [ng : NormedAddCommGroup E]
  [ns : NormedSpace ℂ E]
  [complete : CompleteSpace E]

namespace CB

attribute [implicit_reducible] ng ns

instance : CB ℂ := {}

section

variable (E : Type) [b : CB E]

scoped instance (priority := 1001) : NormedAddCommGroup E := b.ng
scoped instance (priority := 1001) : SeminormedAddCommGroup E := b.ng.toSeminormedAddCommGroup
scoped instance (priority := 1001) : AddCommGroup E := b.ng.toAddCommGroup
scoped instance (priority := 1001) : AddCommMonoid E := b.ng.toAddCommMonoid
scoped instance (priority := 1001) : AddMonoid E := b.ng.toAddMonoid
scoped instance (priority := 1001) : AddGroup E := b.ng.toAddGroup
scoped instance (priority := 1001) : Add E := b.ng.toAdd
scoped instance (priority := 1001) : Zero E := b.ng.toZero
scoped instance (priority := 1001) : Neg E := b.ng.toNeg
scoped instance (priority := 1001) : Sub E := b.ng.toSub
scoped instance (priority := 1001) : Norm E := b.ng.toNorm
scoped instance (priority := 1001) : MetricSpace E := b.ng.toMetricSpace
scoped instance (priority := 1001) : PseudoMetricSpace E := b.ng.toPseudoMetricSpace
scoped instance (priority := 1001) : UniformSpace E := b.ng.toUniformSpace
scoped instance (priority := 1001) : TopologicalSpace E := b.ng.toUniformSpace.toTopologicalSpace
scoped instance (priority := 1001) : Dist E := b.ng.toDist

scoped instance (priority := 1001) : NormedSpace ℂ E := b.ns
scoped instance (priority := 1001) : Module ℂ E := b.ns.toModule
scoped instance (priority := 1001) : SMul ℂ E := b.ns.toSMul

scoped instance (priority := 1001) : CompleteSpace E := b.complete

include b
scoped instance (priority := 1001) : NormedSpace ℝ E := inferInstance
scoped instance (priority := 1001) : Module ℝ E := inferInstance
scoped instance (priority := 1001) : SMul ℝ E := inferInstance
scoped instance (priority := 1001) : IsScalarTower ℝ ℂ E := inferInstance
scoped instance (priority := 1001) : IsTopologicalAddGroup E := inferInstance
scoped instance (priority := 1001) : IsUniformAddGroup E := inferInstance
scoped instance (priority := 1001) : ContinuousAdd E := inferInstance
scoped instance (priority := 1001) : ContinuousSub E := inferInstance
scoped instance (priority := 1001) : ContinuousNeg E := inferInstance
scoped instance (priority := 1001) : ContinuousSMul ℂ E := inferInstance
scoped instance (priority := 1001) : ContinuousSMul ℝ E := inferInstance
scoped instance (priority := 1001) : ContinuousConstSMul ℂ E := inferInstance
scoped instance (priority := 1001) : ContinuousConstSMul ℝ E := inferInstance
scoped instance (priority := 1001) : T2Space E := inferInstance

end

instance (E F : Type) [CB E] [CB F] : CB (E × F) := {}

end CB

/-! ### Phase and loops -/

scoped instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

abbrev Phase := AddCircle (2 * π)
abbrev Loop (E : Type) [TopologicalSpace E] := C(Phase, E)

open scoped CB

instance (E : Type) [CB E] : CB (Loop E) := {}

/-- Our error space: a weighted action error and other variables. -/
abbrev V (B : Type) := ℂ × B

variable {B : Type} [CB B]

/-- Rescale action. -/
def scale (d : ℂ) : V B →L[ℂ] V B :=
  ((d • ContinuousLinearMap.id ℂ ℂ).prodMap (ContinuousLinearMap.id ℂ B))

lemma scale_apply (d : ℂ) (y : V B) : scale d y = (d * y.1, y.2) := rfl

lemma scale_inv {d : ℂ} (h : d ≠ 0) (y : V B) :
    scale d⁻¹ (scale d y) = y ∧ scale d (scale d⁻¹ y) = y := by
  constructor
  · exact Prod.ext (inv_mul_cancel_left₀ h y.1) rfl
  · exact Prod.ext (mul_inv_cancel_left₀ h y.1) rfl

lemma scale_zero (d : ℂ) (b : B) : scale d (0, b) = (0, b) :=
  Prod.ext (mul_zero _) rfl

lemma scale_norm {d : ℂ} (h : ‖d‖ ≤ 1) (y : V B) : ‖scale d y‖ ≤ ‖y‖ := by
  rw [scale_apply, Prod.norm_mk, norm_mul]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) h) le_rfl

lemma scale_pair_norm {d e : ℂ} (h : ‖e‖ ≤ ‖d‖) (y : V B) :
    ‖scale d⁻¹ (scale e y)‖ ≤ ‖y‖ := by
  have he : scale d⁻¹ (scale e y) = scale (d⁻¹ * e) y := Prod.ext (mul_assoc ..).symm rfl
  rw [he]
  refine scale_norm ?_ _
  rw [norm_mul, norm_inv]
  est [h]

/--
Data for the complex continuation. `x=(w, m)` where `w` is speed and
`m` holds external parameters. We follow the real (reference) phase contour

    p' = v = -k(x) D², D = (p²-w²)/2, phase = t + ψ,

starting `p` at the cut. In terms of an error variable `y(t)` in `V B` and

    X = S y = scale (D^4) y,

the equation is

    X' = v • S (G(x, p, y)(t+ψ)),

and we prescribe the limit `y(∞)=(0, b)`. We will study dependence of
the cut value on `(w, m, b)`.
-/
structure Model (M B : Type) [CB M] [CB B] where
  a : ℝ
  k : ℂ × M → ℂ
  G : (ℂ × M) × ℂ × V B → Loop (V B)
  pos : 0 < a
  value : k 0 = a
  hol_k : AnalyticAt ℂ k 0
  hol_G : AnalyticAt ℂ G 0

/-! ### The disk approximation hypothesis (W4) -/

namespace Model

variable {M : Type} [CB M] (S : Model M B)

/-- A tail profile at scale `ρ`; for `p` near both roots simultaneously. Variables
`((x, b), p)`, with `x=(w, m)`. -/
def Profile (x : ℂ × M) (b : B) (ρ ε η : ℝ)
    (Y : (((ℂ × M) × B) × ℂ) → Loop (V B)) : Prop :=
  (∀ p, ‖p‖ < 8 * ρ → AnalyticAt ℂ Y ((x, b), p) ∧ ‖Y ((x, b), p)‖ ≤ η) ∧
  (∀ s, Y ((x, b), x.1) s = (0, b)) ∧
  ∀ (f : ℝ → ℂ) (ψ t : ℝ),
    ‖f t‖ < 8 * ρ → D x.1 (f t) ≠ 0 →
    let v := vel (S.k x) x.1 (f t)
    let y := fun (r : ℝ) => Y ((x, b), f r) ((r + ψ : ℝ) : Phase)
    HasDerivAt f v t → ∃ z,
      HasDerivAt (fun r => scale (D x.1 (f r) ^ 4) (y r))
        (scale (D x.1 (f t) ^ 4) (v • z)) t ∧
      dist z (S.G (x, f t, y t) ((t + ψ : ℝ) : Phase)) ≤ ε

/-- Exponential accuracy of the tail profiles on `ρ`-scale disks at infinity. -/
def Disk : Prop :=
  ∀ η > 0, ∃ d > 0, ∃ r > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ Y,
    ∀ (x : ℂ × M) (b : B), ‖x.1‖ < 8 * ρ → ‖x.2‖ < r → ‖b‖ < r →
    S.Profile x b ρ (Real.exp (-d / ρ ^ 3)) η Y

end Model

/-! ### A working patch -/

variable {M : Type} [CB M]

/-- Bounds on a fixed patch, cut `c`, and phase reference `ψ`. -/
structure Patch (S : Model M B) where
  r : ℝ
  L : ℝ
  c : ℝ
  ψ : ℝ
  r_pos : 0 < r
  r_le : r ≤ 1
  L_ge : 1 ≤ L
  c_pos : 0 < c
  small : 40 * L * c < r
  near (x) : ‖x‖ ≤ r → ‖S.k x - S.a‖ ≤ S.a / 100
  hol_k (x) : ‖x‖ ≤ r → AnalyticAt ℂ S.k x
  hol_G (u) : ‖u‖ ≤ r → AnalyticAt ℂ S.G u
  bound (u) : ‖u‖ ≤ r → ‖S.G u‖ ≤ L
  lip (u v) : ‖u‖ ≤ r → ‖v‖ ≤ r → dist (S.G u) (S.G v) ≤ L * dist u v

open Metric in
lemma Model.patch (S : Model M B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ ψ, ∃ P : Patch S, P.c = c ∧ P.ψ = ψ ∧ P.r ≤ δ := by
  have hk : ∀ᶠ x in 𝓝 0, ‖S.k x - S.a‖ ≤ S.a / 100 :=
    ((S.hol_k.continuousAt.sub continuousAt_const).norm).eventually
      (ge_mem_nhds (show ‖S.k 0 - S.a‖ < S.a / 100 by
        rw [S.value, sub_self, norm_zero]; est [S.pos]))
  obtain ⟨s, hs, hk⟩ := nhds_basis_closedBall.mem_iff.mp (hk.and S.hol_k.eventually_analyticAt)
  obtain ⟨K, U, hU, hlip⟩ := S.hol_G.hasStrictFDerivAt.exists_lipschitzOnWith
  let L := max (‖S.G 0‖ + 1) (K : ℝ)
  have hL : 1 ≤ L := by unfold L; est
  have hb := S.hol_G.continuousAt.norm.eventually
    (ge_mem_nhds (show ‖S.G 0‖ < L by unfold L; est))
  obtain ⟨u, hu, hg⟩ := nhds_basis_closedBall.mem_iff.mp
    (S.hol_G.eventually_analyticAt.and (hb.and (eventually_mem_set.mpr hU)))
  let r := min (min 1 δ) (min s u)
  obtain ⟨⟨hr₁, hrδ⟩, hrs, hru⟩ : (r ≤ 1 ∧ r ≤ δ) ∧ r ≤ s ∧ r ≤ u := by
    simpa only [le_min_iff] using (show r ≤ min _ _ from le_rfl)
  have hr : 0 < r := lt_min (lt_min zero_lt_one hδ) (lt_min hs hu)
  have hk' x (hx : ‖x‖ ≤ r) := hk (mem_closedBall_zero_iff.mpr (hx.trans hrs))
  have hg' x (hx : ‖x‖ ≤ r) := hg (mem_closedBall_zero_iff.mpr (hx.trans hru))
  have ht : Tendsto (fun c => 40 * L * c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto.const_mul (40 * L)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hr)] with c hc ht ψ
  refine ⟨⟨r, L, c, ψ, hr, hr₁, hL, hc, ht, fun x hx => (hk' x hx).1, fun x hx => (hk' x hx).2,
    fun x hx => (hg' x hx).1, fun x hx => (hg' x hx).2.1, ?_⟩, rfl, rfl, hrδ⟩
  intro x y hx hy
  exact (hlip.dist_le_mul _ (hg' x hx).2.2 _ (hg' y hy).2.2).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

namespace Patch

variable {S : Model M B} (P : Patch S)

lemma L_pos : 0 < P.L := lt_of_lt_of_le zero_lt_one P.L_ge

/-- Momentum, velocity, scaling, and field along the contour. -/
def p (x : ℂ × M) (t : ℝ) := contour P.c (S.k x) x.1 t
def v (x : ℂ × M) (t : ℝ) := vel (S.k x) x.1 (P.p x t)
def d (x : ℂ × M) (t : ℝ) := D x.1 (P.p x t) ^ 4
def g (x : ℂ × M) (t : ℝ) (y : V B) := S.G (x, P.p x t, y) ((t + P.ψ : ℝ) : Phase)

/-- Parameters for which we work up to time `t`. -/
structure Valid (x : ℂ × M) (t : ℝ) : Prop extends Adm S.a P.c (S.k x) x.1 t where
  norm : ‖x‖ ≤ P.r

namespace Valid

variable {P} {x : ℂ × M} {s t : ℝ}

lemma mono (h : P.Valid x t) (hs : s ∈ Icc 0 t) : P.Valid x s :=
  ⟨h.toAdm.mono hs, h.norm⟩

lemma p_bound (h : P.Valid x t) : ‖P.p x t‖ ≤ P.r :=
  h.toAdm.bound.trans (by est [P.small, P.L_ge, P.c_pos])

lemma d_ne (h : P.Valid x t) : P.d x t ≠ 0 :=
  pow_ne_zero _ h.nz

lemma d_mono (h : P.Valid x t) (hs : s ∈ Icc 0 t) :
    ‖P.d x t‖ ≤ ‖P.d x s‖ := by
  rw [d, d, norm_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.toAdm.d_mono hs) _

lemma input (h : P.Valid x t) {y : V B} (hy : ‖y‖ ≤ P.r) :
    ‖(x, P.p x t, y)‖ ≤ P.r :=
  max_le h.norm (max_le h.p_bound hy)

lemma g_bound (h : P.Valid x t) {y : V B} (hy : ‖y‖ ≤ P.r) :
    ‖P.g x t y‖ ≤ P.L :=
  (ContinuousMap.norm_coe_le_norm ..).trans (P.bound _ (h.input hy))

lemma g_lip (h : P.Valid x t) {y z : V B} (hy : ‖y‖ ≤ P.r) (hz : ‖z‖ ≤ P.r) :
    dist (P.g x t y) (P.g x t z) ≤ P.L * dist y z := by
  refine (ContinuousMap.dist_apply_le_dist ..).trans ?_
  simpa [Prod.dist_eq] using P.lip _ _ (h.input hy) (h.input hz)

lemma denom_le (h : P.Valid x t) : ‖D x.1 (P.p x t)‖ ≤ 1 := by
  rw [D, norm_div, Complex.norm_ofNat]
  have hw : ‖x.1‖ ≤ 1 := (le_max_left ..).trans (h.norm.trans P.r_le)
  est [norm_pow x.1 2, norm_pow (P.p x t) 2, hw, h.p_bound.trans P.r_le]

lemma d_le (h : P.Valid x t) : ‖P.d x t‖ ≤ 1 := by
  rw [d, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h.denom_le

lemma v_le (h : P.Valid x t) : ‖P.v x t‖ ≤ 2 * S.a := by
  rw [v, vel, norm_neg, norm_mul, norm_pow]
  est [h.near, Complex.norm_real S.a, Real.norm_of_nonneg S.pos.le, h.denom_le]

lemma deriv_p (h : P.Valid x t) : HasDerivAt (P.p x) (P.v x t) t := h.deriv

lemma v_cont (h : P.Valid x t) : ContinuousAt (P.v x) t :=
  (continuousAt_const.mul
    ((((h.deriv_p.continuousAt.pow 2).sub continuousAt_const).div_const _).pow 2)).neg

lemma d_cont (h : P.Valid x t) : ContinuousAt (P.d x) t :=
  (((h.deriv_p.continuousAt.pow 2).sub continuousAt_const).div_const _).pow 4

lemma g_cont (h : P.Valid x t) {I : Set ℝ} {y : ℝ → V B}
    (hy : ContinuousWithinAt y I t) (hb : ‖y t‖ ≤ P.r) :
    ContinuousWithinAt (fun s => P.g x s (y s)) I t :=
  ((P.hol_G _ (h.input hb)).continuousAt.comp_continuousWithinAt
    (f := fun s => (x, P.p x s, y s)) (x := t)
    (continuousWithinAt_const.prodMk
      (h.deriv_p.continuousAt.continuousWithinAt.prodMk hy))).eval
    (((AddCircle.continuous_mk' (2 * π)).comp
      (continuous_id.add (continuous_const (y := P.ψ)))).continuousWithinAt)

lemma hol_p (h : P.Valid x t) : AnalyticAt ℂ (fun x => P.p x t) x :=
  h.analytic.fun_comp_of_eq ((P.hol_k _ h.norm).prod analyticAt_fst) rfl

lemma hol_v (h : P.Valid x t) : AnalyticAt ℂ (fun x => P.v x t) x := by
  unfold v vel D
  cd [P.hol_k _ h.norm, h.hol_p]

lemma hol_d (h : P.Valid x t) : AnalyticAt ℂ (fun x => P.d x t) x := by
  unfold d D
  cd [h.hol_p]

lemma hol_g (h : P.Valid x t) {y : V B} (hy : ‖y‖ ≤ P.r) :
    AnalyticAt ℂ (fun u => P.g u.1 t u.2) (x, y) := by
  change AnalyticAt ℂ (fun u => ContinuousMap.evalCLM ℂ ((t + P.ψ : ℝ) : Phase)
    (S.G (u.1, P.p u.1 t, u.2))) (x, y)
  cd [P.hol_G _ (h.input hy), h.hol_p]

end Valid

end Patch

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

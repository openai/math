module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Sampling integrals with a pass

Estimate an integral at a single hyperpoint, with a volume factor.
One can combine information from several passes by adding their toll functions.

For example:

* an AE condition is free in a pass;
* any L¹-controlled function can be required controlled at the point,
  after multiplying by the volume factor;
* for a cheap list of regions, if the point belongs to one of them,
  we can require that the volume factor is controlled by the size of
  that region.

The accounting is done with the specified budget.

This file also contains the main applications for analytic ray estimates:

* `Columns.transfer`, `Columns.double`: a Schur test, allowing a primitive
  in one variable;
* `Frequency.row`, `Frequency.columns`: inverse time distance kernel;
* `Frequency.tube`: volume bound in space using the thin coordinate;
* `Prim`: a pointwise primitive estimate, including its passage through an integral.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix RealArith Ultra.Grow

open Ultra Filter MeasureTheory Set
open scoped Real

variable {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable [NormedAddCommGroup E]

/--
To estimate an integral in μ with budget b, we can test points x with a volume
factor v > 0, assuming W(x, v).
-/
def Pass (b : Budget) (μ : Hy (Measure X)) (W : Hy X → Hy ℝ → Prop) : Prop :=
  ∃ (g : Hy (X → ℝ)) (s : Hy (Set X)),
    Ev (Integrable g μ ∧ ∀ᵐ x ∂μ, x ∈ s) ∧
    ((∫ x, |g x| ∂μ) ≲[b] 1) ∧
    ∀ (x : Hy X) (v : Hy ℝ), Ev (0 < v) → Ev (x ∈ s) →
      (v * g x ≲[b] 1) → W x v

namespace Pass

variable {b : Budget} {μ : Hy (Measure X)} {W U : Hy X → Hy ℝ → Prop}

lemma mono (h : Pass b μ W)
    (le : ∀ (x : Hy X) (v : Hy ℝ), Ev (0 < v) → W x v → U x v) : Pass b μ U := by
  obtain ⟨g, s, hg, cheap, ok⟩ := h
  exact ⟨g, s, hg, cheap, fun x v p i e => le x v p (ok x v p i e)⟩

lemma ae {p : Hy (X → Prop)} (h : Ev (∀ᵐ x ∂μ, p x)) :
    Pass b μ (fun x _ => Ev (p x)) :=
  ⟨0, {x | p x}, h.mono (fun e => ⟨integrable_zero .., e⟩),
    by simp; ugrow [], fun _ _ _ i _ => i⟩

lemma and (h : Pass b μ W) (h' : Pass b μ U) :
    Pass b μ (fun x v => W x v ∧ U x v) := by
  obtain ⟨g, s, hg, c, w⟩ := h
  obtain ⟨g', s', hg', c', u⟩ := h'
  refine ⟨fun x => |g x|+|g' x|, s ∩ s', ?_, ?_, fun x v p i e => ?_⟩
  · filter_upwards [hg, hg'] with _ a a'
    exact ⟨a.1.abs.add a'.1.abs, a.2.and a'.2⟩
  · exact Budget.Bound.trans (.of_ev_eq (by
      filter_upwards [hg, hg'] with _ a a'
      rw [← integral_add a.1.abs a'.1.abs]
      congr; ext; exact abs_of_nonneg (by positivity))) (c.add c')
  · exact ⟨w x v p (i.mono And.left) (by ugrow [e]),
      u x v p (i.mono And.right) (by ugrow [e])⟩

private lemma calibrate {F G B : ℝ} (hg : 0 ≤ G) (hb : 0 ≤ B)
    (h : ∀ v : ℝ, 0 < v → v * G ≤ 1 → v * F ≤ B) : F ≤ B*G := by
  rcases hg.eq_or_lt with hz|hp
  · subst G
    rw [mul_zero]
    by_contra! hf
    have H := h ((B+1)/F) (by positivity) (by simp)
    rw [div_mul_cancel₀ _ hf.ne'] at H
    rarith [H]
  rw [← div_le_iff₀ hp, div_eq_mul_inv, mul_comm]
  exact h _ (by positivity) (by rw [inv_mul_cancel₀ hp.ne'])

private lemma major (h : Pass b μ W) {f : Hy (X → E)} {A : Hy ℝ}
    (check : ∀ (x : Hy X) (v : Hy ℝ), Ev (0 < v) → W x v → v * ‖f x‖ ≲[b] A) :
    ∃ g : Hy (X → ℝ), (∫ x, g x ∂μ) ≲[b] A ∧
      Ev (Integrable g μ ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) := by
  cases isEmpty_or_nonempty X
  · exact ⟨0, by simp; ugrow [],
      .of_forall ⟨integrable_zero .., .of_forall isEmptyElim⟩⟩
  obtain ⟨g, s, hg, c, w⟩ := h
  obtain ⟨C, hC, pos, cost⟩ := b.uniform
    (fun z : X × ℝ => z.1 ∈ s ∧ 0 < z.2 ∧ z.2*|g z.1| ≤ 1)
    (fun z => z.2*‖f z.1‖) (fun _ => A)
    (fun z hz => check z.1 z.2 hz.right.left
      (w _ _ hz.right.left hz.left (by ugrow [hz.right])))
  refine ⟨fun x => (C*|A|)*|g x|, ?_, ?_⟩
  · simp only [integral_const_mul]
    ugrow [hC, c]
  · filter_upwards [hg, cost, pos] with _ t d p
    refine ⟨t.1.abs.const_mul _, t.2.mono (fun x hx => ?_)⟩
    refine calibrate (abs_nonneg _) (by positivity) (fun v pv gv => ?_)
    exact (le_abs_self _).trans (d (x, v) ⟨hx, pv, gv⟩)

lemma integrable (h : Pass b μ W) {f : Hy (X → E)} (hm : Ev (AEStronglyMeasurable f μ))
    (A : Hy ℝ) (check : ∀ (x : Hy X) (v : Hy ℝ), Ev (0 < v) → W x v → v * ‖f x‖ ≲[b] A) :
    Ev (Integrable f μ) := by
  obtain ⟨g, -, hg⟩ := h.major check
  filter_upwards [hg, hm] with _ hg hm
  exact hg.1.mono' hm hg.2

lemma norm_integral [NormedSpace ℝ E] (h : Pass b μ W)
    {f : Hy (X → E)} {A : Hy ℝ}
    (check : ∀ (x : Hy X) (v : Hy ℝ), Ev (0 < v) → W x v → v * ‖f x‖ ≲[b] A) :
    ‖∫ x, f x ∂μ‖ ≲[b] A := by
  obtain ⟨g, c, hg⟩ := h.major check
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (hg.mono fun t => norm_integral_le_of_norm_le t.1 t.2)) c

lemma integral (h : Pass b μ W) {f : Hy (X → ℝ)} {A : Hy ℝ}
    (check : ∀ (x : Hy X) (v : Hy ℝ), Ev (0 < v) → W x v → v * f x ≲[b] A) :
    (∫ x, f x ∂μ) ≲[b] A := by
  ugrow [h.norm_integral (f := f) (A := A) (fun x v p w => by ugrow [check x v p w])]

lemma one {g : Hy (X → ℝ)} (h : Ev (Integrable g μ ∧ 0 ≤ᵐ[μ] g)) :
    Pass b μ (fun x v => v * g x ≲[b] ∫ x, g x ∂μ) := by
  by_cases hz : Ev ((∫ x, g x ∂μ) = 0)
  · refine (ae (p := fun x => g x = 0) (b := b) ?_).mono
      (fun _ _ _ he => by ugrow [he])
    filter_upwards [h, hz] with _ h hz
    exact (integral_eq_zero_iff_of_nonneg_ae h.2 h.1).mp hz
  refine ⟨fun x => g x / ∫ y, g y ∂μ, univ,
    h.mono (fun t => ⟨t.1.div_const _, .of_forall fun _ => trivial⟩),
    .of_ev_eq ?_, fun x v _ _ e => by ugrow [e, ev_not.mpr hz]⟩
  filter_upwards [h, ev_not.mpr hz] with _ h nz
  simp only [abs_div, integral_div]
  rw [integral_congr_ae (h.2.mono fun _ t => abs_of_nonneg t),
    abs_of_nonneg (integral_nonneg_of_ae h.2), div_self nz]

lemma restrict (h : Pass b μ W) (s : Hy (Set X)) :
    Pass b (μ.restrict s) W := by
  obtain ⟨g, t, hg, c, w⟩ := h
  exact ⟨g, t, hg.mono (fun t => ⟨t.1.restrict, ae_restrict_of_ae t.2⟩),
    Budget.Bound.trans (.of_le (.of_forall (integral_nonneg (fun _ => abs_nonneg _)))
      (hg.mono fun t => setIntegral_le_integral t.1.abs
        (.of_forall fun _ => abs_nonneg _))) c, w⟩

lemma lp_two {μ : Measure X} {f : X → E} (h : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = lpNorm f 2 μ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp) h.aestronglyMeasurable]
  simpa [Real.sqrt_eq_rpow, one_div] using
    (Real.sq_sqrt (integral_nonneg (μ := μ) (fun x => sq_nonneg ‖f x‖))).symm

lemma two {f : Hy (X → E)} (h : Ev (MemLp f 2 μ)) :
    Pass b μ (fun x v => √v * ‖f x‖ ≲[b] lpNorm f 2 μ) := by
  refine (one (b := b) (g := fun x => ‖f x‖^2) ?_).mono (fun x v p e => ?_)
  · filter_upwards [h] with _ h
    refine ⟨?_, .of_forall fun _ => sq_nonneg _⟩
    exact MemLp.integrable_norm_pow (by simpa using h) two_ne_zero
  · ugrow [e, h.mono (fun t => lp_two t)]

private lemma toll {I : Type} {μ : Measure X} (d : Finset I) (s : I → Set X)
    (hs : ∀ i ∈ d, μ (s i) ≠ ⊤) :
    ∃ g : X → ℝ, Integrable g μ ∧ (0 ≤ᵐ[μ] g) ∧ (∫ x, g x ∂μ) ≤ d.card ∧
      ∀ᵐ x ∂μ, ∀ i ∈ d, x ∈ s i → 1 ≤ μ.real (s i) * g x := by
  let f (i : I) : X → ℝ :=
    (toMeasurable μ (s i)).indicator (fun _ => (μ.real (s i))⁻¹)
  have int i (hi : i ∈ d) : Integrable (f i) μ := by
    refine (integrable_indicator_iff (measurableSet_toMeasurable ..)).mpr ?_
    exact integrableOn_const (by rw [measure_toMeasurable]; exact hs i hi) (enorm_ne_top)
  have nn (i : I) (x : X) : 0 ≤ f i x :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x
  refine ⟨fun x => ∑ i ∈ d, f i x, integrable_finsetSum _ int,
    .of_forall fun x => Finset.sum_nonneg (fun i _ => nn i x), ?_, ?_⟩
  · rw [integral_finsetSum _ int]
    simpa using Finset.sum_le_sum (s := d)
      (f := fun i => ∫ x, f i x ∂μ) (g := fun _ => 1)
      (fun i _ => by
        unfold f
        rw [integral_indicator (measurableSet_toMeasurable ..),
          setIntegral_const, smul_eq_mul, measureReal_def, measure_toMeasurable, measureReal_def]
        exact mul_inv_le_one)
  · have nz : ∀ᵐ x ∂μ, ∀ i : d, x ∈ s i → μ (s i) ≠ 0 := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hz : μ (s i) = 0
      · have he : ∀ᵐ x ∂μ, x ∉ s i := by simpa [ae_iff] using hz
        exact he.mono fun _ h x => (h x).elim
      exact .of_forall fun _ _ => hz
    filter_upwards [nz] with x nx
    intro i hi hx
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => f i x) (fun i _ => nn i x) hi)
      measureReal_nonneg)
    unfold f
    rw [indicator_of_mem (subset_toMeasurable μ _ hx), measureReal_def,
      mul_inv_cancel₀ (ENNReal.toReal_pos (nx ⟨i, hi⟩ hx) (hs i hi)).ne']

/-- Charge against all regions in a cheap family, without measurability. -/
lemma regions {I : Type} {d : Hy (Finset I)} (hc : ↑d.card ≲[b] 1)
    {s : Hy (I → Set X)} (hs : Ev (∀ i ∈ d, μ (s i) ≠ ⊤)) :
    Pass b μ (fun x v => ∀ i : Hy I, Ev (i ∈ d ∧ x ∈ s i) →
      v ≲[b] μ.real (s i)) := by
  obtain ⟨g, h⟩ := ev_exists.mp (hs.mono (fun h => toll _ _ h))
  have money : (∫ x, g x ∂μ) ≲[b] 1 :=
    Budget.Bound.trans (.of_le
      (h.mono (fun t => integral_nonneg_of_ae t.2.1)) h.right.right.left) hc
  refine ((one (g := g) (b := b) (h.left.and h.right.left)).and
    (ae h.right.right.right)).mono ?_
  intro x v _ hh i hi
  have ee : Ev (1 ≤ μ.real (s i) * g x) :=
    (hh.2.and hi).mono fun t => t.1 _ t.2.1 t.2.2
  ugrow [ee, hh.1.trans money]

lemma mass (h : Ev (μ univ ≠ ⊤)) :
    Pass b μ (fun _ v => v ≲[b] μ.real univ) :=
  (regions (b := b) (d := {()}) (s := fun _ => univ)
    (by simp; ugrow []) (h.mono fun t _ _ => t)).mono
    (fun _ _ _ hh => hh () (.of_forall ⟨Finset.mem_singleton.mpr rfl, trivial⟩))

lemma integrate_parts {W : Hy ℝ → Hy ℝ → Prop} (h : Pass b volume W)
    {f g : Hy (ℝ → ℂ)} {A : Hy ℝ}
    (hg : Ev (Differentiable ℝ g ∧ HasCompactSupport g))
    (check : ∀ (x : Hy ℝ) (v : Hy ℝ), Ev (0 < v) → W x v →
      v * ‖f x - deriv g x‖ ≲[b] A) :
    ‖∫ x, f x‖ ≲[b] A := by
  by_cases hf : Ev (Integrable f volume)
  · have hm : Ev (Integrable (fun x => f x - deriv g x) volume) :=
      h.integrable (hf.mono (fun t =>
        t.1.sub (measurable_deriv _).aestronglyMeasurable)) A check
    refine Budget.Bound.trans (.of_ev_eq ?_)
      (h.norm_integral (f := fun x => f x - deriv g x) check)
    filter_upwards [hf, hg, hm] with _ hf hg hm
    have hi : Integrable (deriv g) volume := by
      simpa using hf.sub (show Integrable (f - deriv g) volume from hm)
    have e : Tendsto g (atBot ⊔ atTop) (nhds 0) := by
      rw [← cocompact_eq_atBot_atTop, ← coclosedCompact_eq_cocompact]
      exact tendsto_const_nhds.congr' (hasCompactSupport_iff_eventuallyEq.mp hg.2).symm
    rw [integral_sub hf hi, integral_of_hasDerivAt_of_tendsto
      (fun x => (hg.1 x).hasDerivAt) hi (e.mono_left le_sup_left) (e.mono_left le_sup_right),
      sub_self, sub_zero]
  · ugrow [(ev_not.mpr hf).mono (fun t => (congrArg norm (integral_undef t)).trans (norm_zero))]

end Pass

/-- Positive kernel for transferring a pass. Columns have small integral. -/
structure Columns (b : Budget) (μ : Hy (Measure X)) (ν : Hy (Measure Y))
    (D : Hy (X → Y → ℝ)) : Prop where
  regular : Ev (IsFiniteMeasure μ ∧ SFinite ν ∧ Measurable (Function.uncurry D) ∧
    ∃ C, ∀ x y, 0 < D x y ∧ D x y ≤ C)
  cheap (y : Hy Y) : (∫ x, D x y ∂μ) ≲[b] 1

namespace Columns

variable {b : Budget} {μ : Hy (Measure X)} {ν : Hy (Measure Y)} {D : Hy (X → Y → ℝ)}
variable (hd : Columns b μ ν D)
include hd

lemma pos (x : Hy X) (y : Hy Y) : Ev (0 < D x y) := by
  filter_upwards [hd.regular] with _ h
  obtain ⟨_, e⟩ := h.2.2.2
  exact (e x y).1

lemma transfer {W : Hy Y → Hy ℝ → Prop} (h : Pass b ν W) :
    Pass b μ (fun x u => Pass b ν (fun y v => W y (u*v*D x y))) := by
  obtain ⟨g, s, hg, c, w⟩ := h
  have hi : Ev (
      (Integrable (fun x => ∫ y, D x y * |g y| ∂ν) μ ∧
        0 ≤ᵐ[μ] (fun x => ∫ y, D x y * |g y| ∂ν)) ∧
      (∀ᵐ x ∂μ, Integrable (fun y => D x y * |g y|) ν ∧
        0 ≤ᵐ[ν] (fun y => D x y * |g y|)) ∧
      (∫ x, ∫ y, D x y * |g y| ∂ν ∂μ) = ∫ y, (∫ x, D x y ∂μ) * |g y| ∂ν) := by
    filter_upwards [hd.regular, hg] with _ hh hg
    obtain ⟨fm, sf, m, C, e⟩ := hh
    have abs : Integrable (fun z : X × Y => |g z.2|) (μ.prod ν) := by
      simpa only [one_mul] using (integrable_const (μ := μ) (1:ℝ)).mul_prod hg.1.abs
    have int : Integrable (fun z => D z.1 z.2 * |g z.2|) (μ.prod ν) := by
      refine abs.bdd_mul (c := C) m.aestronglyMeasurable (.of_forall fun z => ?_)
      simpa [abs_of_pos (e z.1 z.2).1] using (e z.1 z.2).2
    have nn x y : 0 ≤ D x y * |g y| := mul_nonneg (e x y).1.le (abs_nonneg _)
    refine ⟨⟨int.integral_prod_left, .of_forall (fun x => integral_nonneg (nn x))⟩,
      int.prod_right_ae.mono (fun x hx => ⟨hx, .of_forall (nn x)⟩), ?_⟩
    rw [integral_integral_swap int]
    simp only [integral_mul_const]
  have ok : (∫ y, (∫ x, D x y ∂μ) * |g y| ∂ν) ≲[b] 1 :=
    (Pass.one (g := fun y => |g y|)
      (hg.mono (fun t => ⟨t.1.abs, .of_forall fun _ => abs_nonneg _⟩))).integral
      (fun y v _ e => by ugrow [hd.cheap y, e.trans c])
  refine ((Pass.one hi.left).and (Pass.ae hi.right.left)).mono ?_
  intro x u p hw
  refine ((Pass.one hw.2).and (Pass.ae hg.right)).mono ?_
  intro y v q hv
  exact w y _ (by ugrow [p, q, hd.pos x y]) hv.2
    (by ugrow [hv.1, (hw.1.trans (Budget.Bound.of_ev_eq hi.right.right)).trans ok])

end Columns

namespace Columns

variable {b : Budget} {μ : Hy (Measure X)} {D : Hy (X → ℝ → ℝ)}
variable (hd : Columns b μ volume D)
include hd

/--
A two-step integration estimate. Charge against any needed passes,
including one depending on the outer point (`row`); get to use the inner
uniform pass again on the transferred volume.

Typical use: outer variable s of volume u, inner time t of volume v.
Row pass gives vD ≲ 1 (in the relevant region). With L² costs M, N
on the outer/inner functions f, g, at samples
* √u |f| ≲ M
* √v |g| and √(uvD) |g| ≲ N

Thus uvD |fg| ≲ MN (Schur test). Similar for sup f and L¹(g).
The lemma allows integrating by parts in t with an approximate primitive;
use with zero primitive for plain absolute estimates.
-/
lemma double
    {W : Hy X → Hy ℝ → Prop} (outer : Pass b μ W)
    {U : Hy ℝ → Hy ℝ → Prop} (inner : Pass b volume U)
    {V : Hy X → Hy ℝ → Hy ℝ → Prop} (row : ∀ x : Hy X, Pass b volume (V x))
    {F : Hy (X → ℝ → ℂ)} {A : Hy ℝ}
    (check : ∀ (x : Hy X) (u : Hy ℝ), Ev (0 < u) → W x u →
      ∃ g : Hy (ℝ → ℂ), Ev (Differentiable ℝ g ∧ HasCompactSupport g) ∧
        ∀ (t v : Hy ℝ), Ev (0 < v) → V x t v → U t v → U t (u*v*D x t) →
          u*v*‖F x t - deriv g t‖ ≲[b] A) :
    ‖∫ x, ∫ t, F x t ∂volume ∂μ‖ ≲[b] A := by
  apply (outer.and (hd.transfer inner)).norm_integral
  intro x u p hw
  obtain ⟨g, hg, ok⟩ := check x u p hw.1
  have : ‖∫ t, F x t‖ ≲[b] A/u :=
    (((row x).and inner).and hw.2).integrate_parts hg
      (fun t v q hv => by ugrow [p, ok t v q hv.1.1 hv.1.2 hv.2])
  ugrow [this, p]

end Columns

/-! ## Year budgets -/

open RM

section

variable [Request] [Design] [Scene]

lemma huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨c, hc⟩ := std_zero_iff.mp hx
  price [hc]

lemma gap : m ≺[faint] 1 := by ugrow [huge.one_strict]

lemma coarse_m : m ≐[coarse] 1 := by ugrow [huge.same_poly]

lemma widen : faint ≤ coarse := Budget.subpow_le_poly ..

def radius [Moment] : ℤ := ⌈(Real.log m⁻¹)^2⌉

/-- A cheap log grid covering every polynomial scale. -/
def grid [Moment] : Finset ℤ := Finset.Icc (-radius) radius

lemma grid_cost : ↑grid.card ≲[faint] 1 := by
  simp only [grid, radius, Int.card_Icc]
  price [huge.log_subpow]

lemma log_bound {x : Hy ℝ} (p : Ev (0 < x)) (h : x ≲[coarse] 1) :
    Ev (Real.log x ≤ (Real.log m⁻¹)^2) := by
  obtain ⟨d, hd, hh⟩ := huge.bound_poly_iff.mp h
  filter_upwards [hh, p, huge.log d hd, huge.log.pos] with _ hh p dlt lp
  rw [abs_one, mul_one, abs_of_pos p] at hh
  have e := Real.log_le_log p hh
  rw [Real.log_rpow (inv_pos.mpr m_pos)] at e
  rarith [e, mul_le_mul_of_nonneg_right dlt.le lp.le]

lemma grid_hit {x : Hy ℝ} (p : Ev (0 < x)) (h : x ≐[coarse] 1) :
    ∃ i : Hy ℤ, Ev (i ∈ grid ∧ x ≤ Real.exp i) ∧ Real.exp i ≐ x := by
  refine ⟨⌈Real.log x⌉, ?_, ?_⟩
  · have h₁ := log_bound p h.1
    have h₂ := log_bound (x := x⁻¹) (by ugrow [p]) (by ugrow [h])
    filter_upwards [p, h₁, h₂] with _ p hi lo
    rw [Real.log_inv] at lo
    refine ⟨Finset.mem_Icc.mpr ⟨?_, Int.ceil_mono hi⟩,
      (Real.log_le_iff_le_exp p).mp (Int.le_ceil _)⟩
    unfold radius
    have : -(⌈(Real.log m⁻¹)^2⌉:ℝ) ≤ (⌈Real.log x⌉:ℝ) :=
      by rarith [lo, Int.le_ceil ((Real.log m⁻¹)^2), Int.le_ceil (Real.log x)]
    exact_mod_cast this
  · price [p]

lemma len_coarse : Period.len ≐[coarse] 1 := by
  simp only [Years.len_eq, Years.Yperiod, Years.Yradius]
  price [Real.pi_pos, coarse_m]

lemma arc_coarse (s t : Hy ℝ) : arc s t ≲[coarse] 1 :=
  by ugrow [len_coarse,
    show Ev (0 ≤ arc s t ∧ arc s t ≤ Period.len/2)
      from .of_forall ⟨arc_nonneg .., arc_bound ..⟩]

/-- Time sample has volume at most any polynomial-scale radius if within
that radius of a given center. -/
lemma time_pass {b : Budget} (hc : ↑grid.card ≲[b] 1) (c : Hy ℝ) :
    Pass b volume (fun t v => ∀ r : Hy ℝ, Ev (0 < r ∧ |t-c| ≤ r) →
      (r ≐[coarse] 1) → v ≲[b] r) := by
  refine (Pass.regions hc (s := fun i => Icc (c-Real.exp i) (c+Real.exp i))
    (.of_forall (fun _ _ => measure_Icc_lt_top.ne))).mono ?_
  intro t v _ w r hr h
  obtain ⟨i, hi, e⟩ := grid_hit hr.left h
  apply Budget.Bound.trans (w i ?_)
  · simp only [Real.volume_real_Icc]
    price [e]
  · filter_upwards [hi, hr] with _ hi hr
    refine ⟨hi.1, ?_, ?_⟩ <;> rarith [hi.2, (abs_le.mp hr.2).1, (abs_le.mp hr.2).2]

omit [Request] [Design] [Scene] in
private lemma around [Period] (c s t : ℝ) (h : |t-c| ≤ Period.len/2) :
    let x := c + fold (s-c)
    |t-x| = arc t s ∨
      |t-(x-Period.len)| = arc t s ∨ |t-(x+Period.len)| = arc t s := by
  have ha : arc t s = arc (t-c) (s-c) := by
    unfold arc
    rw [show t-c-(s-c) = t-s by ring]
  rw [ha, ←arc_fold_right]
  let y := t-c-fold (s-c)
  obtain ⟨n, hn⟩ := exists_fold y
  have hy : |y| ≤ Period.len :=
    by rw [← add_halves Period.len]; exact (abs_sub _ _).trans (add_le_add h (fold_bound _))
  rw [zsmul_eq_mul] at hn
  have b : |(n:ℝ)| * Period.len < 2 * Period.len := by
    rw [← abs_of_pos Period.len_pos, ← abs_mul]
    rw [abs_of_pos Period.len_pos]
    have hy' := fold_bound y
    rw [hn] at hy'
    rw [abs_lt]
    constructor <;> rarith [abs_le.mp hy, abs_le.mp hy', Period.len_pos]
  have b' : |n| < 2 := by
    exact_mod_cast (lt_of_mul_lt_mul_right b Period.len_pos.le)
  unfold arc
  rw [hn]
  obtain ⟨_, _⟩ := abs_lt.mp b'
  interval_cases n
  · right; right; congr 1; dsimp [y]; push_cast; ring
  · left; congr 1; dsimp [y]; push_cast; ring
  · right; left; congr 1; dsimp [y]; push_cast; ring

lemma arc_pass (c s : Hy ℝ) :
    Pass faint volume (fun t v => Ev (|t-c| ≤ Period.len/2) →
      ∀ r : Hy ℝ, Ev (0 < r ∧ arc t s ≤ r) → (r ≐[coarse] 1) → v ≲[faint] r) := by
  refine (((time_pass grid_cost (c + fold (s-c))).and
    (time_pass grid_cost (c + fold (s-c) - Period.len))).and
    (time_pass grid_cost (c + fold (s-c) + Period.len))).mono ?_
  intro t v _ w h r hr p
  rcases ev_or.mp (h.mono fun h => around c s t h) with e|e
  · exact w.1.1 _ ((hr.and e).mono fun t => ⟨t.1.1, t.2.le.trans t.1.2⟩) p
  rcases ev_or.mp e with e|e
  · exact w.1.2 _ ((hr.and e).mono fun t => ⟨t.1.1, t.2.le.trans t.1.2⟩) p
  exact w.2 _ ((hr.and e).mono fun t => ⟨t.1.1, t.2.le.trans t.1.2⟩) p

/-- Inverse distance on the time circle, regularized at frequency k. -/
def kernel [Period] (k s t : ℝ) := (k⁻¹ + arc s t)⁻¹

structure Frequency (k : Hy ℝ) : Prop where
  pos : Ev (0 < k)
  scale : k ≐[coarse] 1

namespace Frequency
variable {k : Hy ℝ} (hk : Frequency k)
include hk

lemma row (c s : Hy ℝ) :
    Pass faint volume (fun t v => Ev (|t-c| ≤ Period.len/2) →
      v * kernel k s t ≲[faint] 1) := by
  refine (arc_pass c s).mono (fun t v _ w h => ?_)
  have hp : Ev (0 < k⁻¹ + arc s t ∧ arc t s ≤ k⁻¹ + arc s t) := by
    filter_upwards [hk.pos] with _ p
    rw [arc_comm]
    exact ⟨add_pos_of_pos_of_nonneg (inv_pos.mpr p) (arc_nonneg ..),
      le_add_of_nonneg_left (inv_nonneg.mpr p.le)⟩
  have nn : Ev (0 ≤ arc s t) := .of_forall (arc_nonneg ..)
  have e := w h _ hp (by ugrow [nn, hk.pos, hk.scale, arc_coarse s t])
  unfold kernel
  ugrow [e]

omit [Request] [Design] [Scene] hk in
private lemma meas [Period] (k : ℝ) :
    Measurable (Function.uncurry (kernel k)) := by
  have h₀ : Continuous (fun x : ℝ => arc x 0) := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (arc_sub_arc_le x y 0).trans (arc_le x y)
  have hc : Continuous (fun p : ℝ × ℝ => arc p.1 p.2) := by
    convert h₀.comp (continuous_fst.sub continuous_snd) using 1
    ext; simp [arc]
  exact (measurable_const.add hc.measurable).inv

lemma columns {S : Hy (Set ℝ)} (c : Hy ℝ)
    (hs : Ev (MeasurableSet S ∧ ∀ t ∈ S, |t-c| ≤ Period.len/2)) :
    Columns faint (volume.restrict S) volume (kernel k) where
  regular := by
    filter_upwards [hk.pos, hs] with _ p h
    have finite : volume S ≠ ⊤ := by
      apply ne_of_lt
      refine lt_of_le_of_lt (measure_mono ?_)
        (measure_Icc_lt_top (a := c-Period.len/2) (b := c+Period.len/2))
      intro t ht
      have := abs_le.mp (h.2 t ht)
      constructor <;> rarith [this]
    refine ⟨⟨by simpa using finite.lt_top⟩, inferInstance, meas k, k, fun s t => ?_⟩
    have pos : 0 < k⁻¹ + arc s t := add_pos_of_pos_of_nonneg (inv_pos.mpr p) (arc_nonneg ..)
    refine ⟨inv_pos.mpr pos, ?_⟩
    rw [kernel, inv_le_comm₀ pos p]
    exact le_add_of_nonneg_right (arc_nonneg ..)
  cheap t := by
    have ge : Ev (∀ᵐ s ∂volume.restrict S, |s-c| ≤ Period.len/2) := by
      filter_upwards [hs] with _ hs
      exact (ae_restrict_mem hs.1).mono hs.2
    refine (((hk.row c t).restrict S).and (Pass.ae ge)).integral (fun s u _ w => ?_)
    simpa only [kernel, arc_comm] using w.1 w.2

end Frequency

end

/-! ## Spatial volumes -/

open Matrix Glaze
open scoped FastInstances FastInstances.Elementwise Matrix.Norms.Elementwise
sb_fix_matrix

private lemma slab_vol {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    {a : V 3} {u : ℝ} {p : V 3} (hp : 0 < ‖p‖) {K : Set (V 3)}
    (h : ∀ x ∈ K, ‖x - a‖ ≤ R ∧ |p ⬝ᵥ x - u| ≤ T) :
    volume.real K ≤ ‖p‖⁻¹ * (8 * R^2 * T) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |p i|) Finset.univ_nonempty
  have eq : |p i| = ‖p‖ :=
    le_antisymm (norm_le_pi_norm p i)
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _)))
  let M := (1 : Mat 3 3).updateRow i p
  have md : M.det = p i := by
    have pe : ∑ k, p k • (1 : Mat 3 3) k = p := by
      ext j; simp [one_apply]
    simpa [pe] using det_updateRow_sum 1 i p
  let c : V 3 := fun j => if j=i then u else a j
  let w : V 3 := fun j => if j=i then T else R
  have sub : K ⊆ M.toLin' ⁻¹' Icc (c-w) (c+w) := by
    intro x hx
    obtain ⟨ha, hb⟩ := h x hx
    have bd (j : Fin 3) : |M.toLin' x j - c j| ≤ w j := by
      rw [toLin'_apply]
      by_cases hj : j=i
      · subst j; simpa [mulVec, M, c, w] using hb
      rw [show (M *ᵥ x) j = ((1 : Mat 3 3) *ᵥ x) j by
            simp [mulVec, M, hj],
        one_mulVec]
      simpa [c, w, hj] using (norm_le_pi_norm _ j).trans ha
    exact ⟨fun j => by rw [Pi.sub_apply]; rarith [abs_le.mp (bd j)],
      fun j => by rw [Pi.add_apply]; rarith [abs_le.mp (bd j)]⟩
  have le := measure_mono (μ := volume) sub
  rw [← Measure.map_apply (LinearMap.continuous_of_finiteDimensional _).measurable
        measurableSet_Icc,
    Real.map_matrix_volume_pi_eq_smul_volume_pi
      (by rw [← abs_pos, md, eq]; exact hp),
    Measure.smul_apply, smul_eq_mul, abs_inv, md, eq] at le
  apply le_trans (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne) le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.volume_Icc_pi_toReal]
  · refine le_of_eq (congrArg _ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, add_sub_sub_cancel]
    fin_cases i <;> simp [Fin.prod_univ_three, w] <;> ring
  · intro j
    simp only [Pi.add_apply, Pi.sub_apply]
    have : 0 ≤ w j := by unfold w; split <;> assumption
    rarith [this]

private lemma cube_vol [LocalGeoAPI] (b : Budget) (s : Hy SPatch)
    (K : Hy (Set (V 3))) (h : Ev (MeasurableSet K ∧ ∀ x ∈ K, ‖x‖ ≤ 25/64)) :
    area3.real {q | s.valid q ∧ s.loc q ∈ K} ≲[b] volume.real K := by
  have e : Ev (area3.real {q | s.valid q ∧ s.loc q ∈ K}
            = ∫ x in K, s.half x ^ 2) := by
    filter_upwards [h] with _ h
    simpa using s.integral_pt h.1 h.2 (fun _ => (1:ℝ))
  apply (Budget.Bound.of_ev_eq e).trans
  have finite : Ev (volume.restrict K univ ≠ ⊤) := by
    filter_upwards [h] with _ h
    have : K ⊆ Metric.closedBall (0 : V 3) (25/64) := by
      intro x hx; simpa using h.2 x hx
    simpa using ((measure_mono (μ := volume) this).trans_lt
      (measure_closedBall_lt_top)).ne
  have ok : Ev (∀ᵐ x ∂volume.restrict K, ‖x‖ ≤ 25/64) := by
    filter_upwards [h] with _ h
    exact (ae_restrict_mem h.1).mono h.2
  apply ((Pass.mass finite).and (Pass.ae ok)).integral
  rintro x v _ ⟨a, hx⟩
  simp only [measureReal_restrict_apply_univ] at a
  ugrow [a, (SPatch.jet_half s b hx).val]

private def slab (a p : V 3) (u R T : ℝ) : Set (V 3) :=
  {x | ‖x‖ ≤ 25/64 ∧ ‖x - a‖ ≤ R ∧ |p ⬝ᵥ x - u| ≤ T}

private lemma slab_pass [LocalGeoAPI] [Request] [Design] [Scene]
    (s : Hy SPatch) (a p : Hy (V 3)) (u : Hy ℝ) (hp : 1 ≲[faint] ‖p‖) :
    Pass faint area3 (fun q v =>
      ∀ R T : Hy ℝ, (R ≐[coarse] 1) → (T ≐[coarse] 1) →
        Ev (s.valid q ∧ s.loc q ∈ slab a p u R T) → v ≲[faint] R^2 * T) := by
  let d : Hy (Finset (ℤ × ℤ)) := grid ×ˢ grid
  have cheap : ↑d.card ≲[faint] 1 := by
    simp only [d, Finset.card_product, Nat.cast_mul]; ugrow [grid_cost]
  refine (Pass.regions cheap (μ := area3)
    (s := fun i => {q | s.valid q ∧ s.loc q ∈ slab a p u (Real.exp i.1) (Real.exp i.2)})
    (.of_forall (fun _ _ => measure_ne_top _ _))).mono ?_
  intro q v _ w R T r t hm
  have nn : Ev (0 ≤ R ∧ 0 ≤ T) :=
    hm.mono (fun h => ⟨(norm_nonneg _).trans h.2.2.1, (abs_nonneg _).trans h.2.2.2⟩)
  obtain ⟨i, hi, ei⟩ := grid_hit (by ugrow [nn, r]) r
  obtain ⟨j, hj, ej⟩ := grid_hit (by ugrow [nn, t]) t
  refine (w (i, j) ?_).trans ((cube_vol faint s _ ?_).trans ?_)
  · filter_upwards [hi, hj, hm] with _ hi hj h
    exact ⟨Finset.mem_product.mpr ⟨hi.1, hj.1⟩, h.1, h.2.1,
      h.2.2.1.trans hi.2, h.2.2.2.trans hj.2⟩
  · refine .of_forall ⟨?_, fun _ h => h.1⟩
    simp only [slab, ofPred_and]
    refine .inter (measurableSet_le (by fun_prop) measurable_const)
      (.inter (measurableSet_le (by fun_prop) measurable_const)
        (measurableSet_le (by fun_prop) measurable_const))
  · have nz : Ev (0 < ‖p‖) := by ugrow [hp]
    refine Budget.Bound.trans (.of_le (.of_forall measureReal_nonneg)
      (nz.mono (fun h => slab_vol (a := a) (u := u)
        (Real.exp_pos _).le (Real.exp_pos _).le h (fun _ h => h.2)))) ?_
    ugrow [hp, ei, ej]

lemma mv_bound {n m : ℕ} (A : Hy (Mat n m)) (x : Hy (V m)) :
    ‖A *ᵥ x‖ ≲ ‖A‖ * ‖x‖ := by
  have : Ev (‖A *ᵥ x‖ ≤ Fintype.card (Fin m) * (‖A‖ * ‖x‖)) := by
    refine Ev.of_forall ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖∑ j, A i j * x j‖ ≤ _
    refine (norm_sum_le_of_le _ (n := fun _ => ‖A‖ * ‖x‖) fun _ _ =>
      (norm_mul_le ..).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (norm_le_pi_norm x _) (norm_nonneg _) (norm_nonneg _))).trans (by simp)
  ugrow [this]

lemma rad_bound {n : ℕ} (x : Hy (V n)) : rad x ≲ ‖x‖ := by
  have : Ev (0 ≤ rad x ∧ rad x ≤ Real.sqrt n * ‖x‖) := .of_forall ⟨rad_nonneg _, rad_le _⟩
  ugrow [this]

private lemma space_le (x : V 4) : ‖space x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x i.succ

private lemma space_sub_le (x y : V 4) : ‖space x - space y‖ ≤ ‖x - y‖ :=
  space_le (x - y)

section
variable [LocalGeoAPI] [Request] [Design] [Scene]

lemma near_focus (s : Hy Patch) (x y : Hy ESU)
    (hy : Ev (s.valid y ∧ ‖s.focus y‖ ≤ 0.1)) (h : cdist x y ≺ 1) :
    Ev (s.valid x ∧ ‖s.focus x‖ ≤ 0.24) ∧ ‖s.focus x - s.focus y‖ ≲ cdist x y := by
  obtain ⟨ε, p, sp⟩ := Patch.near_pt (a := 0.1) (b := 0.24) (by norm_num) (by norm_num)
  have hx : Ev (s.valid x ∧ ‖s.focus x‖ ≤ 0.24) := by
    have d : Ev (cdist x y ≤ ε) := by ugrow [p, h]
    filter_upwards [hy, d] with _ hy d
    obtain ⟨a, b⟩ := sp s _ hy.2 x
      ((cdist_triangle _ y x).trans (by rw [s.pt_focus hy.1, cdist_comm, zero_add]; exact d))
    exact ⟨a, b.le⟩
  refine ⟨hx, ?_⟩
  obtain ⟨C, pos, w⟩ := Patch.dist_pt
  have e : Ev (‖s.focus x - s.focus y‖ ≤ C * cdist x y) := by
    filter_upwards [hx, hy] with _ hx hy
    apply (w s _ _ (hx.2.trans (by norm_num)) (hy.2.trans (by norm_num))).2.trans
    apply mul_le_mul_of_nonneg_left _ pos.le
    refine (cdist_triangle _ x _).trans ?_
    rw [s.pt_focus hx.1, zero_add]
    refine (cdist_triangle _ y _).trans ?_
    rw [cdist_comm y, s.pt_focus hy.1, add_zero]
  ugrow [e]

omit [Request] [Design] [Scene] in
lemma transverse (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25/64))
    (p : Hy (V 4)) (hp : Ev (rad (space p) = 1)) :
    1 ≲ ‖space (s.cot x *ᵥ p)‖ := by
  have e : Ev (s.sp.freq (space x) *ᵥ space (s.cot x *ᵥ p) = space p) := by
    apply Ev.of_forall
    intro
    rw [show space (s.cot x *ᵥ p) = s.sp.cot (space x) *ᵥ space p from by
      ext i
      simp only [Patch.cot, Patch.block, mulVec, dotProduct, space]
      rw [Fin.sum_univ_succ]
      simp only [of_apply, vecT_zero, vecT_succ, zero_mul, zero_add],
      mulVec_mulVec, s.sp.freq_cot, one_mulVec]
  ugrow [hp, rad_bound (space p), e.mono (fun h => congrArg norm h),
    mv_bound (s.sp.freq (space x)) (space (s.cot x *ᵥ p)),
    (SPatch.jet_freq s.sp Budget.base (hx.mono (fun h => (space_le x).trans h))).val]

omit [LocalGeoAPI] in
lemma cdist_cost (x y : Hy ESU) : cdist x y ≲[coarse] 1 := by
  obtain ⟨C, h⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := S3)).isBounded
  have e : Ev (dist x.2 y.2 ≤ C) := .of_forall (h trivial trivial)
  unfold cdist
  price [arc_coarse x.1 y.1, e, show Ev (0 ≤ dist x.2 y.2) from .of_forall dist_nonneg]

omit [LocalGeoAPI] in
lemma inflation (x y : Hy ESU) {k : Hy ℝ} (hk : Frequency k) :
    Ev (0 < k⁻¹ + cdist x y) ∧ (k⁻¹ + cdist x y ≐[coarse] 1) := by
  have : Ev (0 ≤ cdist x y) := .of_forall (le_max_of_le_right dist_nonneg)
  constructor <;> ugrow [this, hk.pos, hk.scale, cdist_cost x y]

omit [LocalGeoAPI] in
lemma vol_pass {b : Budget} (hc : ↑grid.card ≲[b] 1)
    (μ : Hy (Measure X)) (n : ℕ) (d : Hy (X → ℝ))
    (fin : Ev (IsFiniteMeasure μ)) (C : ℝ)
    (vol : Ev (∀ r, 0 ≤ r → μ.real {x | d x ≤ r} ≤ C * r^n)) :
    Pass b μ (fun x v => ∀ r : Hy ℝ, Ev (0 < r ∧ d x ≤ r) →
      (r ≐[coarse] 1) → v ≲[b] r^n) := by
  refine (Pass.regions hc (s := fun i => {x | d x ≤ Real.exp i})
    (fin.mono fun _ _ _ => measure_ne_top _ _)).mono ?_
  intro x v _ w r hr p
  obtain ⟨i, hi, e⟩ := grid_hit hr.left p
  apply (w i ((hi.and hr).mono fun t => ⟨t.1.1, t.2.2.trans t.1.2⟩)).trans
  apply Budget.Bound.trans (.of_le (.of_forall measureReal_nonneg)
    (vol.mono fun h => h _ (Real.exp_pos _).le))
  price [e]

lemma Frequency.spatial {k : Hy ℝ} (hk : Frequency k) (s : Hy ℝ) (y : Hy ESU) :
    Pass faint area3 (fun q v => v ≲[faint] (k⁻¹ + cdist (s, q) y)^3) := by
  obtain ⟨C, h⟩ := SPatch.vol_le
  refine (vol_pass grid_cost area3 3 (fun q => dist y.2 q) (.of_forall inferInstance) C
    (.of_forall (h _))).mono ?_
  intro q v _ w
  obtain ⟨p, c⟩ := inflation (s, q) y hk
  refine w _ (p.and (hk.pos.mono fun k => ?_)) c
  rw [dist_comm]
  exact (le_max_right _ _).trans (le_add_of_nonneg_left (inv_pos.mpr k).le)

lemma Frequency.cyl {k : Hy ℝ} (hk : Frequency k) (y : Hy ESU)
    {b : Budget} (hc : ↑grid.card ≲[b] 1) :
    Pass b cylVol (fun x v => v ≲[b] (k⁻¹ + cdist x y)^4) := by
  obtain ⟨C, h⟩ := Patch.vol_le
  refine (vol_pass hc cylVol 4 (cdist y) (.of_forall inferInstance) C
    (.of_forall (h _))).mono ?_
  intro x v _ w
  obtain ⟨p, c⟩ := inflation x y hk
  refine w _ (p.and (hk.pos.mono fun k => ?_)) c
  rw [cdist_comm]
  exact le_add_of_nonneg_left (inv_pos.mpr k).le

end

lemma thin_nonneg [Request] [Design] [Moment] (s : Tile) (x : ESU) (w : Tip) :
    0 ≤ thin s x w := by
  unfold thin; split
  · exact abs_nonneg _
  · exact le_rfl

private def offset [Request] [Design] [Moment] (s : Tile) (t : ℝ) (Y P : V 4) :=
  Y ⬝ᵥ P - (fold (t-s.chart.t) / 8) * P 0

private lemma thin_slab [Request] [Design] [Moment] (s : Tile) (x : ESU) (w : Tip)
    (h : s.chart.valid x ∧ ‖s.chart.focus x‖ ≤ 0.24) {R T : ℝ}
    (hr : ‖s.chart.focus x - s.chart.focus w.y‖ ≤ R) (ht : thin s x w ≤ T) :
    let Y := s.chart.focus w.y
    let P := s.chart.cot Y *ᵥ w.π
    s.chart.sp.valid x.2 ∧
      s.chart.sp.loc x.2 ∈ slab (space Y) (space P) (offset s x.1 Y P) R T := by
  intro Y P
  have eq : s.chart.sp.loc x.2 = space (s.chart.focus x) := by
    rw [Patch.focus, space_vecT]
  rw [eq]
  refine ⟨h.1, (space_le _).trans (h.2.trans (by norm_num)),
    (space_sub_le _ _).trans hr, ?_⟩
  rw [thin, ite_eq_left h] at ht
  apply le_trans _ ht
  change _ ≤ |(s.chart.focus x - Y) ⬝ᵥ P|
  have spl : s.chart.focus x ⬝ᵥ P = (fold (x.1-s.chart.t) / 8) * P 0 +
      space (s.chart.focus x) ⬝ᵥ space P := by
    unfold dotProduct; rw [Fin.sum_univ_succ, Patch.focus, vecT_zero]; rfl
  rw [sub_dotProduct, spl, dotProduct_comm (space P), offset]
  exact le_of_eq (congrArg _ (by ring))

section
variable [LocalGeoAPI] [Request] [Design] [Scene]

lemma Frequency.tube {k : Hy ℝ} (hk : Frequency k) (s : Hy Tile) (t : Hy ℝ) (w : Hy Tip)
    (hs : Ev (source s w)) (hp : Ev (rad (space w.π) = 1)) :
    Pass faint area3 (fun q v =>
      (cdist (t, q) w.y ≺ 1) →
      v ≲[faint] (k⁻¹ + cdist (t, q) w.y)^2 * (k⁻¹ + thin s (t, q) w)) := by
  let y : Hy (V 4) := s.chart.focus w.y
  let p : Hy (V 4) := s.chart.cot y *ᵥ w.π
  have trans : 1 ≲ ‖space p‖ :=
    transverse s.chart y (hs.mono (fun h => h.2.trans (by norm_num))) w.π hp
  refine ((hk.spatial t w.y).and
    (slab_pass s.chart.sp (space y) (space p) (offset s t y p) (by ugrow [trans]))).mono ?_
  rintro q v _ ⟨ball, sl⟩ tiny
  let x : Hy ESU := (t, q)
  obtain ⟨pd, cd⟩ := inflation x w.y hk
  by_cases g : k⁻¹ + thin s x w ≲ k⁻¹ + cdist x w.y
  swap
  · ugrow [ball, g]
  have nn : Ev (0 ≤ thin s x w ∧ 0 ≤ cdist x w.y) := .of_forall ⟨thin_nonneg .., cdist_nonneg ..⟩
  have ct : k⁻¹ + thin s x w ≐[coarse] 1 := by ugrow [nn, hk.pos, hk.scale, g, cd]
  obtain ⟨hx, foc⟩ := near_focus s.chart x w.y hs tiny
  let R : Hy ℝ := k⁻¹ + cdist x w.y + ‖s.chart.focus x - s.chart.focus w.y‖
  have rd : R ≐ k⁻¹ + cdist x w.y := by unfold R; ugrow [foc, nn, hk.pos]
  apply (sl R _ (by ugrow [rd, cd]) ct ?_).trans
  · ugrow [rd]
  · filter_upwards [hx, pd, hk.pos] with _ hx pd pos
    exact thin_slab s x w hx (le_add_of_nonneg_left pd.le)
      (le_add_of_nonneg_left (inv_pos.mpr pos).le)

end

/-! ## Pushing forward a primitive

We use a primitive under a spatial integral to give a primitive for the
integral. The residual estimates need only be checked at samples.
-/

open scoped Topology

/-- Regularity for integrating `f` and primitive `g` in a finite measure,
at parameters in the set `s`. -/
def Integ (μ : Measure X) (s : Set ℝ) (f g : ℝ → X → E)
    [NormedSpace ℝ E] : Prop :=
  IsFiniteMeasure μ ∧ ∃ B : ℝ, ∀ t ∈ s, AEStronglyMeasurable (f t) μ ∧
    AEStronglyMeasurable (g t) μ ∧ ∀ x, DifferentiableAt ℝ (fun u => g u x) t ∧
      ‖f t x‖ ≤ B ∧ ‖g t x‖ ≤ B ∧ ‖deriv (fun u => g u x) t‖ ≤ B

variable [NormedSpace ℝ E]

lemma Integ.move {μ : Measure X} {s : Set ℝ} {f g : ℝ → X → E}
    (h : Integ μ s f g) (t : ℝ) (hs : s ∈ 𝓝 t) :
    DifferentiableAt ℝ (fun u => ∫ x, g u x ∂μ) t ∧
    (∫ x, f t x ∂μ) - deriv (fun u => ∫ x, g u x ∂μ) t =
      ∫ x, f t x - deriv (fun u => g u x) t ∂μ := by
  classical
  obtain ⟨fm, B, h⟩ := h
  have ht := h t (mem_of_mem_nhds hs)
  have hf : Integrable (f t) μ :=
    (integrable_const B).mono' ht.1 (.of_forall fun x => (ht.2.2 x).2.1)
  have hg : Integrable (g t) μ :=
    (integrable_const B).mono' ht.2.1 (.of_forall fun x => (ht.2.2 x).2.2.1)
  let gd u x := deriv (fun v => g v x) u
  have dm : AEStronglyMeasurable (gd t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t)
      (f := fun u => if u ∈ s then fun x => slope (fun v => g v x) t u else 0)
      ?_ (.of_forall fun x => ?_)
    · intro u; split
      next hu =>
        simp only [slope_def_module]
        exact ((h u hu).2.1.sub ht.2.1).const_smul _
      exact aestronglyMeasurable_zero
    · apply (hasDerivAt_iff_tendsto_slope.mp (ht.2.2 x).1.hasDerivAt).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with u hu
      rw [ite_eq_left hu]
  obtain ⟨di, d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := gd) hs (eventually_of_mem hs (fun u hu => (h u hu).2.1)) hg dm
    (.of_forall (fun x u hu => ((h u hu).2.2 x).2.2.2)) (integrable_const B)
    (.of_forall (fun x u hu => ((h u hu).2.2 x).1.hasDerivAt))
  exact ⟨d.differentiableAt, by rw [d.deriv, ← integral_sub hf di]⟩

lemma integ_of_cap [Nonempty X] {μ : Hy (Measure X)} (fm : Ev (IsFiniteMeasure μ))
    (b : Budget) (B : Hy ℝ) {s : Hy (Set ℝ)} {f g : Hy (ℝ → X → E)}
    (m : ∀ t : Hy ℝ, Ev (t ∈ s) →
      Ev (AEStronglyMeasurable (f t) μ ∧ AEStronglyMeasurable (g t) μ))
    (check : ∀ (t : Hy ℝ), Ev (t ∈ s) → ∀ x : Hy X,
      Ev (DifferentiableAt ℝ (fun u => g u x) t) ∧
      (‖f t x‖ ≲[b] B) ∧ (‖g t x‖ ≲[b] B) ∧
      (‖f t x - deriv (fun u => g u x) t‖ ≲[b] B)) :
    Ev (Integ μ s f g) := by
  obtain ⟨C, -, -, hc⟩ := b.uniform (fun z : ℝ × X => z.1 ∈ s)
    (fun z => max ‖f z.1 z.2‖
      (max ‖g z.1 z.2‖ ‖deriv (fun u => g u z.2) z.1‖)) (fun _ => B)
    (fun z hz => by
      obtain ⟨-, a, c, d⟩ := check z.1 hz z.2
      have tr : Ev (‖deriv (fun u => g u z.2) z.1‖ ≤
          ‖f z.1 z.2‖ + ‖f z.1 z.2 - deriv (fun u => g u z.2) z.1‖) :=
        .of_forall (by
          intro
          simpa using norm_sub_le
            (f z.1 z.2) (f z.1 z.2 - deriv (fun u => g u z.2) z.1))
      price [a, c, d, tr])
  refine fm.and (ev_exists.mpr ⟨C * |B|, ev_forall.mpr fun t =>
    ev_imp.mpr fun ht => ?_⟩)
  exact (m t ht).left.and ((m t ht).right.and (ev_forall.mpr fun x =>
    (check t ht x).1.and ((hc.and ht).mono fun h =>
      let le := max_le_iff.mp ((le_abs_self _).trans (h.1 (t, x) h.2))
      ⟨le.1, max_le_iff.mp le.2⟩)))

/--
Pointwise bounds on value, primitive, residual (difference with derivative
of primitive), at parameter `t`.
-/
structure Prim (b : Budget) (t : Hy ℝ) (x : Hy E) (g : Hy (ℝ → E)) (A B C : Hy ℝ) :
    Prop where
  diff : Ev (DifferentiableAt ℝ g t)
  size : ‖x‖ ≲[b] A
  prim : ‖g t‖ ≲[b] B
  residual : ‖x - deriv g t‖ ≲[b] C

lemma pass_prim {b : Budget} {μ : Hy (Measure X)} {W : Hy X → Hy ℝ → Prop}
    (p : Pass b μ W)
    {s : Hy (Set ℝ)} {f g : Hy (ℝ → X → E)} {A B C t : Hy ℝ}
    (h : Ev (Integ μ s f g)) (hs : Ev (s ∈ 𝓝 t))
    (atPoint : ∀ (x : Hy X) (v : Hy ℝ), Ev (0 < v) → W x v →
      Prim b t (f t x) (fun u => g u x) (A/v) (B/v) (C/v)) :
    Prim b t (∫ x, f t x ∂μ) (fun u => ∫ x, g u x ∂μ) A B C := by
  have e := (h.and hs).mono (fun q => q.1.move t q.2)
  refine ⟨e.left,
    p.norm_integral (fun x v pos w => by ugrow [pos, (atPoint x v pos w).size]),
    p.norm_integral (fun x v pos w => by ugrow [pos, (atPoint x v pos w).prim]),
    Budget.Bound.trans (.of_ev_eq (e.right.mono (fun h => congrArg norm h)))
      (p.norm_integral (fun x v pos w => by ugrow [pos, (atPoint x v pos w).residual]))⟩

namespace Prim

variable {b : Budget} {t A B C : Hy ℝ} {x : Hy E} {g : Hy (ℝ → E)}
variable (h : Prim b t x g A B C)

include h

lemma mono {A' B' C' : Hy ℝ} (a : A ≲[b] A') (b' : B ≲[b] B') (c : C ≲[b] C') :
    Prim b t x g A' B' C' :=
  ⟨h.diff, h.size.trans a, h.prim.trans b', h.residual.trans c⟩

lemma widen {d : Budget} (le : b ≤ d) : Prim d t x g A B C :=
  ⟨h.diff, by ugrow [le, h.size], by ugrow [le, h.prim], by ugrow [le, h.residual]⟩

lemma congr {y : Hy E} {g' : Hy (ℝ → E)}
    (xy : Ev ((x:E) = y)) (eq : Ev (g' =ᶠ[𝓝 t] g)) :
    Prim b t y g' A B C := by
  refine ⟨(h.diff.and eq).mono (fun q => q.1.congr_of_eventuallyEq q.2),
    Budget.Bound.trans (.of_ev_eq (xy.mono fun e => congrArg norm e.symm)) h.size,
    Budget.Bound.trans (.of_ev_eq (eq.mono fun e => congrArg norm e.self_of_nhds)) h.prim,
    Budget.Bound.trans (.of_ev_eq ?_) h.residual⟩
  filter_upwards [xy, eq] with _ xy eq
  rw [xy, eq.deriv_eq]

omit [NormedSpace ℝ E] h in
lemma triangle {x y : Hy E} (hx : ‖x‖ ≲[b] A) (hy : ‖y‖ ≲[b] A) :
    ‖x+y‖ ≲[b] A := by
  ugrow [hx, hy, show Ev (‖x+y‖ ≤ ‖x‖ + ‖y‖) from .of_forall (norm_add_le ..)]

lemma add {y : Hy E} {f : Hy (ℝ → E)} (h' : Prim b t y f A B C) :
    Prim b t (x+y) (fun u => g u + f u) A B C := by
  refine ⟨(h.diff.and h'.diff).mono (fun q => q.1.add q.2),
    triangle h.size h'.size, triangle h.prim h'.prim,
    Budget.Bound.trans (.of_ev_eq ?_) (triangle h.residual h'.residual)⟩
  filter_upwards [h.diff, h'.diff] with _ a d
  rw [deriv_fun_add a d, add_sub_add_comm]

variable {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma map (L : E →L[ℝ] F) :
    Prim b t (L x) (fun u => L (g u)) A B C := by
  have bound (a : Hy E) : ‖L a‖ ≲[b] ‖a‖ := by
    ugrow [show Ev (‖L a‖ ≤ ‖L‖ * ‖a‖) from .of_forall (L.le_opNorm a)]
  have d : Ev (HasDerivAt (fun u => L (g u)) (L (deriv g t)) t) :=
    h.diff.mono fun a => L.hasFDerivAt.comp_hasDerivAt t a.hasDerivAt
  refine ⟨d.mono (fun a => a.differentiableAt),
    (bound _).trans h.size, (bound _).trans h.prim,
    Budget.Bound.trans (.of_ev_eq ?_) ((bound _).trans h.residual)⟩
  filter_upwards [d] with _ d
  rw [d.deriv, map_sub]

lemma neg : Prim b t (-x) (fun u => -g u) A B C :=
  h.map (-.id ℝ E)

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) {v : Hy (ℝ → F)}
    (hd : Ev (DifferentiableAt ℝ v t)) :
    Prim b t (L x (v t)) (fun u => L (g u) (v u)) (A * ‖v t‖)
      (B * ‖v t‖) (|C| * ‖v t‖ + |B| * ‖deriv v t‖) := by
  have bound (a : Hy E) (z : Hy F) : ‖L a z‖ ≲[b] ‖a‖ * ‖z‖ := by
    ugrow [show Ev (‖L a z‖ ≤ ‖L‖ * ‖a‖ * ‖z‖) from .of_forall (L.le_opNorm₂ a z)]
  have d : Ev (HasDerivAt (fun u => L (g u) (v u))
      (L (g t) (deriv v t) + L (deriv g t) (v t)) t) :=
    (h.diff.and hd).mono fun q => ContinuousLinearMap.hasDerivAt_of_bilinear
      (fun _ => q.1.hasDerivAt) (fun _ => q.2.hasDerivAt)
  refine ⟨d.mono (fun a => a.differentiableAt), (bound _ _).trans (by ugrow [h.size]),
    (bound _ _).trans (by ugrow [h.prim]), ?_⟩
  apply Budget.Bound.trans (.of_ev_eq _)
    (triangle (x := L (x-deriv g t) (v t)) (y:= -L (g t) (deriv v t)) _ _)
  · filter_upwards [d] with _ d
    rw [d.deriv, map_sub, _root_.sub_apply]
    congr 1; abel
  · exact (bound _ _).trans (by ugrow [h.residual])
  · simp only [norm_neg]; exact (bound _ _).trans (by ugrow [h.prim])

lemma pair (L : E →L[ℝ] F →L[ℝ] G) (y : Hy F) :
    Prim b t (L x y) (fun u => L (g u) y) (A*‖y‖) (B*‖y‖) (C*‖y‖) := by
  have := h.bilinear L (v := fun _ => y) (.of_forall (differentiableAt_const _))
  simp only [deriv_const, norm_zero, mul_zero, add_zero] at this
  exact this.mono .rfl .rfl (by ugrow [])

lemma smul {w : Hy (ℝ → ℝ)} (hd : Ev (DifferentiableAt ℝ w t)) :
    Prim b t (w t • x) (fun u => w u • g u)
      (A * |w t|) (B * |w t|) (|C| * |w t| + |B| * |deriv w t|) :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ).flip hd

omit h in
lemma of_zero (hx : Ev ((x:E) = 0)) (hg : Ev (g =ᶠ[𝓝 t] 0)) :
    Prim b t x g A B C := by
  refine Prim.congr (x := 0) (g := 0) ?_ ?_ hg
  swap
  · exact hx.mono fun h => h.symm
  constructor
  · exact .of_forall (differentiableAt_const _)
  all_goals simp; ugrow []

end Prim

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice

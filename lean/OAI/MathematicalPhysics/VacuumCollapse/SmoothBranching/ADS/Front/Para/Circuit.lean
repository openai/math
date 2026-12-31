module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearFProp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Forced finite-band evolutions

Tool for ADS. We solve projected spatial evolutions,
represented as finite systems of modes with continuous coefficients. We
will multiply the solution by several observables and propagate an energy
estimate on each such output. This file gives elementary tools, including
a little calculus of paths with common finite spectrum.

* `Narrow`: a continuous array-valued function of common finite spectrum.
* `Circuit`: a response to a forcing, for a compressed evolution.
* `ignite`: a formula giving such responses.
* `Cell`, `answer`, `Probe`: a setup for the observable estimate. An
  operator-valued function satisfies a transport equation up to its
  `defect`. Compare two derived outputs: test the wave by this operator,
  or else evolve from the source similarly tested. Their difference is
  controlled by that defect applied to the wave.

For the degree argument we also require parameter continuity outside the
regime of our estimates. We use the skew part of a generator there, too,
so that the same energy inequality suffices.

We use classical parameters here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Set Filter MeasureTheory Micro RM
open scoped Topology ComplexConjugate

variable {I J K : Type}

section

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- Continuous and of common finite spectrum. -/
structure Narrow (T : Set E) (x : E → Arr I) : Prop where
  continuousOn : ContinuousOn x T
  support : ∃ s : Set I, s.Finite ∧ ∀ t ∈ T, Supported s (x t)

namespace Narrow

variable {T T' : Set E} {x y : E → Arr I} {t : E}

theorem mono (hx : Narrow T x) (h : T' ⊆ T) : Narrow T' x := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  exact ⟨hx.continuousOn.mono h, s, hs, fun t ht => hxs t (h ht)⟩

theorem congr (hx : Narrow T x) (h : EqOn x y T) : Narrow T y := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  exact ⟨hx.continuousOn.congr h.symm, s, hs, fun t ht => h ht ▸ hxs t ht⟩

theorem comp {U : Set F} {g : F → E} (hx : Narrow T x)
    (hg : ContinuousOn g U) (h : MapsTo g U T) :
    Narrow U (fun t => x (g t)) := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  exact ⟨hx.continuousOn.comp hg h, s, hs, fun _ ht => hxs _ (h ht)⟩

theorem fin (hx : Narrow T x) (ht : t ∈ T) : FinSupp (x t) := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  exact (hxs t ht).finSupp hs

theorem fits (hx : Narrow T x) (ht : t ∈ T) : Fits 1 (x t) :=
  (hx.fin ht).fits 1

theorem zero : Narrow T (0 : E → Arr I) :=
  ⟨continuousOn_const, ∅, finite_empty, fun _ _ _ _ => rfl⟩

theorem add (hx : Narrow T x) (hy : Narrow T y) : Narrow T (fun t => x t + y t) := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  obtain ⟨r, hr, hyr⟩ := hy.support
  exact ⟨hx.continuousOn.add hy.continuousOn, s ∪ r, hs.union hr, fun t ht =>
    ((hxs t ht).mono subset_union_left).add ((hyr t ht).mono subset_union_right)⟩

theorem neg (hx : Narrow T x) : Narrow T (fun t => -x t) := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  exact ⟨hx.continuousOn.neg, s, hs, fun t ht => (hxs t ht).neg⟩

theorem sub (hx : Narrow T x) (hy : Narrow T y) : Narrow T (fun t => x t - y t) := by
  simp only [sub_eq_add_neg]; exact hx.add hy.neg

theorem smul (hx : Narrow T x) {f : E → ℂ} (hf : ContinuousOn f T) :
    Narrow T (fun t => f t • x t) := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  exact ⟨hf.smul hx.continuousOn, s, hs, fun t ht => (hxs t ht).smul _⟩

theorem rsmul (hx : Narrow T x) {f : E → ℝ} (hf : ContinuousOn f T) :
    Narrow T (fun t => f t • x t) := by
  refine (hx.smul (Complex.continuous_ofReal.comp_continuousOn hf)).congr fun t _ => ?_
  exact Complex.coe_smul _ _

theorem sum {s : Finset J} {x : J → E → Arr I} (h : ∀ j, Narrow T (x j)) :
    Narrow T (fun t => ∑ j ∈ s, x j t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

theorem proj {s : Set I} (hs : s.Finite) (hx : ContinuousOn x T) :
    Narrow T (fun t => projOp s (x t)) := by
  refine ⟨continuousOn_pi.mpr fun i => ?_, s, hs, fun _ _ => supported_projOp _ _⟩
  by_cases hi : i ∈ s
  · simp only [projOp_mem _ hi]
    exact continuousOn_pi.mp hx i
  · simp only [projOp_notMem _ hi]
    exact continuousOn_const

theorem component (hx : Narrow T x) (i) : ContinuousOn (fun t => x t i) T :=
  continuousOn_pi.mp hx.continuousOn i

end Narrow

private theorem pair_sum {s : Set I} [Fintype s] {x : Arr I} (hx : Supported s x) (y : Arr I) :
    pair x y = ∑ i : s, conj (x i) * y i :=
  calc
    _ = pair (∑ i : s, x i • unit i.val) y := by rw [hx.sum_unit]
    _ = _ := by simp only [pair_sum_left, pair_smul_left, pair_unit_left]

variable {T : Set E} {x y : E → Arr I}

theorem Narrow.pair_cont (hx : Narrow T x) (hy : ContinuousOn y T) :
    ContinuousOn (fun t => pair (x t) (y t)) T := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  let := hs.fintype
  have h : ContinuousOn (fun t => ∑ i : s, conj (x t i) * y t i) T :=
    continuousOn_finsetSum _ fun i _ => (hx.component _).star.mul (continuousOn_pi.mp hy _)
  exact h.congr fun t ht => pair_sum (hxs t ht) _

theorem Narrow.wnorm_cont (hx : Narrow T x) : ContinuousOn (fun t => wnorm 1 (x t)) T := by
  have h : ContinuousOn (fun t => (pair (x t) (x t)).re) T :=
    Complex.continuous_re.comp_continuousOn (hx.pair_cont hx.continuousOn)
  refine h.sqrt.congr fun t ht => ?_
  beta_reduce
  rw [(hx.fits ht).pair_self, Complex.ofReal_re, Real.sqrt_sq (wnorm_nonneg ..)]

theorem ap_sum {s : Set I} [Fintype s] {x : Arr I} (hx : Supported s x) (A : MatOp I J) :
    A x = ∑ i : s, x i • A.col i :=
  calc
    _ = A (∑ i : s, x i • unit i.val) := by rw [hx.sum_unit]
    _ = _ := by simp only [map_sum, map_smul, MatOp.ap_unit]

theorem Narrow.act_cont (hx : Narrow T x) {A : E → MatOp I J}
    (hA : ∀ j i, ContinuousOn (fun t => (A t).get j i) T) :
    ContinuousOn (fun t => (A t) (x t)) T := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  let := hs.fintype
  have h : ContinuousOn (fun t => ∑ i : s, x t i • (A t).col i) T :=
    continuousOn_finsetSum _ fun i _ => (hx.component _).smul (continuousOn_pi.mpr fun _ => hA _ _)
  exact h.congr fun t ht => ap_sum (hxs t ht) _

/-- A family of operators acting on paths of common finite spectrum. -/
def Columns (T : Set E) (A : E → MatOp I J) : Prop :=
  ∀ i, Narrow T (fun t => (A t).col i)

namespace Columns

variable {A B : E → MatOp I J}

theorem cont (hA : Columns T A) (j i) : ContinuousOn (fun t => (A t).get j i) T :=
  (hA i).component j

theorem act (hA : Columns T A) (hx : Narrow T x) :
    Narrow T (fun t => (A t) (x t)) := by
  obtain ⟨s, hs, hxs⟩ := hx.support
  let := hs.fintype
  have h : Narrow T (fun t => ∑ i : s, x t i • (A t).col i) :=
    Narrow.sum fun _ => (hA _).smul (hx.component _)
  exact h.congr fun t ht => (ap_sum (hxs t ht) _).symm

theorem add (hA : Columns T A) (hB : Columns T B) : Columns T (fun t => A t + B t) :=
  fun i => (hA i).add (hB i)

theorem sub (hA : Columns T A) (hB : Columns T B) : Columns T (fun t => A t - B t) :=
  fun i => (hA i).sub (hB i)

theorem mul {C : E → MatOp K I} (hA : Columns T A) (hC : Columns T C) :
    Columns T (fun t => A t ⊚ C t) := by
  intro k
  simp only [MatOp.mul_col]
  exact hA.act (hC k)

theorem comp {U : Set F} {g : F → E} (hA : Columns T A)
    (hg : ContinuousOn g U) (h : MapsTo g U T) :
    Columns U (fun t => A (g t)) :=
  fun i => (hA i).comp hg h

theorem mono {T' : Set E} (hA : Columns T A) (h : T' ⊆ T) : Columns T' A :=
  fun i => (hA i).mono h

end Columns

end

/-! ## Differentiating the energy -/

variable {T : Set ℝ}

private theorem pair_re {x y : Arr I} :
    (pair x y).re = (pair y x).re := by rw [← conj_pair, Complex.conj_re]

theorem deriv_conj {f : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivWithinAt f a T t) :
    HasDerivWithinAt (fun r => conj (f r)) (conj a) T t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt _ h

private theorem real_deriv {f : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivWithinAt f a T t) :
    HasDerivWithinAt (fun r => (conj (f r) * f r).re)
      (2 * (conj (f t) * a).re) T t := by
  have e : 2 * (conj (f t) * a).re =
      (conj a * f t + conj (f t) * a).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rarith
  rw [e]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ ((deriv_conj h).mul h)

private theorem energy_deriv {x : Traj I} {s : Set I} (hs : s.Finite)
    (hx : ∀ t ∈ T, Supported s (x t)) {t : ℝ} (ht : t ∈ T) {y : Arr I}
    (h : ∀ i ∈ s, HasDerivWithinAt (fun r => x r i) (y i) T t) :
    HasDerivWithinAt (fun r => wnorm 1 (x r) ^ 2) (2 * (pair (x t) y).re) T t := by
  let := hs.fintype
  have he (r) (hr : r ∈ T) :
      wnorm 1 (x r) ^ 2 = ∑ i : s, (conj (x r i) * x r i).re := by
    rw [← Complex.re_sum, ← pair_sum (hx r hr)]
    rw [(((hx r hr).finSupp hs).fits 1).pair_self, Complex.ofReal_re]
  rw [pair_sum (hx t ht) y, Complex.re_sum, Finset.mul_sum]
  exact (HasDerivWithinAt.fun_sum (fun (i : s) _ => real_deriv (h _ i.property))).congr he (he t ht)

private theorem interval_mono {a b : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t ∈ uIcc a b, |f t| ≤ g t) (hg : IntervalIntegrable g volume a b) :
    |∫ t in a..b, f t| ≤ |∫ t in a..b, g t| := by
  have aux {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ uIcc a b, |f t| ≤ g t)
      (hg : IntervalIntegrable g volume a b) :
      |∫ t in a..b, f t| ≤ |∫ t in a..b, g t| := by
    rw [uIcc_of_le hab] at h
    apply le_trans _ (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (.of_forall fun t ht => h t ⟨ht.1.le, ht.2⟩) hg
  rcases le_total a b with hab | hab
  · exact aux hab h hg
  · rw [uIcc_comm] at h
    rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a, abs_neg, abs_neg]
    exact aux hab h hg.symm

private theorem fundamental {a b : ℝ} (hs : uIcc a b ⊆ T)
    {f g : ℝ → ℝ} (h : ∀ t ∈ T, HasDerivWithinAt f (g t) T t)
    (hg : ContinuousOn g T) :
    ∫ t in a..b, g t = f b - f a := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right ?_ ?_
    (hg.mono hs).intervalIntegrable
  · exact fun t ht => (h t (hs ht)).continuousWithinAt.mono hs
  · intro t ht
    exact ((h t (hs ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hs)).hasDerivWithinAt

/-- Scalar estimate by regularizing the square root. -/
private theorem energy_estimate {e d f : ℝ → ℝ}
    (he : ContinuousOn e T) (he0 : e 0 = 0) (hge : ∀ r, 0 ≤ e r)
    (hd : ContinuousOn d T)
    (hder : ∀ t ∈ T, HasDerivWithinAt (fun r => e r ^ 2) (d t) T t)
    (hf : ContinuousOn f T) (hgf : ∀ r, 0 ≤ f r)
    (hle : ∀ r ∈ T, |d r| ≤ 2 * e r * f r)
    {t : ℝ} (ht : uIcc 0 t ⊆ T) :
    e t ≤ |∫ r in 0..t, f r| := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a r := Real.sqrt (e r ^ 2 + ε ^ 2)
  let b r := d r / (2 * a r)
  have pos r : 0 < e r ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε _)
  have pa r : 0 < 2 * a r := mul_pos zero_lt_two (Real.sqrt_pos_of_pos (pos r))
  have ea r : e r ≤ a r :=
    (Real.le_sqrt (hge r) (pos r).le).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hc : ContinuousOn a T := ((he.pow 2).add continuousOn_const).sqrt
  have ha : a 0 = ε := by
    unfold a
    rw [he0, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq hε.le]
  have deriv (r) (hr : r ∈ T) : HasDerivWithinAt a (b r) T r :=
    ((hder r hr).add_const (ε ^ 2)).sqrt (pos r).ne'
  have bc : ContinuousOn b T :=
    hd.div (continuousOn_const.mul hc) (fun r _ => (pa r).ne')
  have small (r) (hr : r ∈ uIcc 0 t) : |b r| ≤ f r := by
    unfold b
    rw [abs_div, abs_of_pos (pa r), div_le_iff₀ (pa r)]
    rarith [hle r (ht hr), ea r * hgf r]
  have h := (le_abs_self _).trans (interval_mono small (hf.mono ht).intervalIntegrable)
  rw [fundamental ht deriv bc, ha] at h
  exact (ea t).trans (sub_le_iff_le_add.mp h)

/-! ## Equations on a finite set -/

/--
Zero-start trajectory on `T`, solving the evolution with generator `A`
and source `f`, compressed to `s`. We work on intervals containing zero.
-/
structure Circuit (T : Set ℝ) (s : Set I) (A : ℝ → MatOp I I) (f u : Traj I) : Prop where
  zero : u 0 = 0
  fin : s.Finite
  support : ∀ t ∈ T, Supported s (u t)
  eqn (i) (hi : i ∈ s) (t) (ht : t ∈ T) :
    HasDerivWithinAt (fun r => u r i) (A t (u t) i + f t i) T t

variable {s : Set I} {A B : ℝ → MatOp I I} {u v f g : Traj I}

namespace Circuit

theorem mono {T' : Set ℝ} (h : Circuit T s A f u) (hT : T' ⊆ T) :
    Circuit T' s A f u :=
  ⟨h.zero, h.fin, fun t ht => h.support t (hT ht),
    fun i hi t ht => (h.eqn i hi t (hT ht)).mono hT⟩

theorem deriv (h : Circuit T s A f u) :
    PathDerivOn T u (fun t => projOp s (A t (u t) + f t)) := by
  intro i t ht
  beta_reduce
  by_cases hi : i ∈ s
  · rw [projOp_mem _ hi]
    exact h.eqn i hi t ht
  · rw [projOp_notMem _ hi]
    exact (hasDerivWithinAt_const t T (0 : ℂ)).congr
      (fun r hr => h.support r hr i hi) (h.support t ht i hi)

theorem narrow (h : Circuit T s A f u) : Narrow T u :=
  ⟨h.deriv.continuousOn, s, h.fin, h.support⟩

theorem sub (h : Circuit T s A f u) (k : Circuit T s A g v) :
    Circuit T s A (fun t => f t - g t) (fun t => u t - v t) := by
  refine ⟨by rw [h.zero, k.zero, sub_self], h.fin,
    fun t ht => (h.support t ht).sub (k.support t ht), ?_⟩
  intro i hi t ht
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, sub_add_sub_comm]
  exact (h.eqn i hi t ht).sub (k.eqn i hi t ht)

theorem switch (h : Circuit T s A f u) (he : ∀ t ∈ T, ∀ i ∈ s,
    A t (u t) i + f t i = B t (u t) i + g t i) : Circuit T s B g u :=
  ⟨h.zero, h.fin, h.support, fun i hi t ht => he t ht i hi ▸ h.eqn i hi t ht⟩

/-- Energy derivative for skew evolution. There is no need to project the
source in this formula, since the wave is already projected. -/
theorem energy (h : Circuit T s A f u) {t} (ht : t ∈ T) (ha : (A t)† = -A t) :
    HasDerivWithinAt (fun r => wnorm 1 (u r) ^ 2) (2 * (pair (u t) (f t)).re) T t := by
  have e : (pair (u t) (A t (u t))).re = 0 := by
    have q : (pair (u t) ((A t)† (u t))).re = (pair (u t) (A t (u t))).re := by
      rw [MatOp.run_dag, (h.narrow.fin ht).pair_adj]
      exact pair_re
    rw [ha, MatOp.neg_ap, pair_neg_right, Complex.neg_re] at q
    rarith [q]
  have h' := energy_deriv h.fin h.support ht (y := A t (u t) + f t)
    (fun i hi => h.eqn i hi t ht)
  rwa [pair_add_right, Complex.add_re, e, zero_add] at h'

private theorem continuous_power (h : Circuit T s A f u) (hf : ContinuousOn f T) :
    ContinuousOn (fun t => 2 * (pair (u t) (f t)).re) T :=
  continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (h.narrow.pair_cont hf))

private theorem pairing_le (h : Circuit T s A f u) (hf : Narrow T f) {t} (ht : t ∈ T) :
    |2 * (pair (u t) (f t)).re| ≤ 2 * wnorm 1 (u t) * wnorm 1 (f t) := by
  rw [abs_mul, abs_of_pos (zero_lt_two : (0:ℝ)<_), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((h.narrow.fits ht).self.pair_le_one (hf.fits ht).self)) zero_le_two

theorem bound (h : Circuit T s A f u) (hf : Narrow T f) (ha : ∀ t ∈ T, (A t)† = -A t)
    {t} (ht : uIcc 0 t ⊆ T) :
    wnorm 1 (u t) ≤ |∫ r in 0..t, wnorm 1 (f r)| :=
  energy_estimate h.narrow.wnorm_cont (by rw [h.zero, wnorm_zero]) (fun _ => wnorm_nonneg ..)
    (h.continuous_power hf.continuousOn) (fun t ht => h.energy ht (ha t ht)) hf.wnorm_cont
    (fun _ => wnorm_nonneg ..) (fun _ ht => h.pairing_le hf ht) ht

private theorem difference (h : Circuit T s A f u) (k : Circuit T s B g v) :
    Circuit T s A
      (fun t => projOp s (f t - (g t + B t (v t) - A t (v t))))
      (fun t => u t - v t) := by
  have k' : Circuit T s A (fun t => g t + B t (v t) - A t (v t)) v :=
    k.switch fun t _ i _ => by
      rw [Pi.sub_apply, Pi.add_apply, add_sub_cancel, add_comm]
  exact (h.sub k').switch fun _ _ _ hi => by rw [projOp_mem _ hi]

theorem zero_through (h : Circuit T s A f u) (ha : ∀ t ∈ T, (A t)† = -A t)
    {t} (ht : uIcc 0 t ⊆ T) (hf : ∀ r ∈ uIcc 0 t, f r = 0) :
    u t = 0 := by
  have k : Circuit (uIcc 0 t) s A 0 u :=
    (h.mono ht).switch fun r hr _ _ => by rw [hf r hr]; rfl
  have hw := k.bound Narrow.zero (fun r hr => ha r (ht hr)) subset_rfl
  simp only [Pi.zero_apply, wnorm_zero, intervalIntegral.integral_zero, abs_zero] at hw
  exact ((h.narrow.fits (ht right_mem_uIcc)).self.mono hw).eq_zero

/--
Continuous dependence when each generator is skew. Indeed, relative
to a reference parameter `x`, the difference between trajectories
is forced by a jointly continuous function vanishing at `x`.
-/
theorem joint {E : Type} [TopologicalSpace E] {A : E → ℝ → MatOp I I}
    {f u : E → Traj I} (hs : s.Finite) (h : ∀ x, Circuit univ s (A x) (f x) (u x))
    (ha : ∀ x t, (A x t)† = -A x t)
    (hc : ∀ j i, Continuous (fun z : E × ℝ => (A z.1 z.2).get j i))
    (hf : Continuous (fun z : E × ℝ => f z.1 z.2)) :
    Narrow univ (fun z : E × ℝ => u z.1 z.2) := by
  refine ⟨continuousOn_univ.mpr (continuous_pi fun i => ?_), s, hs,
    fun _ _ => (h _).support _ trivial⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x, t⟩
  let F (z : E × ℝ) : Arr I :=
    projOp s (f z.1 z.2 -
      (f x z.2 + A x z.2 (u x z.2) - A z.1 z.2 (u x z.2)))
  have ux : Narrow univ (fun z : E × ℝ => u x z.2) :=
    (h x).narrow.comp continuous_snd.continuousOn (mapsTo_univ ..)
  have hF : Narrow univ F := by
    have hcst : Continuous (fun z : E × ℝ => (x, z.2)) :=
      continuous_const.prodMk continuous_snd
    have h₁ : ContinuousOn (fun z : E × ℝ => A x z.2 (u x z.2)) univ :=
      ux.act_cont fun _ _ => ((hc _ _).comp hcst).continuousOn
    have h₂ : ContinuousOn (fun z : E × ℝ => A z.1 z.2 (u x z.2)) univ :=
      ux.act_cont fun _ _ => (hc _ _).continuousOn
    exact Narrow.proj hs (hf.continuousOn.sub (((hf.comp hcst).continuousOn.add h₁).sub h₂))
  let b (z : E × ℝ) : ℝ := |∫ r in 0..z.2, wnorm 1 (F (z.1, r))|
  have bz : b (x, t) = 0 := by
    simp only [b, F, add_sub_cancel_right, sub_self, map_zero, wnorm_zero,
      intervalIntegral.integral_zero, abs_zero]
  have bc : Continuous b := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
      continuous_snd).abs
    exact (continuousOn_univ.mp hF.wnorm_cont).comp
      (continuous_fst.fst.prodMk continuous_snd)

  have hd : Tendsto (fun z : E × ℝ => u z.1 z.2 i - u x z.2 i) (𝓝 (x, t)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb := bc.tendsto (x, t)
    rw [bz] at hb
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ hb
    rintro ⟨y, r⟩
    have c : Circuit univ s (A y) (fun v => F (y, v)) (fun v => u y v - u x v) :=
      (h y).difference (h x)
    have hfy : Narrow univ (fun v => F (y, v)) :=
      hF.comp (continuous_const.prodMk continuous_id').continuousOn (mapsTo_univ ..)
    have eq : wnorm 1 (u y r - u x r) ≤ b (y, r) :=
      c.bound hfy (fun _ _ => ha _ _) (subset_univ _)
    simpa only [Wt.one_apply, one_mul, Pi.sub_apply] using
      ((c.narrow.fits (t := r) trivial).self.mono eq).coord i
  have huv := hd.add ((continuousOn_univ.mp (ux.component i)).tendsto (x, t))
  simp only [sub_add_cancel, zero_add] at huv
  exact huv

end Circuit

/-! ## Definition of the trajectory -/

/-- Compressed generator, as a map on arrays. -/
def compress (s : Set I) (A : ℝ → MatOp I I) (t : ℝ) : Op I I :=
  projOp s ∘ₗ (A t).run ∘ₗ projOp s

/-- Response for a finite-band compression. -/
def ignite (s : Set I) (A : ℝ → MatOp I I) (f : Traj I) : Traj I :=
  respond (compress s A) 0 (fun t => projOp s (f t))

theorem ignite_zero (s : Set I) (A : ℝ → MatOp I I) : ignite s A 0 = 0 := by
  unfold ignite
  rw [show (fun t : ℝ => projOp s ((0 : Traj I) t)) = 0 from funext fun _ => map_zero _,
    map_zero]

private theorem compressed (hs : s.Finite)
    (hc : ∀ j i, Continuous (fun t => (A t).get j i)) :
    FGenOn univ s (compress s A) := by
  refine ⟨isPreconnected_univ, hs,
    fun {t} _ => ⟨?_, outSupp_projOp.comp _⟩, ?_⟩
  · rw [compress, ← LinearMap.comp_assoc]
    exact inSupp_projOp.comp _
  · intro j i
    have h : Narrow univ (fun _ : ℝ => projOp s (unit i)) :=
      Narrow.proj hs continuousOn_const
    exact (Narrow.proj hs (h.act_cont (A := A) fun _ _ => (hc _ _).continuousOn)).component j

theorem circuit_ignite (hs : s.Finite)
    (hc : ∀ j i, Continuous (fun t => (A t).get j i))
    (hf : Continuous f) : Circuit univ s A f (ignite s A f) := by
  have h := compressed hs hc
  have hfp : ContinuousOn (fun t => projOp s (f t)) univ :=
    (Narrow.proj hs hf.continuousOn).continuousOn
  have supp (t) : Supported s (ignite s A f t) :=
    h.respond_supported trivial trivial hfp fun _ _ => supported_projOp _ _
  refine ⟨respond_self .., hs, fun _ _ => supp _, ?_⟩
  have hd : PathDerivOn univ (ignite s A f)
      (fun t => compress s A t (ignite s A f t) + projOp s (f t)) :=
    h.respond_deriv trivial hfp
  intro i hi t ht
  have eq := hd i t ht
  beta_reduce at eq
  rwa [compress, LinearMap.comp_apply, LinearMap.comp_apply, (supp t).proj,
    Pi.add_apply, projOp_mem _ hi, projOp_mem _ hi] at eq

/-! ## Taking the skew part -/

/-- Skew part. -/
def skew (A : MatOp I I) := (2 : ℂ)⁻¹ • (A - A†)

theorem skew_dag (A : MatOp I I) : (skew A)† = -skew A := by
  rw [skew, MatOp.dag_smul, MatOp.dag_sub, MatOp.dag_dag, map_inv₀, map_ofNat,
    ← smul_neg, neg_sub]

theorem skew_eq {A : MatOp I I} (h : A† = -A) : skew A = A := by
  rw [skew, h, sub_neg_eq_add, ← two_smul ℂ A, inv_smul_smul₀ two_ne_zero]

theorem narrow_ignite_skew {E : Type} [TopologicalSpace E] {A : E → ℝ → MatOp I I}
    {f : E → Traj I} (hs : s.Finite)
    (hc : ∀ j i, Continuous (fun z : E × ℝ => (A z.1 z.2).get j i))
    (hf : Continuous (fun z : E × ℝ => f z.1 z.2)) :
    Narrow univ (fun z : E × ℝ => ignite s (fun t => skew (A z.1 t)) (f z.1) z.2) := by
  have hc' : ∀ j i, Continuous (fun z : E × ℝ => (skew (A z.1 z.2)).get j i) := by
    intro j i
    simp only [skew, MatOp.smul_get, MatOp.sub_get, MatOp.dag_get]
    exact continuous_const.mul ((hc _ _).sub (hc _ _).star)
  let u x := ignite s (fun t => skew (A x t)) (f x)
  refine Circuit.joint (A := fun x t => skew (A x t)) (f := f) (u := u)
    hs ?_ (fun _ _ => skew_dag _) hc' hf
  intro x
  have hx : Continuous (fun t : ℝ => (x, t)) :=
    continuous_const.prodMk continuous_id'
  exact circuit_ignite hs (fun _ _ => (hc' _ _).comp hx) (hf.comp hx)

/-! ## Product derivative

Multiplying a trajectory by a time-dependent observable per slice.
-/

/-- Entrywise time derivative. -/
def MatDeriv (T : Set ℝ) (A B : ℝ → MatOp I J) : Prop :=
  ∀ j i t, t ∈ T → HasDerivWithinAt (fun r => (A r).get j i) ((B t).get j i) T t

theorem ap_sum_coord {s : Set I} [Fintype s] {x : Arr I} (hx : Supported s x)
    (A : MatOp I J) (j) :
    A x j = ∑ i : s, x i * A.get j i := by
  rw [ap_sum hx A, Finset.sum_apply]
  rfl

theorem Narrow.act_deriv {A B : ℝ → MatOp I J} (hu : Narrow T u)
    (hd : PathDerivOn T u v) (hf : ∀ t ∈ T, FinSupp (v t))
    (ha : MatDeriv T A B) :
    PathDerivOn T (fun t => A t (u t)) (fun t => A t (v t) + B t (u t)) := by
  intro j t ht
  obtain ⟨r, hr, hur⟩ := hu.support
  let s : Set I := r ∪ ↑(hf t ht).finset
  have hv : Supported s (v t) := by
    have hx : Supported ↑(hf t ht).finset (v t) := (hf t ht).zero_off
    exact hx.mono subset_union_right
  have hus (x) (hx : x ∈ T) : Supported s (u x) :=
    (hur x hx).mono subset_union_left
  have hs : s.Finite := hr.union (Finset.finite_toSet _)
  let := hs.fintype
  beta_reduce
  rw [Pi.add_apply, ap_sum_coord hv, ap_sum_coord (hus t ht), ← Finset.sum_add_distrib]
  have h (i : I) := (hd i t ht).fun_mul (ha j i t ht)
  exact (HasDerivWithinAt.fun_sum (fun (i : s) _ => h i)).congr
    (fun x hx => ap_sum_coord (hus x hx) (A x) j)
    (ap_sum_coord (hus t ht) (A t) j)

theorem Narrow.const_act_deriv (A : MatOp I J) (hu : Narrow T u)
    (hd : PathDerivOn T u v) (hf : ∀ t ∈ T, FinSupp (v t)) :
    PathDerivOn T (fun t => A (u t)) (fun t => A (v t)) := by
  have ha : MatDeriv T (fun _ => A) (fun _ => 0) :=
    fun _ _ _ _ => hasDerivWithinAt_const _ _ _
  simpa only [MatOp.zero_ap, add_zero] using hu.act_deriv hd hf ha

/-- The product satisfies an *unprojected* equation when the observable
doesn't see the cutoff. -/
theorem Circuit.act_deriv {X Y : ℝ → MatOp I J}
    (h : Circuit T s A f u) (hd : MatDeriv T X Y)
    (hx : ∀ t ∈ T, InSupp s (X t).run) :
    PathDerivOn T (fun t => X t (u t)) (fun t => X t (A t (u t) + f t) + Y t (u t)) := by
  refine (h.narrow.act_deriv h.deriv ?_ hd).congr_deriv ?_
  · exact fun _ _ => (supported_projOp _ _).finSupp h.fin
  · intro t ht
    beta_reduce
    rw [(hx t ht).proj]

/-! ## Short bursts

A special case of interest is a source active only between 0 and `1/4`.
We keep the simple constants for this case. In particular the resulting
energy is constant after any cutoff of the source.
-/

/-- Common finite spectrum and short time support. -/
structure Burst (x : Traj I) : Prop extends Narrow univ x where
  short (t : ℝ) : t ∉ Icc 0 (1 / 4) → x t = 0

namespace Burst

theorem sub (hx : Burst f) (hy : Burst g) : Burst (fun t => f t - g t) :=
  ⟨hx.toNarrow.sub hy.toNarrow, fun t ht => sub_eq_zero.mpr
    ((hx.short t ht).trans (hy.short t ht).symm)⟩

/--
Multiplying by an operator; continuity and column support are required
only on the burst interval.
-/
theorem act {X : ℝ → MatOp I J}
    (hx : Burst f) (hc : Columns (Icc 0 (1 / 4)) X) :
    Burst (fun t => X t (f t)) := by
  let r (t : ℝ) := min (max 0 t) (1 / 4)
  have h : Narrow univ (fun t => X (r t) (f t)) := by
    have hg : ContinuousOn r univ :=
      ((continuous_const.max continuous_id).min continuous_const).continuousOn
    have hm : MapsTo r univ (Icc 0 (1/4)) := fun _ _ =>
      ⟨le_min (le_max_left ..) (by norm_num), min_le_right ..⟩
    exact (hc.comp hg hm).act hx.toNarrow
  refine ⟨h.congr fun t _ => ?_, fun t ht => by rw [hx.short _ ht, map_zero]⟩
  beta_reduce
  by_cases ht : t ∈ Icc 0 (1 / 4)
  · rw [show r t = t from (congrArg (min · _) (max_eq_right ht.1)).trans (min_eq_left ht.2)]
  · rw [hx.short _ ht, map_zero, map_zero]

end Burst

/-- Spacetime L² norm. -/
def spanSize (x : Traj I) : ℝ :=
  Real.sqrt (∫ t, wnorm 1 (x t) ^ 2)

theorem spanSize_nonneg (x : Traj I) : 0 ≤ spanSize x :=
  Real.sqrt_nonneg _

theorem spanSize_sq (x : Traj I) : spanSize x ^ 2 = ∫ t, wnorm 1 (x t) ^ 2 :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

private theorem short_int {g : ℝ → ℝ} (hc : Continuous g)
    (hoff : ∀ t ∉ Icc 0 (1 / 4), g t = 0) : Integrable g :=
  hc.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc
      (fun t ht => by_contradiction (fun h => ht (hoff t h))))

namespace Burst

theorem continuous_norm (hx : Burst f) : Continuous (fun t => wnorm 1 (f t)) :=
  continuousOn_univ.mp hx.wnorm_cont

theorem norm_zero (hx : Burst f) (t) (ht : t ∉ Icc 0 (1 / 4)) : wnorm 1 (f t) = 0 := by
  rw [hx.short t ht, wnorm_zero]

theorem int (hx : Burst f) : Integrable (fun t => wnorm 1 (f t)) :=
  short_int hx.continuous_norm hx.norm_zero

theorem int_sq (hx : Burst f) : Integrable (fun t => wnorm 1 (f t) ^ 2) :=
  short_int (hx.continuous_norm.pow 2)
    (fun t ht => by rw [hx.norm_zero t ht, pow_two, mul_zero])

theorem l1 (hx : Burst f) : 2 * (∫ t, wnorm 1 (f t)) ≤ spanSize f := by
  let k := ∫ t, wnorm 1 (f t)
  have hk : 0 ≤ k := integral_nonneg fun _ => wnorm_nonneg ..
  have c : IntegrableOn (fun _ => 16 * k ^ 2) (Icc 0 (1 / 4 : ℝ)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have h : (∫ t in Icc (0 : ℝ) (1 / 4), 8 * k * wnorm 1 (f t)) ≤
      ∫ t in Icc (0 : ℝ) (1 / 4), wnorm 1 (f t) ^ 2 + 16 * k ^ 2 := by
    apply integral_mono ((hx.int.restrict).const_mul _) ((hx.int_sq.restrict).add c)
    intro t
    simp only [Pi.add_apply]
    rarith [sq_nonneg (wnorm 1 (f t) - 4 * k)]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero hx.norm_zero,
    integral_add hx.int_sq.restrict c, setIntegral_const, Real.volume_real_Icc,
    sub_zero, max_eq_left (by norm_num), smul_eq_mul] at h
  have h' : 8 * k * k ≤ spanSize f ^ 2 + 1 / 4 * (16 * k ^ 2) := by
    rw [spanSize_sq]
    exact h.trans (add_le_add_left
      (setIntegral_le_integral hx.int_sq (.of_forall fun _ => sq_nonneg _)) _)
  exact (sq_le_sq₀ (mul_nonneg zero_le_two hk) (spanSize_nonneg _)).mp (by rarith [h'])

theorem interval (hx : Burst f) (a b : ℝ) :
    |∫ t in a..b, wnorm 1 (f t)| ≤ spanSize f / 2 := by
  have h (s : Set ℝ) : |∫ t in s, wnorm 1 (f t)| ≤ spanSize f / 2 := by
    rw [abs_of_nonneg (integral_nonneg fun _ => wnorm_nonneg ..)]
    exact (setIntegral_le_integral hx.int (.of_forall fun _ => wnorm_nonneg ..)).trans
      (by rarith [hx.l1])
  rcases le_total a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab]
    exact h _
  · rw [intervalIntegral.integral_of_ge hab, abs_neg]
    exact h _

end Burst

namespace Circuit

theorem bound_short (h : Circuit univ s A f u) (hf : Burst f)
    (ha : ∀ t, (A t)† = -A t) (t) :
    wnorm 1 (u t) ≤ spanSize f / 2 :=
  (h.bound hf.toNarrow (fun _ _ => ha _) (subset_univ _)).trans (hf.interval ..)

theorem energy_deriv (h : Circuit univ s A f u) (ha : ∀ t, (A t)† = -A t) :
    _root_.deriv (fun t => wnorm 1 (u t) ^ 2) = fun t => 2 * (pair (u t) (f t)).re :=
  funext fun t => (hasDerivWithinAt_univ.mp (h.energy trivial (ha t))).deriv

theorem smooth_energy (h : Circuit univ s A f u) (hf : Narrow univ f)
    (ha : ∀ t, (A t)† = -A t) :
    ContDiff ℝ 1 (fun t => wnorm 1 (u t) ^ 2) := by
  rw [contDiff_one_iff_deriv, h.energy_deriv ha]
  exact ⟨fun t => (hasDerivWithinAt_univ.mp (h.energy trivial (ha t))).differentiableAt,
    continuousOn_univ.mp (h.continuous_power hf.continuousOn)⟩

theorem energy_flat (h : Circuit univ s A f u) (ha : ∀ t, (A t)† = -A t)
    {t} (ht : f t = 0) : _root_.deriv (fun r => wnorm 1 (u r) ^ 2) t = 0 := by
  simp only [h.energy_deriv ha, ht, pair_zero_right, Complex.zero_re, mul_zero]

theorem energy_deriv_bound (h : Circuit univ s A f u) (hf : Burst f)
    (ha : ∀ t, (A t)† = -A t) :
    Real.sqrt (∫ t, _root_.deriv (fun r => wnorm 1 (u r) ^ 2) t ^ 2) ≤ spanSize f ^ 2 := by
  rw [h.energy_deriv ha]
  beta_reduce
  let d t := 2 * (pair (u t) (f t)).re
  have hd : Continuous d :=
    continuousOn_univ.mp (h.continuous_power hf.continuousOn)
  have hi : Integrable (fun t => d t ^ 2) := by
    apply short_int (hd.pow 2)
    intro t ht
    change d t ^ 2 = _
    unfold d
    rw [hf.short t ht, pair_zero_right, Complex.zero_re, mul_zero, pow_two, mul_zero]
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, ?_⟩
  calc
    _ ≤ ∫ t, spanSize f ^ 2 * wnorm 1 (f t) ^ 2 := by
      apply integral_mono hi (hf.int_sq.const_mul _)
      intro t
      beta_reduce
      rw [← mul_pow, sq_le_sq]
      exact le_trans (h.pairing_le hf.toNarrow trivial)
        ((mul_le_mul_of_nonneg_right (by rarith [h.bound_short hf ha t])
          (wnorm_nonneg ..)).trans (le_abs_self _))
    _ = _ := by rw [integral_const_mul, ← spanSize_sq, ← pow_two]

end Circuit

/-! ## Norm estimates on a compact time window -/

/-- Forward time window including start and short-burst times. -/
structure Window (T : Set ℝ) : Prop where
  segment {t} : t ∈ T → Icc 0 t ⊆ T
  nonneg {t} : t ∈ T → 0 ≤ t
  compact : IsCompact T
  start : Icc 0 (1 / 4) ⊆ T

theorem Window.icc {t : ℝ} (ht : 1 / 4 ≤ t) : Window (Icc 0 t) :=
  ⟨fun h => Icc_subset_Icc_right h.2, fun h => h.1, isCompact_Icc, Icc_subset_Icc_right ht⟩

/-- Integrated norm. -/
def mass (T : Set ℝ) (v : Traj I) : ℝ :=
  ∫ t in T, wnorm 1 (v t)

/-- L² in time norm. -/
def bulk (T : Set ℝ) (v : Traj I) : ℝ :=
  Real.sqrt (∫ t in T, wnorm 1 (v t) ^ 2)

theorem mass_nonneg (T : Set ℝ) (v : Traj I) : 0 ≤ mass T v :=
  integral_nonneg fun _ => wnorm_nonneg ..

theorem bulk_nonneg (T : Set ℝ) (v : Traj I) : 0 ≤ bulk T v :=
  Real.sqrt_nonneg _

theorem bulk_sq (T : Set ℝ) (v : Traj I) :
    bulk T v ^ 2 = ∫ t in T, wnorm 1 (v t) ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem Burst.bulk_eq (hv : Burst v) (hT : Window T) : bulk T v = spanSize v := by
  unfold bulk spanSize
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  rw [hv.norm_zero t (mt (@hT.start t) ht), pow_two, mul_zero]

theorem Burst.mass_le (hv : Burst v) (T : Set ℝ) : mass T v ≤ spanSize v / 2 :=
  (setIntegral_le_integral hv.int (.of_forall fun _ => wnorm_nonneg ..)).trans
    (by rarith [hv.l1])

namespace Narrow

theorem norm_int (hv : Narrow T v) (hT : Window T) :
    IntegrableOn (fun t => wnorm 1 (v t)) T :=
  hv.wnorm_cont.integrableOn_compact hT.compact

theorem sq_int (hv : Narrow T v) (hT : Window T) :
    IntegrableOn (fun t => wnorm 1 (v t) ^ 2) T :=
  (hv.wnorm_cont.pow 2).integrableOn_compact hT.compact

theorem mass_add (hu : Narrow T u) (hv : Narrow T v) (hT : Window T) :
    mass T (fun t => u t + v t) ≤ mass T u + mass T v := by
  unfold mass
  rw [← integral_add (hu.norm_int hT) (hv.norm_int hT)]
  exact setIntegral_mono_on ((hu.add hv).norm_int hT)
    ((hu.norm_int hT).add (hv.norm_int hT)) hT.compact.measurableSet fun _ ht =>
      ((hu.fits ht).self.add (hv.fits ht).self).wnorm_le

theorem bulk_add (hu : Narrow T u) (hv : Narrow T v) (hT : Window T) :
    bulk T (fun t => u t + v t) ≤ 2 * (bulk T u + bulk T v) := by
  have h : bulk T (fun t => u t + v t) ^ 2 ≤ 2 * (bulk T u ^ 2 + bulk T v ^ 2) := by
    rw [bulk_sq, bulk_sq, bulk_sq, ← integral_add (hu.sq_int hT) (hv.sq_int hT),
      ← integral_const_mul]
    refine setIntegral_mono_on ((hu.add hv).sq_int hT)
      (((hu.sq_int hT).add (hv.sq_int hT)).const_mul _) hT.compact.measurableSet ?_
    intro t ht
    exact (pow_le_pow_left₀ (wnorm_nonneg ..)
      ((hu.fits ht).self.add (hv.fits ht).self).wnorm_le _).trans
      (by rarith [sq_nonneg (wnorm 1 (u t) - wnorm 1 (v t))])
  apply (sq_le_sq₀ (bulk_nonneg ..) (mul_nonneg zero_le_two
    (add_nonneg (bulk_nonneg ..) (bulk_nonneg ..)))).mp
  rarith [h, sq_nonneg (bulk T u), sq_nonneg (bulk T v), bulk_nonneg T u * bulk_nonneg T v]

theorem mass_mono (hu : Narrow T u) (hv : Narrow T v) (hT : Window T)
    (h : ∀ t ∈ T, wnorm 1 (u t) ≤ wnorm 1 (v t)) :
    mass T u ≤ mass T v :=
  setIntegral_mono_on (hu.norm_int hT) (hv.norm_int hT) hT.compact.measurableSet h

theorem bulk_mono (hu : Narrow T u) (hv : Narrow T v) (hT : Window T)
    (h : ∀ t ∈ T, wnorm 1 (u t) ≤ wnorm 1 (v t)) :
    bulk T u ≤ bulk T v :=
  Real.sqrt_le_sqrt (setIntegral_mono_on (hu.sq_int hT) (hv.sq_int hT)
    hT.compact.measurableSet fun t ht => pow_le_pow_left₀ (wnorm_nonneg ..) (h t ht) 2)

theorem mass_bound (hu : Narrow T u) (hT : Window T) {p : ℝ → ℝ} (hp : IntegrableOn p T)
    (h : ∀ t ∈ T, wnorm 1 (u t) ≤ p t) :
    mass T u ≤ ∫ t in T, p t :=
  setIntegral_mono_on (hu.norm_int hT) hp hT.compact.measurableSet h

theorem bulk_sq_bound (hu : Narrow T u) (hT : Window T) {a : ℝ}
    (h : ∀ t ∈ T, wnorm 1 (u t) ≤ a) :
    bulk T u ^ 2 ≤ a * mass T u := by
  rw [bulk_sq, mass, ← integral_const_mul]
  refine setIntegral_mono_on (hu.sq_int hT) ((hu.norm_int hT).const_mul _)
    hT.compact.measurableSet fun t ht => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h t ht) (wnorm_nonneg ..)

end Narrow

/-! ## Observable argument

Here we formulate the estimates used for the underlying parametrix.
An observable acts slice-by-slice. Apply the above energy argument
to its output. The error to pay is the integral of a commutator error,
the defect in the operator transport equation. It suffices to have this
estimate on the time window from initial time until the desired output;
both the wave and the source are tested with this *same* time-dependent
observable. We use it both for direct capture estimates and (in the
density argument) to compare squared energies.

We also apply the difference version to compare with symmetry-projected
waves.
-/

/-- Window, computational box and good generator. -/
structure Cell (T : Set ℝ) (s : Set I) (A : ℝ → MatOp I I) : Prop where
  window : Window T
  finite : s.Finite
  anti (t) : (A t)† = -A t
  columns : Columns univ A

/-- Observable and its derivative on the window. It cannot see outside
the computational box. -/
structure Probe (T : Set ℝ) (s : Set I) (X Y : ℝ → MatOp I I) : Prop where
  box : ∀ t ∈ T, Box s s (X t).run
  columns : Columns T X
  columns' : Columns T Y
  deriv : MatDeriv T X Y

/-- Always skew the generator before applying `ignite`. This does not
affect computations in a good cell, but helps with continuity. -/
def answer (s : Set I) (A : ℝ → MatOp I I) (f : Traj I) : Traj I :=
  ignite s (fun t => skew (A t)) f

/-- Path after applying some operator. -/
def tested (X : ℝ → MatOp I J) (f : Traj I) : Traj J :=
  fun t => X t (f t)

/-- Observable transport error. -/
def defect (A X Y : ℝ → MatOp I I) (t : ℝ) : MatOp I I :=
  Y t + X t ⊚ A t - A t ⊚ X t

variable {X Y : ℝ → MatOp I I}

namespace Cell

variable (C : Cell T s A)
include C

theorem circuit (hf : Burst f) :
    Circuit univ s A f (answer s A f) := by
  have he : (fun t => skew (A t)) = A :=
    funext fun t => skew_eq (C.anti t)
  rw [answer, he]
  exact circuit_ignite C.finite
    (fun _ _ => continuousOn_univ.mp (C.columns.cont _ _))
    (continuousOn_univ.mp hf.continuousOn)

theorem local_circuit (hf : Burst f) :
    Circuit T s A f (answer s A f) :=
  (C.circuit hf).mono (subset_univ _)

theorem bound (hf : Burst f) (t) :
    wnorm 1 (answer s A f t) ≤ spanSize f / 2 :=
  (C.circuit hf).bound_short hf C.anti t

theorem mass_rule (h : Circuit T s A f u) (hf : Narrow T f) {t} (ht : t ∈ T) :
    wnorm 1 (u t) ≤ mass T f := by
  have htn := C.window.nonneg ht
  refine (h.bound hf (fun _ _ => C.anti _) (t := t)
    (by rw [uIcc_of_le htn]; exact C.window.segment ht)).trans ?_
  rw [intervalIntegral.integral_of_le htn,
    abs_of_nonneg (integral_nonneg fun _ => wnorm_nonneg ..)]
  exact setIntegral_mono_set (hf.norm_int C.window) (.of_forall fun _ => wnorm_nonneg ..)
    (.of_forall fun _ hr => C.window.segment ht ⟨hr.1.le, hr.2⟩)

theorem tested_source (hf : Burst f) (P : Probe T s X Y) : Burst (tested X f) :=
  hf.act (P.columns.mono C.window.start)

theorem defect_columns (P : Probe T s X Y) : Columns T (defect A X Y) :=
  have h := C.columns.mono (subset_univ T)
  (P.columns'.add (P.columns.mul h)).sub (h.mul P.columns)

end Cell

theorem Circuit.test_equation (h : Circuit T s A f u) (P : Probe T s X Y) :
    PathDerivOn T (tested X u)
      (fun t => A t (tested X u t) + (tested X f t + defect A X Y t (u t))) := by
  refine (h.act_deriv P.deriv (fun t ht => (P.box t ht).inp)).congr_deriv ?_
  intro t ht
  beta_reduce
  rw [map_add, tested, tested, defect, MatOp.sub_ap, MatOp.add_ap,
    MatOp.mul_ap_finSupp (h.narrow.fin ht), MatOp.mul_ap_finSupp (h.narrow.fin ht)]
  abel

theorem Circuit.test (h : Circuit T s A f u) (P : Probe T s X Y) :
    Circuit T s A (fun t => tested X f t + defect A X Y t (u t)) (tested X u) :=
  ⟨by rw [tested, h.zero, map_zero], h.fin, fun t ht => (P.box t ht).out.write _,
    fun i _ t ht => h.test_equation P i t ht⟩

namespace Cell

variable (C : Cell T s A)
include C

theorem error_path (h : Circuit T s A f u) (P : Probe T s X Y) :
    Narrow T (tested (defect A X Y) u) :=
  (C.defect_columns P).act h.narrow

theorem test_bound (h : Circuit T s A f u) (hf : Burst f) (P : Probe T s X Y)
    {t} (ht : t ∈ T) :
    wnorm 1 (tested X u t) ≤
      spanSize (tested X f) / 2 + mass T (tested (defect A X Y) u) :=
  have hx := C.tested_source hf P
  have hx' := hx.toNarrow.mono (subset_univ T)
  have he := C.error_path h P
  (C.mass_rule (h.test P) (hx'.add he) ht).trans
    ((hx'.mass_add he C.window).trans (add_le_add_left (hx.mass_le T) _))

theorem stability (h : Circuit T s A f u) {e : Traj I} (he : Narrow T e)
    (k : Circuit T s A (fun t => f t + e t) v) {t} (ht : t ∈ T) :
    wnorm 1 (v t - u t) ≤ mass T e := by
  have q := k.sub h
  simp only [add_sub_cancel_left] at q
  exact C.mass_rule q he ht

/-- Error upon comparing to the response to the tested source. -/
theorem test_difference (h : Circuit T s A f u) (hf : Burst f) (P : Probe T s X Y)
    {t} (ht : t ∈ T) :
    wnorm 1 (tested X u t - answer s A (tested X f) t) ≤
      mass T (tested (defect A X Y) u) :=
  C.stability (C.local_circuit (C.tested_source hf P)) (C.error_path h P) (h.test P) ht

/-- Error upon comparing to the original trajectory. -/
theorem capture (h : Circuit T s A f u) (hf : Burst f) (P : Probe T s X Y)
    {t} (ht : t ∈ T) :
    wnorm 1 (tested X u t - u t) ≤
      spanSize (fun r => tested X f r - f r) / 2 + mass T (tested (defect A X Y) u) := by
  have hx := (C.tested_source hf P).sub hf
  have hx' := hx.toNarrow.mono (subset_univ T)
  have he := C.error_path h P
  refine le_trans ?_ ((hx'.mass_add he C.window).trans (add_le_add_left (hx.mass_le T) _))
  refine C.stability h (hx'.add he) ?_ ht
  simp only [← add_assoc, add_sub_cancel]
  exact h.test P

end Cell

/-! ## Energy ledger

To track an energy-weighted observable, we will use the energy of
the response to an observed source (not just the energy of an observed
response). We give the resulting error estimate.
-/

/-- Useful when exact norm estimates are kept. -/
theorem abs_wnorm_sub {x y : Arr I} (hx : Fits 1 x) (hy : Fits 1 y) :
    |wnorm 1 x - wnorm 1 y| ≤ wnorm 1 (x - y) := by
  have b := (hx.sub hy).self
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have c := b.add hy.self
    rw [sub_add_cancel] at c
    exact sub_le_iff_le_add.mpr c.wnorm_le
  · have c := b.neg.add hx.self
    rw [neg_sub, sub_add_cancel] at c
    exact sub_le_iff_le_add.mpr c.wnorm_le

theorem Cell.test_energy (C : Cell T s A) (h : Circuit T s A f u) (hf : Burst f)
    (P : Probe T s X Y) {t} (ht : t ∈ T) :
    |wnorm 1 (answer s A (tested X f) t) ^ 2 - wnorm 1 (tested X u t) ^ 2| ≤
      (spanSize (tested X f) + mass T (tested (defect A X Y) u)) *
        mass T (tested (defect A X Y) u) := by
  rw [abs_sub_comm, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..))]
  have hb := C.tested_source hf P
  refine mul_le_mul ?_ ?_ (abs_nonneg _)
    (add_nonneg (spanSize_nonneg _) (mass_nonneg ..))
  · rarith [C.test_bound h hf P ht, C.bound hb t]
  · exact (abs_wnorm_sub ((h.test P).narrow.fits ht)
      ((C.local_circuit hb).narrow.fits ht)).trans (C.test_difference h hf P ht)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para

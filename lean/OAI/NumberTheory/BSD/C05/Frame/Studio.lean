module
public import OAI.NumberTheory.BSD.C05.Gauss.Basic
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Matrix
public import OAI.NumberTheory.BSD.C05.Flags.More
public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C05.Wdot

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

/-! ## Optional typeclass caches

Shortcuts for frame computations. All instances here are synthesized
by `inferInstance`; no mathematical variation intended.
-/

namespace OAI.NumberTheory.BSD.GFrame.Studio.Fast
open Paints
section
variable (P : Paint)
@[reducible] scoped instance : TopologicalSpace P.Swatch := inferInstance
@[reducible] scoped instance : AddCommMonoid P.Swatch := inferInstance
@[reducible] scoped instance : Module ℝ P.Swatch := inferInstance
@[reducible] scoped instance : NormedAddCommGroup P.Swatch := inferInstance
@[reducible] scoped instance : NormedSpace ℝ P.Swatch := inferInstance
scoped instance : FiniteDimensional ℝ P.Swatch := inferInstance
@[reducible] scoped instance : Dist P.Swatch := inferInstance
@[reducible] scoped instance : Zero P.Swatch := inferInstance
@[reducible] scoped instance : LE P.Swatch := inferInstance
@[reducible] scoped instance : Norm P.Swatch := inferInstance
@[reducible] scoped instance : PseudoMetricSpace P.Swatch := inferInstance
@[reducible] scoped instance : SeminormedAddCommGroup P.Swatch := inferInstance
@[reducible] scoped instance : AddCommGroup P.Swatch := inferInstance
@[reducible] scoped instance : SMul ℝ P.Swatch := inferInstance
end

section
variable (ι : Type*) [Fintype ι]
@[reducible] scoped instance : TopologicalSpace (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : AddCommMonoid (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : Module ℝ (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : NormedAddCommGroup (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : NormedSpace ℝ (EuclideanSpace ℝ ι) := inferInstance
scoped instance : FiniteDimensional ℝ (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : SMul ℝ (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : Norm (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : PseudoMetricSpace (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : Zero (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : Dist (EuclideanSpace ℝ ι) := inferInstance
@[reducible] scoped instance : InnerProductSpace ℝ (EuclideanSpace ℝ ι) := inferInstance
end
end OAI.NumberTheory.BSD.GFrame.Studio.Fast

open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast

namespace OAI.NumberTheory.BSD.Paints.Paint
variable (P : Paint)

/-- A continuous retraction to PSD swatches. -/
def psdRetract (X : P.Swatch) : P.Swatch :=
  X + Metric.infDist X {Y | 0 ≤ Y} • 1

lemma psdRetract_nonneg (X : P.Swatch) : 0 ≤ P.psdRetract X := by
  obtain ⟨Y,hY,e⟩ := P.isClosed_nonneg.exists_infDist_eq_dist ⟨0,by simp⟩ X
  exact le_trans (show 0 ≤ Y from hY) (P.le_add_smul_one (by rw [e,dist_comm]))

lemma psdRetract_eq {X : P.Swatch} (hX : 0 ≤ X) : P.psdRetract X = X := by
  rw [psdRetract, Metric.infDist_zero_of_mem hX, zero_smul, add_zero]

lemma continuous_psdRetract : Continuous P.psdRetract :=
  continuous_id.add ((Metric.continuous_infDist_pt _).smul continuous_const)

lemma slow_psdRetract : Slow P.psdRetract :=
  Slow.id.add ((Slow.of_lipschitz (Metric.lipschitz_infDist_pt _)).smul (Slow.const _))

end OAI.NumberTheory.BSD.Paints.Paint

namespace OAI.NumberTheory.BSD.GFrame
open Paints

/-! ## Studio (root) -/

structure Studio where
  P : Paint
  L : Type 1
  [lat : RankLat L]
  d : MatrixDegree P L
  e : P.Euler
  closed : d.Closed
  ei : d.EI e

attribute [instance] Studio.lat

namespace Studio
variable (T : Studio)

abbrev F := ShaFiniteness.F T.L

/-- Regular flags (degree domain). -/
def ok : T.F → Prop := T.d.Regular

/-- Degree of a flag, linear in the swatch. -/
def D (x : T.F) : T.P.Swatch →L[ℝ] ℝ := T.P.dotL.left (T.d.spread x)

/-- Optimizer with list charges. -/
def q (X : T.P.Swatch) (xs : List T.F) : T.F :=
  T.d.opt (ask X xs.get 1)

/-- Slope flag at a PSD test. -/
def G (X : T.P.Swatch) : T.F := T.d.opt (bare X)

/-- Proximal flag at a PSD test. -/
def prox (X : T.P.Swatch) (x : T.F) : T.F :=
  T.q X [x]

end Studio

/-! ## States -/

/-- Admissible grading. -/
structure Studio.State (T : Studio) where
  grade : Grading T.L
  pos : ∀ i, 0 < total (grade.Cell i)
  regular : T.d.GradingRegular grade
  closed : (T.d.graded regular).Closed
  ei : (T.d.graded regular).EI T.e

variable {T : Studio}

namespace Studio.State
variable (s : T.State)

/-- The changed energy problem (same Euler). -/
@[implicit_reducible] def here : Studio :=
  { P := T.P
    e := T.e
    L := s.grade.Gr
    d := T.d.graded s.regular
    closed := s.closed
    ei := s.ei }

abbrev d := T.d.graded s.regular
abbrev F := ShaFiniteness.F s.grade.Gr

def ok : s.F → Prop := s.here.ok
def D : s.F → T.P.Swatch →L[ℝ] ℝ := s.here.D
def q : T.P.Swatch → List s.F → s.F := s.here.q

/-- Slope flag in this state. Extended continuously outside PSD cone. -/
def G (X : T.P.Swatch) : s.F := s.here.G (T.P.psdRetract X)

lemma G_here {X : T.P.Swatch} (hX : 0 ≤ X) : s.G X = s.here.G X := by
  rw [G, T.P.psdRetract_eq hX]

def prox : T.P.Swatch → s.F → s.F := s.here.prox

/-- Transport from the ungraded problem. -/
def push : T.F → s.F := s.grade.gradeF

abbrev Z := EuclideanSpace ℝ s.grade.I

/-- Slot masses. -/
def w : s.grade.I → ℝ := fun i => total (s.grade.Cell i)

/-- Unscaled mean degree per slot. -/
def mean (i : s.grade.I) : T.P.Swatch := T.d.cellMean s.grade i

def g : T.P.Swatch →L[ℝ] s.Z :=
  ((wEuclidean s.w).comp <| LinearMap.pi fun i => (T.P.dotL.left (s.mean i)).toLinearMap)
  |>.toContinuousLinearMap

/-- Central flag. -/
def mark (z : s.Z) : s.F := LatPi.central (fun i => z i / √(s.w i))

/-- (Orthogonal) central coordinate. -/
def cen (x : s.F) : s.Z := WithLp.toLp _ fun i => len (ShaFiniteness.WProd.get x i) / √(s.w i)

/-- Distance from center. -/
def res (x : s.F) : ℝ := dist x (s.mark (s.cen x))

/-- Add a central vector. -/
def slide (x : s.F) (z : s.Z) : s.F := cadd x (s.mark z)

/-- Remove the central part. -/
def center (x : s.F) : s.F := s.slide x (-s.cen x)

def b : T.P.Euler := T.e + ∑ i, s.w i • T.P.spark (s.mean i) (s.mean i)

end Studio.State

/-- A journey between admissible gradings; e.g. further refinement. -/
structure Travel (s t : T.State) where
  move : s.F → t.F
  up : s.Z →ₗ[ℝ] t.Z
  size_move (x : s.F) : size (move x) = size x
  dist_move (x y : s.F) : dist (move x) (move y) ≤ dist x y
  ok_move {x : s.F} : s.ok x → t.ok (move x)
  le_D_move {X : T.P.Swatch} {x : s.F} :
    0 ≤ X → s.ok x → s.D x X ≤ t.D (move x) X
  move_push (x : T.F) : move (s.push x) = t.push x
  move_mark (z : s.Z) : move (s.mark z) = t.mark (up z)

namespace Travel

def refl (s : T.State) : Travel s s where
  move := id
  up := .id
  size_move _ := rfl
  dist_move _ _ := le_rfl
  ok_move h := h
  le_D_move _ _ := le_rfl
  move_push _ := rfl
  move_mark _ := rfl

def trans {s t u : T.State} (r : Travel s t) (r' : Travel t u) : Travel s u where
  move x := r'.move (r.move x)
  up := r'.up.comp r.up
  size_move x := (r'.size_move _).trans (r.size_move x)
  dist_move x y := (r'.dist_move ..).trans (r.dist_move x y)
  ok_move h := r'.ok_move (r.ok_move h)
  le_D_move h hx := (r.le_D_move h hx).trans (r'.le_D_move h (r.ok_move hx))
  move_push x := by rw [move_push, move_push]
  move_mark z := by rw [move_mark, move_mark]; rfl

end Travel
end OAI.NumberTheory.BSD.GFrame

namespace OAI.NumberTheory.BSD.GFrame.Studio.Fast
section
variable {T : Studio} (s : T.State)
@[reducible] scoped instance : Dist s.F := inferInstance
@[reducible] scoped instance : Zero s.F := inferInstance
@[reducible] scoped instance : PseudoMetricSpace s.F := inferInstance
@[reducible] scoped instance : TopologicalSpace s.F := inferInstance
@[reducible] scoped instance : MetricSpace s.F := inferInstance
@[reducible] scoped instance : Cone s.F := inferInstance
end
end OAI.NumberTheory.BSD.GFrame.Studio.Fast

/-! ## Central formulas and the Euler bonus -/

open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast

namespace OAI.NumberTheory.BSD.GFrame
open Paints

namespace Studio
variable (T : Studio)

lemma D_eq (x : T.F) (X : T.P.Swatch) : T.D x X = X ⬝ₘ T.d.spread x := rfl

lemma G_eq (X : T.P.Swatch) : T.G X = T.d.opt (bare X) := rfl

lemma e_symm (X Y : T.P.Swatch) : T.e X Y = T.e Y X := T.ei.symm X Y

namespace State
variable {T} (s : T.State)

lemma D_eq (x : s.F) (X : T.P.Swatch) : s.D x X = X ⬝ₘ s.d.spread x := rfl

lemma G_eq {X : T.P.Swatch} (hX : 0 ≤ X) : s.G X = s.d.opt (bare X) :=
  s.G_here hX

lemma w_pos (i : s.grade.I) : 0 < s.w i := s.pos i

lemma mean_cell (i : s.grade.I) : (T.d.cell s.regular i).mean = s.mean i :=
  T.d.mean_cell s.regular i

lemma g_eq (X : T.P.Swatch) :
    s.g X = wEuclidean s.w (fun i => X ⬝ₘ s.mean i) := rfl

lemma g_apply (X : T.P.Swatch) (i : s.grade.I) :
    s.g X i = √(s.w i) * (X ⬝ₘ s.mean i) := rfl

lemma inner_g (X Y : T.P.Swatch) :
    ⟪s.g X, s.g Y⟫ = ∑ i, s.w i * (X ⬝ₘ s.mean i) * (Y ⬝ₘ s.mean i) := by
  rw [s.g_eq, s.g_eq, inner_wEuclidean (fun i => (s.w_pos i).le)]
  rfl

lemma inner_g_cov (X Y : T.P.Swatch) :
    ⟪s.g X, s.g Y⟫ = T.d.cellCov s.grade X Y :=
  s.inner_g X Y

lemma norm_g_sq (X : T.P.Swatch) :
    ‖s.g X‖ ^ 2 = T.d.squareMean s.grade X := by
  rw [← real_inner_self_eq_norm_sq, s.inner_g_cov, T.d.cellCov_self]

lemma mark_scaled (z : s.grade.I → ℝ) :
    s.mark (wEuclidean s.w z) = LatPi.central z := by
  unfold mark
  congr 1
  funext i
  exact mul_div_cancel_left₀ (z i) (Real.sqrt_pos.mpr (s.w_pos i)).ne'

lemma cen_apply (x : s.F) (i : s.grade.I) :
    s.cen x i = len (ShaFiniteness.WProd.get x i) / √(s.w i) := rfl

lemma b_apply (X Y : T.P.Swatch) :
    s.b X Y = T.e X Y + ∑ i, s.w i * T.P.spark (s.mean i) (s.mean i) X Y := by
  simp only [b, Biform.add_apply, Biform.sum_apply, Biform.smul_apply]

lemma b_sub (X Y : T.P.Swatch) :
    s.b X Y - ⟪s.g X, s.g Y⟫ =
      T.e X Y - ∑ i, s.w i * T.P.price (s.mean i) X Y := by
  rw [s.b_apply, s.inner_g]
  simp only [T.P.price_apply, mul_sub, mul_assoc, Finset.sum_sub_distrib]
  abel

lemma b_symm (X Y : T.P.Swatch) :
    s.b X Y = s.b Y X := by
  rw [s.b_apply, s.b_apply, T.e_symm]
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [T.P.spark_symm]

lemma e_le_b {X Y : T.P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    T.e X Y ≤ s.b X Y := by
  rw [s.b_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (s.w_pos i).le (T.P.spark_nonneg _ hX hY)))

lemma b_same (i : T.P.I) (x y : T.P.axis i → ℝ) :
    s.b (T.P.probe i x) (T.P.probe i y) =
      T.e (T.P.probe i x) (T.P.probe i y) + T.P.k i * ‖s.g (T.P.mix i x y)‖ ^ 2 := by
  rw [s.b_apply, ← real_inner_self_eq_norm_sq, s.inner_g, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun j _ => ?_))
  rw [T.P.spark_probe]
  ring

lemma b_diff {i j : T.P.I} (h : i ≠ j) (x : T.P.axis i → ℝ) (y : T.P.axis j → ℝ) :
    s.b (T.P.probe i x) (T.P.probe j y) = T.e (T.P.probe i x) (T.P.probe j y) := by
  simp [s.b_apply, fun m => T.P.spark_probe_of_ne m m h]

end State
end Studio
end OAI.NumberTheory.BSD.GFrame

/-! ## Slow utilities for paints and flags -/

namespace OAI.NumberTheory.BSD
open MeasureTheory

variable {E : Type*} [PseudoMetricSpace E] {Ω : Type*} [MeasurableSpace Ω]

section
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem av_clm [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : Measure Ω) (L : U →L[ℝ] V) (f : Ω → U) :
    av μ (fun x => L (f x)) = L (av μ f) :=
  av_lm μ L.toLinearMap f

namespace Paints.Biform

@[fun_prop] theorem slow {b : E → Biform U} {f g : E → U}
    (hb : Slow b) (hf : Slow f) (hg : Slow g) :
    Slow (fun x => b x (f x) (g x)) :=
  (Slow.clm_apply (f := fun x => (b x).clm) hb hf).clm_apply hg

variable [FiniteDimensional ℝ U] (b : Biform U)

theorem av_left (μ : Measure Ω) (f : Ω → U) (y : U) :
    av μ (fun x => b (f x) y) = b (av μ f) y :=
  av_clm μ (b.left y) f

theorem av_right (μ : Measure Ω) (y : U) (f : Ω → U) :
    av μ (fun x => b y (f x)) = b y (av μ f) :=
  av_clm μ (b.right y) f

theorem av_prod {E' : Type*} [PseudoMetricSpace E'] [MeasurableSpace E] [MeasurableSpace E']
    (μ : Measure E) (ν : Measure E') [Tame μ] [Tame ν] (f : E → U) (g : E' → U)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av (μ.prod ν) (fun z => b (f z.1) (g z.2)) = b (av μ f) (av ν g) := by
  rw [av_fubini _]; simp only [av_right, av_left]

end Paints.Biform
end

namespace Paints.Paint

variable (P : Paint)

@[fun_prop] theorem slow_dot {f g : E → P.Swatch} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => f x ⬝ₘ g x) :=
  Biform.slow (.const P.dotL) hf hg

@[fun_prop] theorem slow_mix (i : P.I) {f g : E → P.axis i → ℝ} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => P.mix i (f x) (g x)) :=
  .bilin (P.mixB i) hf hg

@[fun_prop] theorem slow_probe (i : P.I) {f : E → P.axis i → ℝ} (hf : Slow f) :
    Slow (fun x => P.probe i (f x)) := by
  simpa only [P.mix_self] using P.slow_mix i hf hf

theorem nonneg_av [MeasurableSpace E] (μ : Measure E) [Tame μ]
    {f : E → P.Swatch} (h : ∀ x, 0 ≤ f x) (hf : Slow f := by fun_prop) :
    0 ≤ av μ f := by
  apply P.nonneg_iff_probe.mpr
  intro i y
  rw [← P.dotL_apply, ← P.dotL.av_right]
  simp only [P.dotL_apply]
  exact av_nonneg (fun x => P.nonneg_iff_probe.mp (h x) i y) (P.slow_dot (.const (P.probe i y)) hf)

end Paints.Paint

namespace Slow

variable {X : Type*}

section
variable [PseudoMetricSpace X] [Zero X]

@[fun_prop] theorem size {f : E → X} (hf : Slow f) :
    Slow (fun x => size (f x)) :=
  hf.dist (const 0)

@[fun_prop] theorem pair {f g : E → X} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => pair (f x) (g x)) := by unfold HeckeWeil.AR.pair; fun_prop

end

variable [Cone X]

@[fun_prop] theorem cadd {f g : E → X} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => cadd (f x) (g x)) := by
  have h : Slow (fun z : X × X => HeckeWeil.AR.cadd z.1 z.2) :=
    of_continuous_dist (by fun_prop) (id.fst.size.add id.snd.size) 0 (fun _ => size_cadd_le ..)
  exact h.comp (g := fun x => (f x, g x)) (hf.prodMk hg)

@[fun_prop] theorem dil {a : E → ℝ} {f : E → X} (ha : Slow a) (hf : Slow f) :
    Slow (fun x => dil (a x) (f x)) := by
  have h : Slow (fun z : ℝ × X => HeckeWeil.AR.dil z.1 z.2) := by
    refine of_continuous_dist continuous_dil ((id.fst.max (const 0)).mul id.snd.size) 0 fun z => ?_
    rw [← dil_max_zero, dist_origin, size_dil (le_max_right ..)]
  exact h.comp (ha.prodMk hf)

end Slow
end OAI.NumberTheory.BSD

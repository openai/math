module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response.RealDriver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyJetIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A relative flux primitive

Second part of the construction for `RealTheory` (ADS Chapter Q).
We construct a Cartan-flux primitive operator satisfying a radial
condition at the wall, and establish its regularity and symmetries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

/-!
# Homotopies of closed two-forms

Calculus for the relative flux primitive. We work with matrix-valued
bilinear forms (skew on the region of interest) and homotopies on
the level of such forms, i.e., closed two-forms on the product
with a parameter interval.

At a point we like a version of the closedness condition
`∂ᵤA(v,w) = ∂ᵥA(u,w) − ∂𝓌A(u,v)`. It implies
skew symmetry of the differentiated form.
-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open WCart MeasureTheory

sb_fix_matrix

namespace Form

@[reducible] local instance (priority := 1001) fastTop
    (E : Type) [NormedAddCommGroup E] : TopologicalSpace E := by infer_instance

section
variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[reducible] def fastNorm : NormedAddCommGroup (E →L[ℝ] F) := by infer_instance

attribute [local instance 1002] fastNorm

@[reducible] def fastNS : NormedSpace ℝ (E →L[ℝ] F) := by infer_instance

end

attribute [local instance 1002] fastNorm fastNS

/-! ## Forms and pullback -/

variable (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M]
abbrev First (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] M
abbrev Second (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] First M E

variable {M}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Alt (A : Second M E) : Prop := ∀ u v, A u v = -A v u

def Law (A : E → Second M E) (x : E) : Prop :=
  ∀ u v w, fderiv ℝ A x u v w = fderiv ℝ A x v u w - fderiv ℝ A x w u v

lemma Alt.diag {A : Second M E} (a : Alt A) (v) : A v v = 0 := by
  have h : (2:ℝ) • (A v v) = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact (a v v).symm
  exact (smul_eq_zero_iff_right two_ne_zero).mp h

lemma Law.flip {A : E → Second M E} {x} (a : Law A x) (u v w) :
    fderiv ℝ A x u v w = -fderiv ℝ A x u w v := by
  rw [a u v w, a u w v, neg_sub]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma D_map (L : F →L[ℝ] G) {f : E → F} {x} (h : DifferentiableAt ℝ f x) (u) :
    fderiv ℝ (fun y => L (f y)) x u = L (fderiv ℝ f x u) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv u

noncomputable def at2 (u v : E) : Second M E →L[ℝ] M :=
  (ContinuousLinearMap.apply ℝ M v).comp (ContinuousLinearMap.apply ℝ (First M E) u)

noncomputable def back (R : F →L[ℝ] E) (A : Second M E) : Second M F :=
  ((ContinuousLinearMap.compL ℝ F E M).flip R).comp (A.comp R)

lemma back_apply (R : F →L[ℝ] E) (A : Second M E) (u v) :
    back R A u v = A (R u) (R v) := rfl

lemma back_sm :
    ContDiff ℝ ∞ (fun p : (F →L[ℝ] E) × Second M E => back p.1 p.2) :=
  ((ContinuousLinearMap.compL ℝ F E M).flip.contDiff.comp contDiff_fst).clm_comp
    (contDiff_snd.clm_comp contDiff_fst)

noncomputable def pull (f : F → E) (A : E → Second M E) (x) :=
  back (fderiv ℝ f x) (A (f x))

section
variable {A : E → Second M E} {f : F → E} {x : F}

lemma pull_smAt (a : ContDiffAt ℝ ∞ A (f x)) (b : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (pull f A) x :=
  (back_sm (M := M) (F := F) (E := E)).contDiffAt.comp
    (f := fun x => (fderiv ℝ f x, A (f x))) x
    ((b.fderiv_right (by simp)).prodMk (a.comp x b))

lemma pull_sm (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pull f A) :=
  contDiff_iff_contDiffAt.mpr fun _ => pull_smAt a.contDiffAt b.contDiffAt

lemma pull_apply (u v : F) :
    pull f A x u v = A (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := rfl

lemma pull_D (a : ContDiffAt ℝ ∞ A (f x)) (b : ContDiffAt ℝ ∞ f x) (u v w) :
    fderiv ℝ (pull f A) x u v w =
      A (f x) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) +
      (A (f x) (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
        fderiv ℝ A (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w)) := by
  have p := (pull_smAt a b).differentiableAt (by simp)
  have c := (a.differentiableAt (by simp)).hasFDerivAt.comp x
    (b.differentiableAt (by simp)).hasFDerivAt
  have d (v) := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x
    (((b.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
  have e := (at2 (M := M) v w).hasFDerivAt.comp x p.hasFDerivAt
  exact DFunLike.congr_fun (e.unique
    ((c.clm_apply (d v)).clm_apply (d w))) u

lemma pull_law (a : ContDiffAt ℝ ∞ A (f x)) (b : ContDiffAt ℝ ∞ f x)
    (alt : Alt (A (f x))) (law : Law A (f x)) :
    Law (pull f A) x := by
  intro u v w
  simp only [pull_D a b]
  have s := b.isSymmSndFDerivAt (by simp)
  rw [law, s u v, s u w, s v w, alt _ (fderiv ℝ (fderiv ℝ f) x w u)]
  abel

end

/-! ## Integration -/

lemma D_int {K : Set F} [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : Measure F} [IsFiniteMeasureOnCompacts μ] [CompleteSpace M] [CompleteSpace G]
    {f : E → F → G} {x : E} (k : IsCompact K)
    (h : ∀ y ∈ K, ContDiffAt ℝ ∞ (fun p : E × F => f p.1 p.2) (x,y))
    (L : (E →L[ℝ] G) →L[ℝ] M) :
    L (fderiv ℝ (fun x => ∫ y in K, f x y ∂μ) x) =
      ∫ y in K, L (fderiv ℝ (fun x => f x y) x) ∂μ := by
  rw [(hasFDerivAt_setIntegral_compact k (fun y hy => (h y hy).of_le (by simp))).fderiv]
  symm
  refine L.integral_comp_comm (ContinuousOn.integrableOn_compact k ?_)
  intro y hy
  have a : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun x => f x y) x) y :=
    ((h y hy).comp (y,x) (contDiffAt_snd.prodMk contDiffAt_fst)).fderiv
      contDiffAt_const (by simp)
  exact a.continuousAt.continuousWithinAt

section
variable (M)

noncomputable def at3 (u v w : E) : (E →L[ℝ] Second M E) →L[ℝ] M :=
  (at2 v w).comp (ContinuousLinearMap.apply ℝ _ u)

noncomputable def test (u v w : E) :=
  at3 M u v w - (at3 M v u w - at3 M w u v)

variable {M}

lemma test_eq (A : E → Second M E) (x : E) :
    Law A x ↔ ∀ u v w, test M u v w (fderiv ℝ A x) = 0 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero.symm

lemma int_law {K : Set F} [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : Measure F} [IsFiniteMeasureOnCompacts μ] [CompleteSpace M]
    {A : E → F → Second M E} {x : E} (k : IsCompact K)
    (h : ∀ y ∈ K, ContDiffAt ℝ ∞ (fun p : E × F => A p.1 p.2) (x,y))
    (a : ∀ y ∈ K, Law (fun x => A x y) x) :
    Law (fun x => ∫ y in K, A x y ∂μ) x := by
  rw [test_eq]
  intro u v w
  exact (D_int k h _).trans (setIntegral_eq_zero_of_forall_eq_zero
    (fun y hy => (test_eq _ _).mp (a y hy) u v w))

lemma Law.scale {A : E → Second M E} {x : E} (a : Law A x)
    (h : DifferentiableAt ℝ A x) (r : ℝ) : Law (fun y => r • A y) x := by
  rw [test_eq]
  intro u v w
  rw [fderiv_fun_const_smul h, map_smul, (test_eq _ _).mp a, smul_zero]

lemma law_closure {A : E → Second M E} (h : ContDiff ℝ ∞ A) {S : Set E}
    (a : ∀ x ∈ S, Law A x) {x} (hx : x ∈ closure S) : Law A x := by
  rw [test_eq]
  intro u v w
  exact isClosed_eq ((test M u v w).continuous.comp (h.continuous_fderiv (by simp)))
    continuous_const |>.closure_subset_iff.mpr (fun y hy => (test_eq _ _).mp (a y hy) u v w) hx

end

/-! ## Integrating a closed form in one variable -/

abbrev Path (M E : Type) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × ℝ → Second M (E × ℝ)

noncomputable def theta : Second M (E × ℝ) →L[ℝ] First M E :=
  -(((ContinuousLinearMap.compL ℝ E (E × ℝ) M).flip (.inl ..)).comp
    (ContinuousLinearMap.apply ℝ _ ((0,1):E × ℝ)))

noncomputable def along (A : Path M E) (x : E) : First M E :=
  ∫ s in (0:ℝ)..1, theta (A (x,s))

noncomputable def curl (u v : E) : (E →L[ℝ] First M E) →L[ℝ] M :=
  at2 u v - at2 v u

noncomputable def d (a : E → First M E) (x u v) := curl u v (fderiv ℝ a x)

lemma theta_apply (A : Second M (E × ℝ)) (u) : theta A u = -A (0,1) (u,0) := rfl

section
variable {A : Path M E}

lemma along_eval [CompleteSpace M] (h : Continuous A) (x u : E) :
    along A x u = ∫ s in (0:ℝ)..1, -A (x,s) (0,1) (u,0) :=
  ((ContinuousLinearMap.apply ℝ M u).intervalIntegral_comp_comm
    ((theta.continuous.comp (h.comp ((continuous_const (y := x)).prodMk continuous_id'))).intervalIntegrable
      (μ := volume) 0 1)).symm

lemma curl_theta (h : ContDiff ℝ ∞ A) {x : E} {s} (l : Law A (x,s)) (u v) :
    curl u v (fderiv ℝ (fun y => theta (A (y,s))) x) =
      -fderiv ℝ A (x,s) (0,1) (u,0) (v,0) := by
  have b := theta.hasFDerivAt.comp x
    (((h.differentiable (by simp) (x,s)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)))
  refine (congrArg (curl u v) b.fderiv).trans ?_
  conv_rhs => rw [l, neg_sub]
  exact neg_sub_neg ..

lemma d_along [CompleteSpace M] (h : ContDiff ℝ ∞ A)
    {x} (l : ∀ s ∈ Icc (0:ℝ) 1, Law A (x,s)) (u v) :
    d (along A) x u v = A (x,0) (u,0) (v,0) - A (x,1) (u,0) (v,0) := by
  have e : along A = fun y => ∫ s in Icc (0:ℝ) 1, theta (A (y,s)) := by
    funext y
    rw [along, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [d, e, D_int isCompact_Icc
    (fun _ _ => (theta.contDiff.comp h).contDiffAt) (curl u v)]
  rw [setIntegral_congr_fun measurableSet_Icc (fun s hs => curl_theta h (l s hs) u v),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg]
  let j := at2 (M := M) ((u,0):E × ℝ) (v,0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => j (A (x,s))), neg_sub]
  · rfl
  · intro s _
    exact j.hasFDerivAt.comp_hasDerivAt s
      (((h.differentiable (by simp) (x,s)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_const s x).prodMk (hasDerivAt_id s)))
  · exact ((at3 M ((0,1):E × ℝ) (u,0) (v,0)).continuous.comp
      ((h.continuous_fderiv (by simp)).comp ((continuous_const (y := x)).prodMk continuous_id'))
      ).intervalIntegrable ..

end

/-! ## Linear relations and covariance

All of the homotopy constructions will transport certain linear
relations among three forms, potentially involving a coordinate
change (rotation and time shift) on one form and fixed linear maps
on the coefficients. We give the pointwise notion here. -/

/-- A pair of fixed linear maps on coefficients. -/
structure Pairing (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] where
  left : M →L[ℝ] M
  right : M →L[ℝ] M

namespace Pairing

def Rel (l : Pairing M) (a b c : M) : Prop := c = l.left a + l.right b

namespace Rel

variable {l : Pairing M} {a b c : M}

lemma zero : l.Rel 0 0 0 := by simp [Rel]

lemma smul (h : l.Rel a b c) (r : ℝ) : l.Rel (r • a) (r • b) (r • c) := by
  rw [Rel, h, smul_add, map_smul, map_smul]

lemma neg (h : l.Rel a b c) : l.Rel (-a) (-b) (-c) := by
  rw [Rel, h, neg_add, map_neg, map_neg]

lemma add {a' b' c' : M} (h : l.Rel a b c) (k : l.Rel a' b' c') :
    l.Rel (a+a') (b+b') (c+c') := by
  rw [Rel, h, k, map_add, map_add, add_add_add_comm]

lemma integral {X : Type} [MeasurableSpace X] {μ : Measure X} [CompleteSpace M]
    {f g h : X → M} (a : Integrable f μ) (b : Integrable g μ)
    (r : ∀ᵐ x ∂μ, l.Rel (f x) (g x) (h x)) :
    l.Rel (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, h x ∂μ) := by
  rw [Rel, ← l.left.integral_comp_comm a, ← l.right.integral_comp_comm b,
    ← integral_add (l.left.integrable_comp a) (l.right.integrable_comp b)]
  exact integral_congr_ae r

lemma along [CompleteSpace M] {A B C : Path M E}
    (a : Continuous A) (b : Continuous B) (c : Continuous C)
    {x y u v : E}
    (r : ∀ s ∈ Icc (0:ℝ) 1, l.Rel (A (x,s) (0,1) (u,0))
      (B (y,s) (0,1) (v,0)) (C (y,s) (0,1) (v,0))) :
    l.Rel (along A x u) (along B y v) (along C y v) := by
  have k (A : Path M E) (h : Continuous A) (x u) :
      IntegrableOn (fun s => -A (x,s) (0,1) (u,0)) (Icc (0:ℝ) 1) :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      ((at2 ((0,1):E × ℝ) (u,0)).continuous.comp
        (h.comp ((continuous_const (y := x)).prodMk continuous_id'))).neg.continuousOn
  rw [along_eval a, along_eval b, along_eval c]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral (k _ a x u) (k _ b y v)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => (r _ hs).neg)

end Rel
end Pairing

/-! ## Coordinate bridge -/

abbrev Vd := V 4
abbrev One := First (CM 5) Vd
abbrev Two := Second (CM 5) Vd

abbrev e (i : Fin 4) : Vd := Pi.single i 1

lemma sum_e (v : Vd) : ∑ i, v i • e i = v := by
  funext j
  simp [Finset.sum_apply, e, Pi.single_apply]

noncomputable def down : One →L[ℝ] Form1 ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ _ (e i)

/-- Build the bilinear form with given matrix in the standard basis. -/
noncomputable def rep (B : Form2 ℂ) : Two :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight
    (∑ j, (ContinuousLinearMap.proj j).smulRight (B i j))

lemma rep_eval (B : Form2 ℂ) (u v) : rep B u v = eval2 B u v := by
  simp [rep, eval2, Finset.smul_sum, mul_smul]

lemma rep_e (B : Form2 ℂ) (i j) : rep B (e i) (e j) = B i j := by
  simp [rep_eval, eval2, e, Pi.single_apply]

noncomputable def upLin : Form2 ℂ →ₗ[ℝ] Two where
  toFun := rep
  map_add' A B := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    simp [rep_eval, eval2, smul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    simp [rep_eval, eval2, Finset.smul_sum, smul_comm _ c]

noncomputable def up : Form2 ℂ →L[ℝ] Two :=
  upLin.toContinuousLinearMap

lemma up_eval (B : Form2 ℂ) (u v) : up B u v = eval2 B u v := rep_eval ..

lemma up_e (B : Form2 ℂ) (i j) : up B (e i) (e j) = B i j := rep_e ..

lemma down_eval (a : One) (v : Vd) : eval1 (down a) v = a v := by
  conv_rhs => rw [← sum_e v, map_sum]
  simp only [map_smul]
  rfl

lemma down_e (a : One) (i) : down a i = a (e i) := rfl

lemma down_eval_cast (a : One) (v : Vd) :
    eval1 (down a) (Complex.ofReal ∘ v) = a v := by
  simpa [eval1] using down_eval a v

lemma up_eval_cast (B : Form2 ℂ) (u v) :
    eval2 B (Complex.ofReal ∘ u) (Complex.ofReal ∘ v) = up B u v := by
  simp only [up_eval, eval2, Function.comp_apply, ← Complex.ofReal_mul, Complex.coe_smul]

lemma up_alt {B : Form2 ℂ} (h : Skew2 B) : Alt (up B) := by
  intro u v
  simp only [up_eval, eval2]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.2 j i, smul_neg, mul_comm]

lemma on_basis (v : Vd) {P : Vd → Prop} (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ r : ℝ, ∀ u, P u → P (r • u))
    (atom : ∀ i, P (e i)) :
    P v := by
  rw [← sum_e v]
  exact Finset.sum_induction _ P add zero (fun i _ => smul _ _ (atom i))

private lemma law_basis (T : Vd →L[ℝ] Second M Vd)
    (h : ∀ i j k, T (e i) (e j) (e k) =
      T (e j) (e i) (e k) - T (e k) (e i) (e j))
    (u v w) : T u v w = T v u w - T w u v := by
  induction u using on_basis
  · simp
  · rename_i a b h₁ h₂
    simp [h₁,h₂, add_sub_add_comm]
  · rename_i r a h₁
    simp [h₁, smul_sub]
  induction v using on_basis
  · simp
  · rename_i a b h₁ h₂
    simp [h₁,h₂, add_sub_add_comm]
  · rename_i r a h₁
    simp [h₁, smul_sub]
  induction w using on_basis
  · simp
  · rename_i a b h₁ h₂
    simp [h₁,h₂, add_sub_add_comm]
  · rename_i r a h₁
    simp [h₁, smul_sub]
  exact h ..

section
variable {B : Vd → Form2 ℂ}

lemma up_sm (h : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (fun x => up (B x)) :=
  up.contDiff.comp h

lemma d0_D {f : Vd → CM 5} (h : ContDiff ℝ ∞ f) (x i) :
    d0 f x i = Cal.D i f x :=
  Matrix.ext fun _ _ => D_elem h ..

lemma elem_sm (h : ContDiff ℝ ∞ B) (i j) :
    ContDiff ℝ ∞ (fun x => B x i j) :=
  (entryLinearMap ℝ (CM 5) i j).toContinuousLinearMap.contDiff.comp h

lemma d0_up (h : ContDiff ℝ ∞ B) (x i j k) :
    d0 (fun y => B y j k) x i =
      fderiv ℝ (fun y => up (B y)) x (e i) (e j) (e k) := by
  rw [d0_D (elem_sm h ..), Cal.D_real]
  rw [show (fun y => B y j k) = (fun y => up (B y) (e j) (e k)) from
    funext fun y => (up_e ..).symm]
  exact D_map (at2 (e j) (e k)) ((up_sm h).differentiable (by simp) x) _

lemma up_closed (h : ContDiff ℝ ∞ B) {x} (a : Law (fun y => up (B y)) x) :
    Closed B x := by
  intro i j k
  simp only [d0_up h]
  rw [a (e i), a.flip (e j) (e i)]
  abel

lemma up_law (h : ContDiff ℝ ∞ B) {x} (hx : x ∈ tube)
    (s : ∀ y ∈ tube, Skew2 (B y)) (c : Closed B x) :
    Law (fun y => up (B y)) x := by
  refine law_basis _ (fun i j k => ?_)
  rw [← d0_up h, ← d0_up h, ← d0_up h]
  have b : d0 (fun y => B y i k) x j = -d0 (fun y => B y k i) x j := by
    rw [d0_D (elem_sm h ..), d0_D (elem_sm h ..)]
    refine (D_congr hx (elem_sm h i k).contDiffAt ((elem_sm h k i).neg).contDiffAt
      (fun y hy => (s y hy).2 i k) j).trans ?_
    rw [Cal.D_real, Cal.D_real, fderiv_fun_neg]
    rfl
  rw [b, sub_eq_add_neg, ← neg_add, ← add_eq_zero_iff_eq_neg, ← add_assoc]
  exact c i j k

end

lemma d1_down {a : Vd → One} (h : ContDiff ℝ ∞ a) (x i j) :
    d1 (fun y => down (a y)) x i j = d a x (e i) (e j) := by
  have r (i j) : d0 (fun y => down (a y) j) x i = fderiv ℝ a x (e i) (e j) := by
    let L := ContinuousLinearMap.apply ℝ (CM 5) (e j)
    exact (d0_D (L.contDiff.comp h) x i).trans
      ((Cal.D_real ..).trans (D_map L (h.differentiable (by simp) x) _))
  exact congrArg₂ (· - ·) (r i j) (r j i)

/-! ## Rotations and translations -/

end Form

structure Motion where
  s : ℝ
  O : Mat 3 3
  orth : Oᵀ * O = 1

namespace Motion

variable (m : Motion)

def go (x : V 4) := Hyp.transform m.s m.O x

noncomputable def rot : V 4 →L[ℝ] V 4 :=
  (border m.O).mulVecLin.toContinuousLinearMap

lemma rot_eq (x) : m.rot x = border m.O *ᵥ x := rfl

lemma linear (x) : m.go x = m.rot x + tx m.s 0 := transform_linear ..

lemma sm : ContDiff ℝ ∞ m.go := by
  rw [show m.go = _ from funext m.linear]
  exact m.rot.contDiff.add contDiff_const

lemma D (x) : fderiv ℝ m.go x = m.rot := by
  rw [show m.go = _ from funext m.linear]
  exact (m.rot.hasFDerivAt.add_const _).fderiv

lemma add (x v) : m.go (x+v) = m.go x + m.rot v := by
  rw [linear, linear, map_add]; abel

lemma rot_tx (t v) : m.rot (tx t v) = tx t (m.O *ᵥ v) := by
  rw [rot_eq, ← transform_zero, Hyp.transform]
  change tx (t+0) (m.O *ᵥ sp (tx t v)) = _
  simp

lemma radius (x) : rad (sp (m.go x)) = rad (sp x) := by
  rw [go, sp_transform, rad, rad, ← vecMul_transpose, ← dotProduct_mulVec]
  rw [vecMul_transpose, mulVec_mulVec, m.orth, one_mulVec]

lemma mem (x) : m.go x ∈ tube ↔ x ∈ tube := by
  have e := congrArg (· ^ 2) (m.radius x)
  simp only [rad_sq] at e
  change sp _ ⬝ᵥ sp _ ≤ 1 ↔ _
  rw [e]; rfl

def shift (t : ℝ) : Motion := ⟨t,1,by simp⟩

lemma shift_go (s) : (shift s).go = τ s := funext fun _ => transform_one ..

lemma shift_zero (x) : (shift 0).go x = x := by rw [shift_go, τ_zero]

lemma shift_rot (s v) : (shift s).rot v = v := by
  rw [rot_eq, shift]; simp [Collar.border_one]

lemma jac_partner
    {f : V 4 → V 4} (h : ContDiff ℝ ∞ f) (e : f ∘ m.go = m.go ∘ f) (x v) :
    fderiv ℝ f (m.go x) (m.rot v) = m.rot (fderiv ℝ f x v) := by
  have a := congrArg (fun F => fderiv ℝ F x v) e
  rw [fderiv_comp _ (h.differentiable (by simp) _) (m.sm.differentiable (by simp) _),
    fderiv_comp _ (m.sm.differentiable (by simp) _) (h.differentiable (by simp) _), D, D] at a
  exact a

end Motion

namespace Form

attribute [local instance 1001] fastTop
attribute [local instance 1002] fastNorm fastNS

abbrev OneField := Vd → One
abbrev TwoField := Vd → Two

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

namespace Pairing

variable (l : Pairing M)

def Cov1 (m : Motion) (A B C : Vd → First M Vd) (x : Vd) : Prop :=
  ∀ u, l.Rel (A (m.go x) (m.rot u)) (B x u) (C x u)

def Cov2 (m : Motion) (A B C : Vd → Second M Vd) (x : Vd) : Prop :=
  ∀ u v, l.Rel (A (m.go x) (m.rot u) (m.rot v)) (B x u v) (C x u v)

variable {l}

lemma law_rel {A B C : Vd → Second M Vd}
    (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B) (c : ContDiff ℝ ∞ C)
    (r : ∀ x u v, l.Rel (A x u v) (B x u v) (C x u v))
    {x} (la : Law A x) (lb : Law B x) : Law C x := by
  have k (u v w) : l.Rel (fderiv ℝ A x u v w) (fderiv ℝ B x u v w) (fderiv ℝ C x u v w) := by
    let e := at2 (M := M) v w
    have eq : e ∘ C = (l.left.comp e) ∘ A + (l.right.comp e) ∘ B :=
      funext fun y => r y v w
    have hc := e.hasFDerivAt.comp x (c.differentiable (by simp) x).hasFDerivAt
    rw [eq] at hc
    have ha := (l.left.comp e).hasFDerivAt.comp x (a.differentiable (by simp) x).hasFDerivAt
    have hb := (l.right.comp e).hasFDerivAt.comp x (b.differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun (hc.unique (ha.add hb)) u
  intro u v w
  rw [k u v w, k v u w, k w u v, la u v w, lb u v w, map_sub, map_sub]
  exact (add_sub_add_comm ..).symm

lemma law_cov {A B C : Vd → Second M Vd} {m : Motion}
    (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B) (c : ContDiff ℝ ∞ C)
    (r : ∀ x, l.Cov2 m A B C x) {x}
    (alt : Alt (A (m.go x))) (la : Law A (m.go x)) (lb : Law B x) : Law C x :=
  law_rel (l := l) (pull_sm a m.sm) b c
    (fun y u v => by rw [pull_apply, m.D]; exact r y u v)
    (pull_law a.contDiffAt m.sm.contDiffAt alt la) lb

lemma cov2_basis {A B C : Vd → Second M Vd} {m : Motion} {x}
    (r : ∀ i j, l.Rel (A (m.go x) (m.rot (e i)) (m.rot (e j)))
      (B x (e i) (e j)) (C x (e i) (e j))) : l.Cov2 m A B C x := by
  intro u v
  induction u using on_basis
  · simp [Rel]
  · rename_i a b ha hb; simpa using ha.add hb
  · rename_i t a ha; simpa using ha.smul t
  induction v using on_basis
  · simp [Rel]
  · rename_i a b ha hb; simpa using ha.add hb
  · rename_i t a ha; simpa using ha.smul t
  exact r ..

lemma coat_cov [Hyp.API] [Hyp.RealAPI]
    {A B C : Vd → First M Vd} {m : Motion}
    (r : ∀ x ∈ tube, l.Cov1 m A B C x) (x) :
    l.Cov1 m (coat A) (coat B) (coat C) x := by
  intro u
  let U (u : Vd) := ContinuousLinearMap.apply ℝ M u
  let R := (l.left.comp (U (m.rot u))).toLinearMap
  let S := (l.right.comp (U u)).toLinearMap
  have h : EqOn ((U u).toLinearMap ∘ C)
      (R ∘ (A ∘ Hyp.transform m.s m.O) + S ∘ B) tube :=
    fun y hy => r y hy u
  have a := coat_congr h
  rw [coat_add, coat_map, coat_map R, coat_map S, coat_transform m.orth] at a
  exact congrFun a x

end Pairing

/-! ## Bounded families -/

abbrev StepSpace := flat 4 ×ᵐ line

variable {ι : Type} {n : ℕ}

lemma step_sm {f : ι → Vd × ℝ → M} (h : Nice StepSpace n f univ) (i) :
    ContDiff ℝ ∞ (f i) :=
  (cm_iff_contDiff StepSpace).mp (fun x => h.cmAt i x trivial)

private lemma intStep {f : ι → Vd → ℝ → M}
    (h : Nice StepSpace n (fun i => Function.uncurry (f i)) univ) :
    Good n (fun i x => ∫ s in (0:ℝ)..1, f i x s) :=
  (h.mono (subset_univ _)).intervalIntegral le_rfl

lemma along_good {A : ι → Path M Vd} (h : Nice StepSpace n A univ) :
    Good n (fun i => along (A i)) := by
  apply intStep
  exact h.clm theta

variable [FiniteDimensional ℝ M]

lemma nice_back {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {X : Mfd d}
    {A : ι → X → Second M Vd} (h : Nice X n A univ)
    {L : X → E →L[ℝ] Vd} (g : Cm X ∞ L) :
    Nice X n (fun i x => back (L x) (A i x)) univ :=
  ((g.jetBound nat_le_infty).prodMk h).postcomp back_sm

lemma pull_good {A : ι → Vd → Second M Vd} (h : Good n A)
    {f : Vd → Vd} (a : ContDiff ℝ ∞ f) :
    Good n (fun i => pull f (A i)) :=
  nice_back (h.pre a) (cm_flat_iff.mpr (a.fderiv_right (by simp)))

lemma pull_step {A : ι → Vd → Second M Vd} (h : Good n A)
    {f : Vd × ℝ → Vd} (a : ContDiff ℝ ∞ f) :
    Nice StepSpace n (fun i => pull f (A i)) univ :=
  nice_back (h.comp_cd ((cd_iff_contDiff StepSpace (flat 4)).mpr a) (mapsTo_univ ..))
    ((cm_iff_contDiff StepSpace).mpr (a.fderiv_right (by simp)))

end Form

end

/-!
# Compactly supported homotopy for the spacetime de Rham complex

Given a smooth closed two-form `A` supported in a spatial cylinder,
construct a homotopy consisting of its pullbacks by the spatial
dilations `y ↦ (y - s b)/(1-s)`, averaged over center `b` against a
smooth radial density supported in a smaller cylinder (Bogovskiĭ
trick). Change variables `b = y - (1-s)u` in the integral and
see the family is actually smooth through `s=1`, ending at zero.
Support stays in the cylinder by convexity. Thus get a spatially
compact primitive by integrating from `s=0` to `1`.

Also equivariance under motions, and local tame estimates.
-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open MeasureTheory

namespace Form

attribute [local instance 1001] fastTop
attribute [local instance 1002] fastNorm fastNS

namespace Spray
open SmoothBranching.Extensions

abbrev Y := V 3
abbrev P := Vd × ℝ

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-! ## Center weight, and integration rules -/

def bump (y : Y) := Real.smoothTransition (1 - 4 * rad y ^ 2)
def ρ (y : Y) := bump y / ∫ u, bump u

lemma bump_sm : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_sq_rad))

lemma ρ_sm : ContDiff ℝ ∞ ρ := bump_sm.div_const _

lemma bump_zero {y : Y} (h : 1/2 ≤ rad y) : bump y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma ρ_zero {y : Y} (h : 1/2 ≤ rad y) : ρ y = 0 := by
  rw [ρ, bump_zero h, zero_div]

lemma ρ_integral : ∫ y, ρ y = 1 := by
  have c : HasCompactSupport bump := .of_support_subset_isCompact
    (isCompact_rad_le (1/2)) fun _ hn => le_of_not_gt fun h => hn (bump_zero h.le)
  have p := integral_pos_of_integrable_nonneg_nonzero bump_sm.continuous
    (bump_sm.continuous.integrable_of_hasCompactSupport (μ := volume) c)
    (fun y => Real.smoothTransition.nonneg _)
    (show bump 0 ≠ 0 by simp [bump])
  unfold ρ
  rw [integral_div, div_self p.ne']

def disk := {y : Y | rad y ≤ 2}

lemma compact : IsCompact disk := isCompact_rad_le 2

lemma ρ_disk {y : Y} (h : y ∉ disk) : ρ y = 0 :=
  ρ_zero ((show 1/2 ≤ (2:ℝ) by norm_num).trans (le_of_not_ge h))

lemma rad_motion (m : Motion) (y) : rad (m.O *ᵥ y) = rad y := by
  simpa [Motion.go] using m.radius (tx 0 y)

lemma rotate (m : Motion) {f : Y → M} (hf : Continuous f) :
    ∫ y in disk, f (m.O *ᵥ y) = ∫ y in disk, f y := by
  let g (y) := m.O *ᵥ y
  have cg : Continuous g := m.O.mulVecLin.continuous_of_finiteDimensional
  have d : |m.O.det| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, sq, one_pow]
    simpa using congrArg Matrix.det m.orth
  have map : Measure.map g volume = volume := by
    have n : m.O.det ≠ 0 := abs_ne_zero.mp (by rw [d]; norm_num)
    refine (Real.map_matrix_volume_pi_eq_smul_volume_pi n).trans ?_
    simp [d]
  have pre : g ⁻¹' disk = disk := Set.ext fun y => by simp [g, disk, rad_motion]
  have a := setIntegral_map compact.measurableSet hf.aestronglyMeasurable
    (cg.measurable.aemeasurable (μ := volume))
  rw [pre, map] at a
  exact a.symm

lemma reparam (f : Y → M) (y : Y) {h : ℝ} (hp : 0 < h) :
    ∫ u, h ^ 3 • f (y - h • u) = ∫ b, f b := by
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [integral_smul, Measure.integral_comp_smul volume (fun z => f (y+z)) (-h),
    show Module.finrank ℝ Y = 3 by simp [Y, V], abs_inv, abs_pow, abs_neg, abs_of_pos hp,
    smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_smul, integral_add_left_eq_self]

/-! ## Dilation in the good variables -/

def h (p : P) := 1 - p.2

def center (p : P) (u : Y) := sp p.1 - h p • u

def tip (p : P) (u : Y) := tx (p.1 0) (sp p.1 + p.2 • u)

def dilate (b : Y) (p : P) :=
  tx (p.1 0) ((h p)⁻¹ • (sp p.1 - b) + b)

noncomputable def tim : P →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (.fst ..)

noncomputable def loc : P →L[ℝ] Y :=
  (spCLM 3).comp (.fst ..)

noncomputable def L (p : P) (u : Y) : P →L[ℝ] Vd :=
  (txCLE 3).toContinuousLinearMap.comp
    ((h p • tim).prod (loc + ContinuousLinearMap.smulRightL ℝ P Y (.snd ..) u))

lemma L_apply (p u v) : L p u v = tx (h p * v.1 0) (sp v.1 + v.2 • u) := rfl

lemma h_sm : ContDiff ℝ ∞ h := contDiff_const.sub contDiff_snd

lemma center_sm : ContDiff ℝ ∞ (Function.uncurry center) :=
  (loc.contDiff.comp contDiff_fst).sub ((h_sm.comp contDiff_fst).smul contDiff_snd)

lemma tip_sm : ContDiff ℝ ∞ (Function.uncurry tip) :=
  (tim.contDiff.comp contDiff_fst).tx
    ((loc.contDiff.comp contDiff_fst).add (contDiff_fst.snd.smul contDiff_snd))

lemma dilate_sm {p : P} (a : h p ≠ 0) (b : Y) :
    ContDiffAt ℝ ∞ (Function.uncurry dilate) (b,p) :=
  (tim.contDiff.comp contDiff_snd).contDiffAt.tx
    ((((h_sm.comp contDiff_snd).contDiffAt.inv (x := (b,p)) a).smul
      ((loc.contDiff.comp contDiff_snd).sub contDiff_fst).contDiffAt).add contDiffAt_fst)

section
variable {p : P}

lemma foot_tip (a : h p ≠ 0) (u) : dilate (center p u) p = tip p u := by
  rw [dilate, center, sub_sub_cancel, inv_smul_smul₀ a, tip]
  unfold h
  rw [sub_smul, one_smul]
  congr 1
  abel

lemma jac_dilate (a : h p ≠ 0) (b v) :
    fderiv ℝ (dilate b) p v =
      tx (v.1 0) ((h p)⁻¹ • sp v.1 +
        (-((h p)^2)⁻¹ * -v.2) • (sp p.1 - b)) := by
  have dh : HasFDerivAt h (-ContinuousLinearMap.snd ..) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub 1
  exact DFunLike.congr_fun ((txCLE 3).hasFDerivAt.comp p
    (tim.hasFDerivAt.prodMk ((((hasDerivAt_inv a).comp_hasFDerivAt p dh).smul
      (loc.hasFDerivAt.sub_const b)).add_const b))).fderiv v

lemma jac_tip (a : h p ≠ 0) (u v) :
    h p • fderiv ℝ (dilate (center p u)) p v = L p u v := by
  have k : h p * ((((h p)^2)⁻¹ * v.2) * h p) = v.2 := by field_simp
  rw [jac_dilate a, ← tx_smul, smul_add, smul_inv_smul₀ a, center, sub_sub_cancel,
    neg_mul_neg, smul_smul (_ * _) (h p), smul_smul, k, L_apply]

end

lemma L_sm : ContDiff ℝ ∞ (Function.uncurry L) := by
  have a : ContDiff ℝ ∞ (fun q : P × Y => h q.1 • tim) :=
    (h_sm.comp contDiff_fst).smul contDiff_const
  have b : ContDiff ℝ ∞ (fun q : P × Y =>
      loc + ContinuousLinearMap.smulRightL ℝ P Y (.snd ..) q.2) :=
    contDiff_const.add (ContinuousLinearMap.contDiff _ |>.comp contDiff_snd)
  exact (contDiff_const (c := (txCLE 3).toContinuousLinearMap)).clm_comp
    ((ContinuousLinearMap.prodL ℝ (𝕜 := ℝ) (E := P) (F := ℝ) (G := Y)).contDiff.comp (a.prodMk b))

/-! ## The averaged homotopy -/

section
variable (A : Vd → Second M Vd)

noncomputable def kernel (p : P) (u : Y) :=
  h p • ρ (center p u) • back (L p u) (A (tip p u))

noncomputable def path : Path M Vd :=
  fun p => ∫ u in disk, kernel A p u

noncomputable def raw (p : P) (b : Y) :=
  ρ b • pull (dilate b) A p

lemma standard {p : P} (a : h p ≠ 0) (u) :
    kernel A p u = (h p)^3 • raw A p (center p u) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp only [kernel, raw, _root_.smul_apply, pull_apply, back_apply]
  rw [← jac_tip a, ← jac_tip a, map_smul, map_smul, _root_.smul_apply, foot_tip a]
  simp only [smul_smul]
  congr 1
  ring

def Tight : Prop := ∀ x, 4/5 < rad (sp x) → A x = 0

variable {A}

lemma kernel_ne (k : Tight A) {p u} (hn : kernel A p u ≠ 0) :
    rad (sp (tip p u)) ≤ 4/5 ∧ rad (center p u) ≤ 1/2 := by
  constructor
  · refine le_of_not_gt fun h => hn ?_
    rw [kernel, k _ h]
    simp [back]
  · refine le_of_not_gt fun h => hn ?_
    rw [kernel, ρ_zero h.le, zero_smul, smul_zero]

lemma path_eq (k : Tight A) {p} (a : 0 < h p) :
    path A p = ∫ b in disk, raw A p b := by
  have short (u : Y) (hu : u ∉ disk) : kernel A p u = 0 := by
    by_contra n
    obtain ⟨r,s⟩ := kernel_ne k n
    have e : sp (tip p u) - center p u = u := by
      rw [tip, sp_tx, center, h, sub_smul, one_smul]; abel
    exact hu (show rad u ≤ 2 by
      rw [← e]
      exact (rad_sub_le ..).trans ((add_le_add r s).trans (by norm_num)))
  have far (b : Y) (hb : b ∉ disk) : raw A p b = 0 := by rw [raw, ρ_disk hb, zero_smul]
  rw [path, setIntegral_eq_integral_of_forall_compl_eq_zero short,
    setIntegral_eq_integral_of_forall_compl_eq_zero far]
  simp only [standard A a.ne']
  exact reparam (raw A p) (sp p.1) a

lemma path_zero (k : Tight A) {p : P} (hs : p.2 ∈ Icc 0 1) (hx : 4/5 < rad (sp p.1)) :
    path A p = 0 := by
  have hp : 0 ≤ h p := sub_nonneg.mpr hs.2
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u _
  by_contra n
  obtain ⟨r,s⟩ := kernel_ne k n
  have e : h p • sp (tip p u) + p.2 • center p u = sp p.1 := by
    rw [tip, sp_tx, center, h]
    module
  apply hx.not_ge
  rw [← e]
  apply (rad_add_le ..).trans
  rw [rad_smul, rad_smul, abs_of_nonneg hp, abs_of_nonneg hs.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left r hp)
    (mul_le_mul_of_nonneg_left (s.trans (show (1:ℝ)/2 ≤ 4/5 by norm_num)) hs.1)).trans ?_
  rw [h]
  exact le_of_eq (by ring)

lemma raw_sm (a : ContDiff ℝ ∞ A) {p} (s : h p ≠ 0) (b) :
    ContDiffAt ℝ ∞ (Function.uncurry (raw A)) (p,b) :=
  (ρ_sm.comp contDiff_snd).contDiffAt.smul
    ((back_sm (F := P) (E := Vd) (M := M)).contDiffAt.comp
      (f := fun q : P × Y => (fderiv ℝ (dilate q.2) q.1, A (dilate q.2 q.1))) (p,b)
      ((((dilate_sm s b).comp ((p,b),p)
          (contDiffAt_fst.snd.prodMk contDiffAt_snd)).fderiv
          (f := fun q : P × Y => dilate q.2) contDiffAt_fst (by simp)).prodMk
        (a.contDiffAt.comp (p,b)
          ((dilate_sm s b).comp (p,b) (contDiffAt_snd.prodMk contDiffAt_fst)))))

lemma begin_eval [CompleteSpace M] (k : Tight A) (a : ContDiff ℝ ∞ A) (x v w) :
    path A (x,0) (v,0) (w,0) = A x v w := by
  have s : 0 < h (x,0) := by simp [h]
  have i : IntegrableOn (raw A (x,0)) disk :=
    ContinuousOn.integrableOn_compact compact fun b _ =>
      (((raw_sm a s.ne' b).comp b (contDiffAt_const.prodMk contDiffAt_id)).continuousAt).continuousWithinAt
  rw [path_eq k s]
  refine ((at2 (M := M) (E := P) (v,0) (w,0)).integral_comp_comm i).symm.trans ?_
  change ∫ b in disk, raw A (x,0) b (v,0) (w,0) = _
  simp only [raw, _root_.smul_apply, pull_apply, jac_dilate s.ne']
  simp [dilate, h]
  rw [integral_smul_const, setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => ρ_disk),
    ρ_integral, one_smul]

lemma finish (A : Vd → Second M Vd) (x) : path A (x,1) = 0 := by
  simp [path, kernel, h]

end

variable [FiniteDimensional ℝ M]

noncomputable def primitive (A : Vd → Second M Vd) := along (path A)

/-! ## Regularity and closedness -/

abbrev Wide := StepSpace ×ᵐ flat 3

section
variable {ι : Type} {n : ℕ}

lemma nice_kernel {A : ι → Vd → Second M Vd} (a : Good n A) :
    Nice Wide n (fun i => Function.uncurry (kernel (A i))) univ :=
  (((cm_iff_contDiff Wide).mpr (h_sm.comp contDiff_fst)).jetBound nat_le_infty).smul
    ((((cm_iff_contDiff Wide).mpr (ρ_sm.comp center_sm)).jetBound nat_le_infty).smul
      (nice_back
        (a.comp_cd ((cd_iff_contDiff Wide _).mpr tip_sm) (mapsTo_univ ..))
        ((cm_iff_contDiff Wide).mpr L_sm)))

lemma nice_path {A : ι → Vd → Second M Vd} (a : Good n A) :
    Nice StepSpace n (fun i => path (A i)) univ :=
  ((nice_kernel a).mono (subset_univ _)).setIntegral le_rfl compact

lemma good {A : ι → Vd → Second M Vd} (a : Good n A) :
    Good n (fun i => primitive (A i)) :=
  along_good (nice_path a)

end

section
variable {A : Vd → Second M Vd}

lemma path_sm (a : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (path A) :=
  step_sm (nice_path (Good.one a 0)) ()

lemma early_law (k : Tight A) (a : ContDiff ℝ ∞ A)
    (alt : ∀ x, Alt (A x)) (law : ∀ x, Law A x)
    {p} (s : 0 < h p) :
    Law (path A) p := by
  have e : path A =ᶠ[nhds p] fun q => ∫ b in disk, raw A q b :=
    (h_sm.continuous.continuousAt.eventually (lt_mem_nhds s)).mono fun _ => path_eq k
  unfold Law
  rw [e.fderiv_eq]
  refine int_law compact (fun b _ => raw_sm a s.ne' b) (fun b _ => ?_)
  have sm : ContDiffAt ℝ ∞ (dilate b) p :=
    (dilate_sm s.ne' b).comp p (contDiffAt_const.prodMk contDiffAt_id)
  exact (pull_law a.contDiffAt sm (alt _) (law _)).scale
    ((pull_smAt a.contDiffAt sm).differentiableAt (by simp)) (ρ b)

lemma exterior (k : Tight A) (a : ContDiff ℝ ∞ A)
    (alt : ∀ x, Alt (A x)) (law : ∀ x, Law A x)
    (x v w) : d (primitive A) x v w = A x v w := by
  rw [primitive, d_along (path_sm a), begin_eval k a, finish]
  · simp
  · intro s hs
    refine law_closure (path_sm a) (S := univ ×ˢ Iio 1)
      (fun _ h => early_law k a alt law (sub_pos.mpr h.2)) ?_
    rw [closure_prod_eq, closure_univ, closure_Iio]
    exact ⟨trivial,hs.2⟩

omit [FiniteDimensional ℝ M] in
lemma zero (k : Tight A) {x} (hx : 4/5 < rad (sp x)) :
    primitive A x = 0 := by
  rw [primitive, along, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  rw [path_zero k (Ioc_subset_Icc_self hs) hx, map_zero]

/-! ## Covariance -/

lemma kernel_cts (a : ContDiff ℝ ∞ A) (p : P) : Continuous (kernel A p) := by
  have g := nice_kernel (Good.one a 0)
  have d : ContDiff ℝ ∞ (Function.uncurry (kernel A)) :=
    (cm_iff_contDiff Wide).mp (fun q => g.cmAt () q trivial)
  exact d.continuous.comp (continuous_const.prodMk continuous_id')

lemma path_eval (a : ContDiff ℝ ∞ A) (p v w) :
    path A p v w = ∫ u in disk, kernel A p u v w :=
  ((at2 v w).integral_comp_comm
    ((kernel_cts a p).continuousOn.integrableOn_compact compact)).symm

end

lemma center_motion (m : Motion) (x s u) :
    center (m.go x,s) (m.O *ᵥ u) = m.O *ᵥ center (x,s) u := by
  simp [center, Motion.go, h, mulVec_sub, mulVec_smul]

lemma tip_motion (m : Motion) (x s u) :
    tip (m.go x,s) (m.O *ᵥ u) = m.go (tip (x,s) u) := by
  unfold tip Motion.go
  simp only [time_transform, sp_transform]
  change _ = tx (x 0 + m.s) (m.O *ᵥ sp (tx (x 0) (sp x + s • u)))
  rw [sp_tx, mulVec_add, mulVec_smul]

lemma L_motion (m : Motion) (x s u v t) :
    L (m.go x,s) (m.O *ᵥ u) (m.rot v,t) = m.rot (L (x,s) u (v,t)) := by
  rw [L_apply, L_apply, Motion.rot_tx, Motion.rot_eq, ← transform_zero]
  simp [h, mulVec_add, mulVec_smul]

lemma covariant {A B C : Vd → Second M Vd} {l : Pairing M} {m : Motion}
    (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B) (c : ContDiff ℝ ∞ C)
    (r : ∀ x, l.Cov2 m A B C x) (x) :
    l.Cov1 m (primitive A) (primitive B) (primitive C) x := by
  intro v
  refine Pairing.Rel.along (path_sm a).continuous (path_sm b).continuous (path_sm c).continuous
    (fun s _ => ?_)
  have ca : Continuous (fun u => kernel A (m.go x,s) u (0,1) (m.rot v,0)) :=
    (at2 _ _).continuous.comp (kernel_cts a _)
  have cb : Continuous (fun u => kernel B (x,s) u (0,1) (v,0)) :=
    (at2 _ _).continuous.comp (kernel_cts b _)
  rw [path_eval a, path_eval b, path_eval c, ← rotate m ca]
  refine Pairing.Rel.integral
    ((ca.comp m.O.mulVecLin.continuous_of_finiteDimensional).continuousOn.integrableOn_compact compact)
    (cb.continuousOn.integrableOn_compact compact) (Eventually.of_forall fun u => ?_)
  simp only [kernel, _root_.smul_apply, back_apply, center_motion, tip_motion,
    L_motion, ρ, bump, rad_motion]
  have e := L_motion m x s u 0 1
  rw [map_zero] at e
  rw [e]
  exact ((r _ _ _).smul _).smul _

end Spray
end Form
end

/-!
# Primitive of a relative two-form in radial gauge

For a smooth closed two-form on the tube with vanishing boundary
restriction, first retract a collar, then take a compactly supported
primitive of the remainder. Thus get a primitive vanishing at the
wall and in radial gauge near the wall.

The operator has no derivative loss and commutes with motions.
These properties hold even without the closure and trace conditions.
-/

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open WCart

sb_fix_matrix

namespace Form

attribute [local instance 1001] fastTop
attribute [local instance 1002] fastNorm fastNS

namespace Collapse

/-! ## Collar retraction -/

def r (x : Vd) := rad (sp x)

lemma nn (x) : 0 ≤ r x := rad_nonneg _

lemma r2_sm : ContDiff ℝ ∞ (fun x => r x ^ 2) := contDiff_sq_rad.comp contDiff_sp

lemma tube_mem (x) : x ∈ tube ↔ r x ≤ 1 := by
  rw [← sq_le_sq₀ (nn x) zero_le_one, r, rad_sq, one_pow]
  rfl

def mass (x) := r x ^ 2 + Real.smoothTransition (1 - 2 * r x ^ 2)

def scale (x) := (√(mass x))⁻¹

lemma pos (x) : 0 < mass x := by
  rcases (nn x).eq_or_lt with h|h
  · simp [mass, ← h]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (Real.smoothTransition.nonneg _)

lemma scale_pos (x) : 0 < scale x := inv_pos.mpr (Real.sqrt_pos.mpr (pos x))

lemma scale_sm : ContDiff ℝ ∞ scale := by
  have g : ContDiff ℝ ∞ mass :=
    r2_sm.add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul r2_sm)))
  exact (g.sqrt fun x => (pos x).ne').inv fun x => (Real.sqrt_pos.mpr (pos x)).ne'

lemma scale_bound (x) : scale x * r x ≤ 1 := by
  rw [scale, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (pos x)), mul_one]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))

lemma scale_high {x} (h : 4/5 < r x) : scale x * r x = 1 := by
  rw [scale, mass, Real.smoothTransition.zero_of_nonpos (by nlinarith), add_zero,
    Real.sqrt_sq (nn x), inv_mul_cancel₀ (by linarith : r x ≠ 0)]

noncomputable def air : Vd →L[ℝ] Vd :=
  (txCLE 3).toContinuousLinearMap.comp ((0 : Vd →L[ℝ] ℝ).prod (spCLM 3))

lemma air_eq (x) : air x = tx 0 (sp x) := rfl

def delta (x) := (scale x - 1) • air x

def flow (s : ℝ) (x : Vd) := x + s • delta x

def path (p : Vd × ℝ) := flow p.2 p.1

lemma delta_sm : ContDiff ℝ ∞ delta := (scale_sm.sub contDiff_const).smul air.contDiff

lemma flow_sm (s) : ContDiff ℝ ∞ (flow s) := contDiff_id.add ((contDiff_const (c := s)).smul delta_sm)

lemma path_sm : ContDiff ℝ ∞ path :=
  contDiff_fst.add (contDiff_snd.smul (delta_sm.comp contDiff_fst))

lemma flow_zero : flow 0 = id := funext fun x => by simp [flow]

lemma end_r (x) : r (flow 1 x) = scale x * r x := by
  rw [flow, delta, one_smul, air_eq, r, sp_add, sp_smul, sp_tx, sub_smul, one_smul,
    add_sub_cancel, rad_smul, abs_of_pos (scale_pos x)]
  rfl

lemma end_mem (x) : flow 1 x ∈ tube := by
  rw [tube_mem, end_r]
  exact scale_bound x

lemma end_high {x} (h : 4/5 < r x) : r (flow 1 x) = 1 := (end_r x).trans (scale_high h)

lemma flow_mem {x s} (hx : x ∈ tube) (hs : s ∈ Icc (0:ℝ) 1) :
    flow s x ∈ tube := by
  have e : flow s x = (1-s) • x + s • flow 1 x := by unfold flow; module
  rw [tube_mem, e, r, sp_add, sp_smul, sp_smul]
  have n : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  apply (rad_add_le ..).trans
  rw [rad_smul, rad_smul, abs_of_nonneg hs.1, abs_of_nonneg n]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left ((tube_mem _).mp hx) n)
    (mul_le_mul_of_nonneg_left ((tube_mem _).mp (end_mem x)) hs.1)).trans_eq (by ring)

lemma wall {x} (hx : r x = 1) : delta x = 0 := by
  have h := scale_high (show 4/5 < r x by rw [hx]; norm_num)
  rw [hx, mul_one] at h
  rw [delta, h, sub_self, zero_smul]

lemma delta_motion (m : Motion) (x) : delta (m.go x) = m.rot (delta x) := by
  simp only [delta, scale, mass, r, Motion.radius, map_smul, air_eq,
    Motion.rot_tx]
  rw [Motion.go, sp_transform]

lemma motion (m : Motion) (s x) : flow s (m.go x) = m.go (flow s x) := by
  rw [flow, flow, delta_motion, m.add, map_smul]

lemma D_motion (m : Motion) (s x v) :
    fderiv ℝ (flow s) (m.go x) (m.rot v) = m.rot (fderiv ℝ (flow s) x v) :=
  m.jac_partner (flow_sm s) (funext (motion m s)) x v

lemma time_D (x s) : fderiv ℝ path (x,s) (0,1) = delta x := by
  have g := (path_sm.differentiable (by simp) (x,s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  exact (g.unique (((hasDerivAt_id s).smul_const (delta x)).const_add x)).trans (one_smul ℝ _)

lemma space_D (x s v) : fderiv ℝ path (x,s) (v,0) = fderiv ℝ (flow s) x v :=
  (DFunLike.congr_fun ((path_sm.differentiable (by simp) (x,s)).hasFDerivAt.comp (f := fun y => (y,s)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))).fderiv v).symm

lemma along_air (s x) : ∃ c : ℝ, fderiv ℝ (flow s) x (air x) = c • air x := by
  have g := (((scale_sm.differentiable (by simp) x).hasFDerivAt.sub_const 1).smul air.hasFDerivAt)
  have k : fderiv ℝ (flow s) x (air x) =
      air x + s • ((scale x - 1) • air (air x) + fderiv ℝ scale x (air x) • air x) :=
    DFunLike.congr_fun ((hasFDerivAt_id x).add (g.const_smul s)).fderiv _
  refine ⟨1 + s * ((scale x - 1) + fderiv ℝ scale x (air x)), ?_⟩
  rw [k, show air (air x) = air x by simp [air_eq], ← add_smul, ← mul_smul, add_smul 1, one_smul]

lemma tangent {x} (hx : 4/5 < r x) (v) :
    sp (flow 1 x) ⬝ᵥ sp (fderiv ℝ (flow 1) x v) = 0 := by
  have c : Continuous r := continuous_rad.comp continuous_sp
  have h : (fun y => r (flow 1 y) ^ 2) =ᶠ[nhds x] fun _ => 1 :=
    (c.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => by simp [end_high hy]
  have g := (contDiff_sq_rad (k := ∞) |>.differentiable (by simp) (sp (flow 1 x))).hasFDerivAt.comp x
    ((spCLM 3).hasFDerivAt.comp x (((flow_sm 1).differentiable (by simp) x).hasFDerivAt))
  apply (mul_eq_zero_iff_left two_ne_zero).mp
  rw [← fderiv_sq_rad]
  exact DFunLike.congr_fun (g.unique ((hasFDerivAt_const 1 x).congr_of_eventuallyEq h)) v

end Collapse

open Collapse

/-! ## Construction of the primitive -/

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

structure Relative (A : Vd → Second M Vd) : Prop where
  sm : ContDiff ℝ ∞ A
  alt : ∀ x ∈ tube, Alt (A x)
  law : ∀ x ∈ tube, Law A x
  wall : ∀ x, r x = 1 → ∀ u v, sp x ⬝ᵥ sp u = 0 → sp x ⬝ᵥ sp v = 0 → A x u v = 0

section
variable (A : Vd → Second M Vd)

noncomputable def core := pull (flow 1) A

noncomputable def brim := along (pull path A)

noncomputable def raw := brim A + Spray.primitive (core A)

noncomputable def primitive := coat (raw A)

lemma edge_eval (x s u) : pull path A (x,s) (0,1) (u,0) =
    A (flow s x) (delta x) (fderiv ℝ (flow s) x u) := by
  rw [pull_apply, time_D, space_D]
  rfl

end

lemma core_sm {A : Vd → Second M Vd} (a : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (core A) :=
  pull_sm a (flow_sm 1)

variable [FiniteDimensional ℝ M]

section
variable {ι : Type} {n : ℕ} {A : ι → Vd → Second M Vd}

lemma brim_good (a : Good n A) : Good n (fun i => brim (A i)) :=
  along_good (pull_step a path_sm)

lemma raw_good (a : Good n A) : Good n (fun i => raw (A i)) :=
  (brim_good a).add (Spray.good (pull_good a (flow_sm 1)))

lemma primitive_good [HalfTheory] [Hyp.RealAPI] (a : Good n A) :
    Good n (fun i => primitive (A i)) :=
  coat_good (raw_good a)

end

variable {A : Vd → Second M Vd}

lemma primitive_sm [HalfTheory] [Hyp.RealAPI] (a : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (primitive A) :=
  (primitive_good (Good.one a 0)).sm ()

lemma covariant [Hyp.API] [Hyp.RealAPI]
    {B C : Vd → Second M Vd} {l : Pairing M} {m : Motion}
    (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B) (c : ContDiff ℝ ∞ C)
    (h : ∀ x ∈ tube, l.Cov2 m A B C x) (x) :
    l.Cov1 m (primitive A) (primitive B) (primitive C) x := by
  apply Pairing.coat_cov
  intro y hy v
  have e (z) : l.Cov2 m (core A) (core B) (core C) z := by
    intro u w
    simp only [core, pull_apply, motion, D_motion]
    exact h _ (end_mem z) _ _
  simp only [raw, Pi.add_apply, _root_.add_apply]
  refine Pairing.Rel.add ?_ (Spray.covariant (core_sm a) (core_sm b) (core_sm c) e y v)
  refine Pairing.Rel.along (pull_sm a path_sm).continuous (pull_sm b path_sm).continuous
    (pull_sm c path_sm).continuous (fun s hs => ?_)
  simp only [edge_eval, motion, delta_motion, D_motion]
  exact h _ (flow_mem hy hs) _ _

/-! ## Primitive properties -/

namespace Relative

variable (a : Relative A)

include a

omit [FiniteDimensional ℝ M] in
lemma tight : Spray.Tight (core A) := by
  intro x hx
  exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    a.wall _ (end_high hx) _ _ (tangent hx u) (tangent hx v)

variable [Hyp.RealAPI]

lemma zero {x} (hx : r x = 1) : primitive A x = 0 := by
  have t := (tube_mem x).mpr hx.le
  rw [primitive, coat_eq _ t, raw, Pi.add_apply, Spray.zero a.tight
    (show 4/5 < r x by rw [hx]; norm_num), add_zero]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [brim, along_eval (pull_sm a.sm path_sm).continuous, edge_eval, Collapse.wall hx]

lemma radial {x} (t : x ∈ tube) (hx : 4/5 < r x) :
    primitive A x (air x) = 0 := by
  rw [primitive, coat_eq _ t, raw, Pi.add_apply, Spray.zero a.tight hx, add_zero,
    brim, along_eval (pull_sm a.sm path_sm).continuous]
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have h : s ∈ Icc (0:ℝ) 1 := by
    exact Ioc_subset_Icc_self hs
  obtain ⟨c,hc⟩ := along_air s x
  rw [edge_eval, hc, delta]
  simp [(a.alt _ (flow_mem t h)).diag]

lemma exterior [HalfTheory] {x} (t : x ∈ tube) (v w) :
    d (primitive A) x v w = A x v w := by
  have b : ContDiff ℝ ∞ (brim A) := (brim_good (Good.one a.sm 0)).sm ()
  have c : ContDiff ℝ ∞ (Spray.primitive (core A)) :=
    (Spray.good (Good.one (core_sm a.sm) 0)).sm ()
  have eq : EqOn (primitive A) (brim A + Spray.primitive (core A)) tube := coat_eq _
  have bc : ContDiff ℝ ∞ (brim A + Spray.primitive (core A)) := b.add c
  have u := tube_uniqueDiffOn x t
  rw [d, ← fderivWithin_eq_fderiv u ((primitive_sm a.sm).differentiable (by simp) x),
    fderivWithin_congr eq (eq t), fderivWithin_eq_fderiv u (bc.differentiable (by simp) x),
    fderiv_add (b.differentiable (by simp) x) (c.differentiable (by simp) x), map_add]
  have k := Spray.exterior a.tight (core_sm a.sm)
    (fun y p q => a.alt _ (end_mem y) _ _)
    (fun y => pull_law a.sm.contDiffAt (flow_sm 1).contDiffAt
      (a.alt _ (end_mem y)) (a.law _ (end_mem y))) x v w
  have j := d_along (pull_sm a.sm path_sm) (x := x)
    (fun s hs => pull_law a.sm.contDiffAt path_sm.contDiffAt
      (a.alt _ (flow_mem t hs)) (a.law _ (flow_mem t hs))) v w
  refine (congrArg₂ (· + ·) j k).trans ?_
  simp only [pull_apply, space_D, core]
  simp [path, flow_zero]

end Relative

/-! ## The primitive in coordinates -/

abbrev FluxField := Vd → Form2 ℂ

noncomputable def socket (A : FluxField) : Vd → Form1 ℂ :=
  down ∘ primitive (up ∘ A)

lemma socket_good [HalfTheory] [Hyp.RealAPI] {ι : Type} {n : ℕ} {A : ι → FluxField}
    (a : Good n A) : Good n (fun i => socket (A i)) :=
  (primitive_good (a.clm up)).clm down

structure Sealed (A : FluxField) : Prop where
  sm : ContDiff ℝ ∞ A
  skew : ∀ x ∈ tube, Skew2 (A x)
  closed : ∀ x ∈ tube, Closed A x
  trace : ∀ x, r x = 1 → TraceZero (sp x) (A x)

section
variable [Hyp.RealAPI] {A : FluxField}

lemma socket_sm [HalfTheory] (a : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (socket A) :=
  (socket_good (Good.one a 0)).sm ()

lemma socket_far {x} (hx : z x < -(1/8)) : socket A x = 0 := by
  rw [socket, Function.comp_apply, primitive, coat_far _ hx, map_zero]

lemma socket_cov [Hyp.API]
    {B C : FluxField} {l : Pairing (CM 5)} {m : Motion}
    (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B) (c : ContDiff ℝ ∞ C)
    (h : ∀ x ∈ tube, l.Cov2 m (up ∘ A) (up ∘ B) (up ∘ C) x)
    (x i) :
    l.Rel (eval1 (socket A (m.go x)) (m.rot (e i))) (socket B x i) (socket C x i) := by
  rw [socket, Function.comp_apply, down_eval]
  exact covariant (up_sm a) (up_sm b) (up_sm c) h x (e i)

lemma socket_same [Hyp.API] (a : ContDiff ℝ ∞ A) (L : CM 5 →L[ℝ] CM 5)
    (h : ∀ x ∈ tube, ∀ i j, A x i j = L (A x i j))
    (x i) : socket A x i = L (socket A x i) := by
  have r := socket_cov (m := Motion.shift 0) (l := ⟨0,L⟩) a a a
    (fun y hy => Pairing.cov2_basis (fun i j => by simpa [Pairing.Rel, up_e] using h y hy i j)) x i
  simpa [Pairing.Rel] using r

namespace Sealed

variable (a : Sealed A)
include a

omit [Hyp.RealAPI] in
lemma relative : Relative (up ∘ A) where
  sm := up_sm a.sm
  alt x hx := up_alt (a.skew x hx)
  law x hx := up_law a.sm hx a.skew (a.closed x hx)
  wall x hx u v hu hv := (up_eval ..).trans (a.trace x hx u v hu hv)

lemma vanishes {x} (hx : r x = 1) : socket A x = 0 := by
  rw [socket, Function.comp_apply, a.relative.zero hx, map_zero]

lemma radial {x} (t : x ∈ tube) (hx : 4/5 < r x) : WCart.Radial (socket A) x :=
  (down_eval ..).trans (a.relative.radial t hx)

lemma exterior [HalfTheory] {x} (t : x ∈ tube) : d1 (socket A) x = A x :=
  Matrix.ext fun i j =>
    (d1_down (primitive_sm a.relative.sm) ..).trans
      ((a.relative.exterior t (e i) (e j)).trans (up_e ..))

lemma anti [Hyp.API] (x) : Skew1 (socket A x) := by
  intro i
  let L : CM 5 →L[ℝ] CM 5 :=
    -(transposeLinearEquiv (Fin 5) (Fin 5) ℝ ℂ).toLinearMap.toContinuousLinearMap
  have k {x y : CM 5} (h : x = -y) : y = -x := by rw [h, neg_neg]
  exact k (socket_same a.sm L (fun y hy i j =>
    k ((a.skew y hy).1 i j)) x i)

end Sealed

end

end Form

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response

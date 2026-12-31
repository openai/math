module

public import OAI.AlgebraicGeometry.Langlands.ExteriorWordBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Standard Hermitian structure on the exterior algebra.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
variable {n : ℕ}

def reprL2 : Blade n ≃ₗ[ℂ] EuclideanSpace ℂ (Word n) :=
  (basis n).equivFun.trans (WithLp.linearEquiv ..).symm

lemma reprL2_apply (a : Blade n) (w) : reprL2 a w = coeff w a := rfl

-- Via an inner-product core, stopping unfolding of metric data at
-- the core rather than pulling in a large norm construction.
@[no_expose, instance_reducible] def innerCore (n : ℕ) : InnerProductSpace.Core ℂ (Blade n) where
  inner a b := inner ℂ (reprL2 a) (reprL2 b)
  conj_inner_symm _ _ := inner_conj_symm ..
  re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]
  definite _ h := reprL2.injective (by rw [inner_self_eq_zero.mp h, map_zero])

instance : NormedAddCommGroup (Blade n) :=
  (innerCore n).toNormedAddCommGroup

instance : InnerProductSpace ℂ (Blade n) :=
  .ofCore (innerCore n).toCore

lemma inner_eq (a b : Blade n) :
    inner ℂ a b = ∑ w, inner ℂ (coeff w a) (coeff w b) :=
  PiLp.inner_apply (𝕜 := ℂ) (reprL2 a) (reprL2 b)

lemma inner_word (w : Word n) (a) :
    inner ℂ (word w) a = coeff w a := by
  simp [inner_eq, coeff_word, apply_ite]

instance : FiniteDimensional ℝ (Blade n) := Module.Finite.trans ℂ _
instance : CompleteSpace (Blade n) := FiniteDimensional.complete ℂ _

def mulL : Blade n →L[ℝ] Blade n →L[ℝ] Blade n :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Blade n))).toContinuousLinearMap

lemma mulL_apply (a b : Blade n) : mulL a b = a * b := rfl

instance : ContinuousMul (Blade n) where
  continuous_mul := mulL.continuous₂

def ccLin : Blade n →ₗ[ℝ] Blade n where
  __ := cc.toAddMonoidHom
  map_smul' r a := by
    change cc (r • a) = r • cc a
    rw [← Complex.coe_smul, cc_smul, Complex.conj_ofReal, Complex.coe_smul]

lemma ccLin_apply (a : Blade n) : ccLin a = cc a := rfl

end Blade

/-! ### A few smoothness helpers -/

open scoped ContDiff
variable {D E F : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {r : WithTop ℕ∞} {x : D} {f : D → E}

lemma cdLin (L : E →ₗ[ℝ] F) (h : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun y => L (f y)) x :=
  L.toContinuousLinearMap.contDiff.contDiffAt.comp _ h

lemma cdLinC [Module ℂ E] [Module ℂ F] [IsScalarTower ℝ ℂ E]
    [IsScalarTower ℝ ℂ F] (L : E →ₗ[ℂ] F) (h : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun y => L (f y)) x :=
  cdLin (L.restrictScalars ℝ) h

lemma cdFamily (L : D → E →ₗ[ℝ] F)
    (hL : ∀ v, ContDiffAt ℝ r (fun y => L y v) x)
    (hf : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun y => L y (f y)) x := by
  let b := Module.finBasis ℝ E
  have eqn : (fun y => L y (f y)) =
      (fun y => ∑ i, b.repr (f y) i • L y (b i)) := by
    funext y
    conv_lhs => rw [← b.sum_repr (f y), map_sum]
    simp only [map_smul]
  rw [eqn]
  refine ContDiffAt.sum ?_
  intro i _
  exact (cdLin (b.coord i) hf).smul (hL (b i))

lemma cdFamilyC [Module ℂ E] [Module ℂ F] [IsScalarTower ℝ ℂ E]
    [IsScalarTower ℝ ℂ F] (L : D → E →ₗ[ℂ] F)
    (hL : ∀ v, ContDiffAt ℝ r (fun y => L y v) x)
    (hf : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun y => L y (f y)) x :=
  cdFamily (fun y => (L y).restrictScalars ℝ) hL hf

namespace Blade
variable {n m : ℕ}

lemma cdMul {a b : D → Blade n}
    (ha : ContDiffAt ℝ r a x) (hb : ContDiffAt ℝ r b x) :
    ContDiffAt ℝ r (fun y => a y * b y) x :=
  (mulL.contDiff.contDiffAt.comp _ ha).clm_apply hb

lemma cdAlong (L : D → Cot n →ₗ[ℂ] Cot m)
    (h : ∀ f, ContDiffAt ℝ r (fun y => L y f) x) {a : D → Blade n}
    (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun y => along (L y) (a y)) x := by
  refine cdFamilyC (fun y => (along (L y)).toLinearMap) (fun b => ?_) ha
  change ContDiffAt ℝ r (fun y => along (L y) b) x
  induction b using induction with
  | one =>
    simp only [map_one]
    exact contDiffAt_const
  | add _ _ ih jh =>
    simp only [map_add]
    exact ih.add jh
  | smul c _ ih =>
    simp only [map_smul]
    exact (contDiffAt_const (c := c)).smul ih
  | cov f _ ih =>
    simp only [map_mul, along_cov]
    exact cdMul (cdLinC cov (h f)) ih

lemma cdPull {L : D → V m →L[ℝ] V n} (h : ContDiffAt ℝ r L x)
    {a : D → Blade n} (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun y => pull (L y) (a y)) x := by
  unfold pull
  refine cdAlong _ (fun f => ?_) ha
  exact (contDiffAt_const (c := f)).clm_comp h

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti

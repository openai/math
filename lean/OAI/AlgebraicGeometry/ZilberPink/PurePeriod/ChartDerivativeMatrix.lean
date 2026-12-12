module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeOps
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol

/-!
# Matrix derivatives
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
variable [Plots X]
variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    {e : X → Matrix m n ℂ} {f : X → Matrix n k ℂ} {v : X → n → ℂ}

def colCLM (m : Type) [Fintype m] (j : n) : Matrix m n ℂ →L[ℂ] (m → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun e := e.col j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

lemma chart_col (hz : HolIsoAt z x) (he : HolAt e x) (a) (j) :
    chartDeriv z (fun y => (e y).col j) x a = (chartDeriv z e x a).col j :=
  chart_clm hz he (colCLM m j) a

lemma chart_entry (hz : HolIsoAt z x) (he : HolAt e x) (a) (i j) :
    chartDeriv z (fun y => e y i j) x a = chartDeriv z e x a i j :=
  chart_clm hz he ((ContinuousLinearMap.proj i).comp (colCLM m j)) a

lemma chart_mulVec (hz : HolIsoAt z x) (he : HolAt e x) (hv : HolAt v x) (a) :
    chartDeriv z (fun y => e y *ᵥ v y) x a =
      chartDeriv z e x a *ᵥ v x + e x *ᵥ chartDeriv z v x a := by
  classical
  let L : Matrix m n ℂ →L[ℂ] (n → ℂ) →L[ℂ] (m → ℂ) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap
  obtain ⟨c,rfl,hc,h⟩ := curve hz a
  exact (along hz hc h (he.lit_mulVec hv)).unique
    ((L.hasFDerivAt.comp_hasDerivAt _ (along hz hc h he)).clm_apply (along hz hc h hv))

lemma chart_matmul (hz : HolIsoAt z x) (he : HolAt e x) (hf : HolAt f x) (a) :
    chartDeriv z (fun y => e y * f y) x a =
      chartDeriv z e x a * f x + e x * chartDeriv z f x a := by
  ext i j
  have h := chart_mulVec hz he (hf.lit_col j) a
  rw [chart_col hz hf] at h
  exact congrFun ((chart_col hz (he.lit_matmul hf) a j).symm.trans h) i

variable [DecidableEq I]

lemma wheel_col (hz : HolIsoAt z x) (he : HolAt e x) (b i j) :
    wheel z b i (fun y => (e y).col j) x = (wheel z b i e x).col j := by
  rw [wheel_eq,wheel_eq,chart_col hz he]

lemma wheel_mulVec (hz : HolIsoAt z x) (he : HolAt e x) (hv : HolAt v x) (b i) :
    wheel z b i (fun y => e y *ᵥ v y) x =
      wheel z b i e x *ᵥ v x + e x *ᵥ wheel z b i v x := by
  rw [wheel_eq,wheel_eq,wheel_eq,chart_mulVec hz he hv]

lemma wheel_matmul (hz : HolIsoAt z x) (he : HolAt e x) (hf : HolAt f x) (b i) :
    wheel z b i (fun y => e y * f y) x =
      wheel z b i e x * f x + e x * wheel z b i f x := by
  rw [wheel_eq,wheel_eq,wheel_eq,chart_matmul hz he hf]

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

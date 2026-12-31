module

public import OAI.NumberTheory.Langlands.LocalInduction
public import OAI.NumberTheory.Langlands.Param.EulerOps
import OAI.NumberTheory.Langlands.ParamFamilyClosure

/-!
# Conductor and induction formulas, closure
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField
open ParamFamily
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalLaws K] [PrimeDistribution K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}

/-- Conductor definition fc:flow:conductor on the contragredient. -/
theorem Param.full_conductor (X : Param (ZF K ι)) :
    let e := X.dual.fullEuler
    let a := fun v => (X.dual.fullFamily.finite v).artin
    (Function.support a).Finite ∧
    e.conductor = |(discr F : ℝ)| ^ X.dim * ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (a v) := by
  let := eulerTheory
  exact ⟨X.dual.fullEuler_finite_support,
    by simpa only [Param.dim_dual] using X.dual.fullEuler_conductor⟩

/-- Proposition fc:contact:induction. -/
theorem MotionArc.euler_induction (a : MotionArc K ι ι') (V : FRep ℂ (ZF K ι')) (h : V.IsContinuous) :
    let W := V.ind a.map.toMonoidHom
    let hw : W.IsContinuous := h.ind a.map_isOpenEmbedding
    Param.InductionFormula (W.toParam hw).dual a.f.base (V.toParam h).dual := by
  let := inductionTheoryClosed
  let := inductionLocalAPI
  let := Param.extensionAPI
  exact Param.inductionFormula_of_rep a V h

end OAI.NumberTheory.Langlands

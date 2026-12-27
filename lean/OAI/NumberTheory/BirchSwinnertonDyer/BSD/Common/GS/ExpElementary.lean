module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential on the additive and multiplicative groups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology

namespace BSD.Common.GS

open Arch

variable {K : Type} [RCLike K]

namespace Ga

theorem exp_apply (x : (Ga K).Lie) : (Ga K).exp x = d K x := by
  let v := d K x
  have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hv : (Ga K).HasVelocity (fun t => (t • v : K)) x := by
    refine ⟨(⟨_, h.differentiableAt⟩ : curves K), .of_forall (fun _ => rfl), ?_⟩
    exact TrivSqZeroExt.ext ((zero_smul ℝ v).trans (lie_fst x).symm) h.deriv
  exact (hv.eq_exp (fun s t => add_smul s t v)).symm.trans (one_smul ℝ v)

end Ga

namespace Gm

theorem exp_val (x : (Gm K).Lie) :
    ((Gm K).exp x).toMul.val = NormedSpace.exp (dlog K x) := by
  let v := dlog K x
  have h (a : K) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • a)) a 0 := by
    simpa using hasDerivAt_exp_smul_const a (0 : ℝ)
  let f (a : K) : curves K := ⟨_,(h a).differentiableAt⟩
  have e : f v * f (-v) = 1 := by
    ext t
    change NormedSpace.exp (t • v) * NormedSpace.exp (t • -v) = 1
    rw [← NormedSpace.exp_add, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  let p : (Gm K).pt (curvesConst K) := Additive.ofMul ⟨_,_,e,(mul_comm _ _).trans e⟩
  let c (t : ℝ) := (Gm K).map (curvesEval K t) (g := .id K) rfl p
  have hv : (Gm K).HasVelocity c x := by
    refine ⟨p, .of_forall (fun _ => rfl), Additive.toMul.injective (Units.ext ?_)⟩
    refine TrivSqZeroExt.ext ?_ (h v).deriv
    change NormedSpace.exp ((0 : ℝ) • v) = _
    rw [zero_smul, NormedSpace.exp_zero, lie_fst]
  have hc (s t) : c (s+t) = c s + c t := by
    apply Additive.toMul.injective
    apply Units.ext
    change NormedSpace.exp ((s+t) • v) = _
    rw [add_smul, NormedSpace.exp_add]
    rfl
  rw [← hv.eq_exp hc]
  exact congrArg NormedSpace.exp (one_smul ℝ v)

theorem exp_real (x : (Gm ℝ).Lie) :
    ((Gm ℝ).exp x).toMul.val = Real.exp (dlog ℝ x) :=
  (exp_val x).trans (congrFun Real.exp_eq_exp_ℝ.symm _)

theorem exp_complex (x : (Gm ℂ).Lie) :
    ((Gm ℂ).exp x).toMul.val = Complex.exp (dlog ℂ x) :=
  (exp_val x).trans (congrFun Complex.exp_eq_exp_ℂ.symm _)

variable {R : Type} [CommRing R]

theorem expOver_real [Algebra R ℝ] (x : (Gm R).LieOver ℝ) :
    ((Gm R).expOver ℝ x).toMul.val = Real.exp (dlog ℝ x) :=
  exp_real x

theorem expOver_complex [Algebra R ℂ] (x : (Gm R).LieOver ℂ) :
    ((Gm R).expOver ℂ x).toMul.val = Complex.exp (dlog ℂ x) :=
  exp_complex x

end Gm

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

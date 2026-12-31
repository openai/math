module

public import OAI.NumberTheory.Langlands.StepOn.Calculus
public import OAI.NumberTheory.Langlands.StepRegular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Continuity of step integrals with slit weight.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Filter MeasureTheory Real Set Topology

variable {I α : Type} {a b : ℝ} {f : ℝ → α}

lemma integrable_step (hf : StepOn f (Ioc a b)) (g : α → ℝ) :
    IntegrableOn (fun u ↦ exp u * g (f u)) (Ioc a b) := by
  rw [← integrableOn_Icc_iff_integrableOn_Ioc]
  refine IntegrableOn.continuousOn_mul continuous_exp.continuousOn ?_ isCompact_Icc
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (hf.map g).integrableOn_Ioc

lemma tendsto_step (hab : a < b) (hf : StepOn f (Ioc a b))
    {F : Filter I} {g : I → α → ℝ} {h : α → ℝ}
    (t : ∀ x, Tendsto (fun i ↦ g i x) F (𝓝 (h x))) :
    Tendsto (fun i ↦ ∫ u in Ioc a b, exp u * g i (f u)) F
      (𝓝 (∫ u in Ioc a b, exp u * h (f u))) := by
  let B (l r : ℝ) (k : α → ℝ) := ∫ u in Ioc l r, exp u * k (f u)
  refine hf.chain (P := fun l r ↦ Tendsto (fun i ↦ B l r (g i)) F (𝓝 (B l r h))) hab ?_ ?_
  · intro l r _ _ _ he
    have e k : B l r k = (∫ u in Ioc l r, exp u) * k (f r) := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioc (fun u hu ↦ by rw [he u hu])
    simp_rw [e]
    exact (t _).const_mul _
  · intro l m r hl hlm hmr hr hl' hr'
    have e k : B l r k = B l m k + B m r k := by
      unfold B
      rw [← Ioc_union_Ioc_eq_Ioc hlm.le hmr.le]
      have hd : Disjoint (Ioc l m) (Ioc m r) :=
        Set.disjoint_left.mpr (fun _ hx hy ↦ hy.1.not_ge hx.2)
      exact setIntegral_union hd measurableSet_Ioc
        ((integrable_step hf k).mono_set (Ioc_subset_Ioc hl (hmr.le.trans hr)))
        ((integrable_step hf k).mono_set (Ioc_subset_Ioc (hl.trans hlm.le) hr))
    simp_rw [e]
    exact hl'.add hr'

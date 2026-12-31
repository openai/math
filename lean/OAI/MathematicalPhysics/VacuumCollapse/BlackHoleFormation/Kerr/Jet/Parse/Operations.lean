module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Rules

/-! Basic operation lemmas for the field calculation parser. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse

set_option autoImplicit false
set_option linter.unusedSectionVars false

public section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (ι : Type) [Fintype ι]

@[jet_rule] lemma neg : Linear (Neg.neg : E → E) := IsBoundedLinearMap.id.neg

@[jet_rule] lemma add : Joint (HAdd.hAdd : E → E → E) :=
  IsBoundedLinearMap.fst.add .snd

@[jet_rule] lemma sub : Joint (HSub.hSub : E → E → E) :=
  IsBoundedLinearMap.fst.sub .snd

@[jet_rule] lemma pair : Joint (Prod.mk : E → F → _) := IsBoundedLinearMap.id

@[jet_rule] lemma fst : Linear (Prod.fst : E × F → _) := IsBoundedLinearMap.fst

@[jet_rule] lemma snd : Linear (Prod.snd : E × F → _) := IsBoundedLinearMap.snd

@[jet_rule] lemma ite (p : Prop) [Decidable p] : Joint (_root_.ite p : E → E → E) := by
  change Linear (fun x : E × E => if p then x.1 else x.2)
  by_cases h : p
  · simpa only [ite_eq_left h] using (fst (E := E) (F := E))
  · simpa only [ite_eq_right h] using (snd (E := E) (F := E))

@[jet_rule] lemma mul : Bilinear (HMul.hMul : ℝ → ℝ → ℝ) := isBoundedBilinearMap_mul

@[jet_rule] lemma smul : Bilinear (HSMul.hSMul : ℝ → E → E) := isBoundedBilinearMap_smul

@[jet_rule] lemma eval : Bilinear (DFunLike.coe : (E →L[ℝ] F) → E → F) :=
  isBoundedBilinearMap_apply

lemma index (i : ι) : Linear (fun f : ι → E => f i) :=
  (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E).isBoundedLinearMap

@[jet_rule] lemma sum (s : Finset ι) : Linear (s.sum : (ι → E) → E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change Linear (fun f : ι → E => ∑ i ∈ ∅, f i)
      simp only [Finset.sum_empty]
      exact IsBoundedLinearMap.zero
  | @insert i s h ih =>
      change Linear (fun f : ι → E => ∑ i ∈ insert i s, f i)
      simp only [Finset.sum_insert h]
      exact (index ι i).add ih

lemma linear [FiniteDimensional ℝ E] (f : E → F) (h : IsLinearMap ℝ f) : Linear f :=
  (LinearMap.toContinuousLinearMap h.mk').isBoundedLinearMap

lemma bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E → F → G)
    (h : IsBilinearMap ℝ f) : Bilinear f :=
  (LinearMap.toContinuousLinearMap
    (LinearEquiv.toLinearMap LinearMap.toContinuousLinearMap ∘ₗ h.toLinearMap)).isBoundedBilinearMap

@[jet_rule] lemma cons (n : ℕ) : Joint (@Fin.cons n (fun _ => E)) :=
  (Fin.consEquivL ℝ (fun _ : Fin (n+1) => E)).toContinuousLinearMap.isBoundedLinearMap

@[jet_rule] lemma vecCons (n : ℕ) : Joint (@Matrix.vecCons E n) := cons n

@[jet_rule] lemma single [DecidableEq ι] (i : ι) :
    Linear (Pi.single (M := fun _ => E) i) :=
  (ContinuousLinearMap.single ℝ (fun _ => E) i).isBoundedLinearMap

@[jet_rule] lemma dot : Bilinear (dotProduct : (ι → ℝ) → (ι → ℝ) → ℝ) :=
  (LinearMap.toContinuousLinearMap (LinearEquiv.toLinearMap
    LinearMap.toContinuousLinearMap ∘ₗ dotProductBilin (m := ι) (A := ℝ) ℝ ℝ)).isBoundedBilinearMap

@[jet_rule] lemma nsmul (n : ℕ) : Linear (HSMul.hSMul n : E → E) :=
  (n • ContinuousLinearMap.id ℝ E).isBoundedLinearMap

@[jet_rule] lemma zsmul (n : ℤ) : Linear (HSMul.hSMul n : E → E) :=
  (n • ContinuousLinearMap.id ℝ E).isBoundedLinearMap

open scoped ContDiff

lemma fderiv_cd (g : E → F) (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fderiv ℝ g) :=
  h.fderiv_right (by simp)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse

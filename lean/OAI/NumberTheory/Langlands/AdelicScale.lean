module

public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.MatrixGroupScale

import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.RestrictedProduct.Single

/-!
# Adelic scalar Jacobian

To compare adelic Jacobian on a singleton factor with local Jacobian,
use the Schur complement identity: the Jacobians of `1 - f g` and `1 - g f`
are equal. The full identity follows by continuity.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace OAI.NumberTheory.Langlands

namespace HasJacobian

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

variable (μ ν) in
lemma swap : HasJacobian (μ.prod ν) (ν.prod μ) Prod.swap 1 :=
  of_MP MeasurableEquiv.prodComm measurePreserving_swap

variable (ν) in
lemma prod_id {u : X → X} {c : ℝ} (hu : HasJacobian μ μ u c) :
    HasJacobian (μ.prod ν) (μ.prod ν) (Prod.map u _root_.id) c := by
  refine ⟨hu.emb.prodMap .id, hu.surjective.prodMap Function.surjective_id, hu.pos, ?_⟩
  rw [← map_prod_map μ ν hu.emb.measurable measurable_id, hu.map_eq, map_id, prod_smul_left]

variable (μ ν) in
lemma shear [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y]
    [IsAddLeftInvariant ν] {f : X → Y} (hf : Measurable f) :
    HasJacobian (μ.prod ν) (μ.prod ν) (fun p ↦ (p.1, p.2 + f p.1)) 1 := by
  have hm := measurable_snd.add (hf.comp (measurable_fst (β := Y)))
  let e : X × Y ≃ᵐ X × Y :=
    { toFun := fun p ↦ (p.1, p.2 + f p.1)
      invFun := fun p ↦ (p.1, p.2 - f p.1)
      left_inv := fun _ ↦ Prod.ext rfl (add_sub_cancel_right ..)
      right_inv := fun _ ↦ Prod.ext rfl (sub_add_cancel ..)
      measurable_toFun := measurable_fst.prodMk hm
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst)) }
  exact of_MP e ((MeasurePreserving.id μ).skew_product (g := fun x y ↦ y + f x)
    hm (Filter.Eventually.of_forall fun _ ↦ map_add_right_eq_self ν _))

variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X] [IsAddLeftInvariant μ]
  [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y] [IsAddLeftInvariant ν]
  {c d : ℝ} {f : Y →+ X} {g : X →+ Y}

variable (ν) in
lemma block (hf : Measurable f) (hg : Measurable g)
    (h : HasJacobian μ μ (fun x ↦ x - f (g x)) c) :
    HasJacobian (μ.prod ν) (μ.prod ν) (fun p ↦ (p.1 + f p.2, p.2 + g p.1)) c := by
  have h1 := (h.prod_id ν).comp (shear μ ν hg)
  have h2 := (swap ν μ).comp ((shear ν μ hf).comp (swap μ ν))
  have e (p : X × Y) : p.1 - f (g p.1) + f (p.2 + g p.1) = p.1 + f p.2 := by
    rw [map_add]; abel
  simpa only [Function.comp_def, Prod.map_apply, Prod.swap, id_eq, e, one_mul, mul_one] using h2.comp h1

lemma schur [NeZero μ] [NeZero ν] (hf : Measurable f) (hg : Measurable g)
    (h : HasJacobian μ μ (fun x ↦ x - f (g x)) c)
    (h' : HasJacobian ν ν (fun y ↦ y - g (f y)) d) : c = d := by
  have : NeZero (μ.prod ν) := by
    constructor
    rw [← measure_univ_ne_zero, ← Set.univ_prod_univ, prod_prod]
    exact mul_ne_zero (measure_univ_ne_zero.mpr (NeZero.ne μ))
      (measure_univ_ne_zero.mpr (NeZero.ne ν))
  apply (block ν hf hg h).unique
  simpa only [Function.comp_def, Prod.swap, one_mul, mul_one] using
    (swap ν μ).comp ((block μ hg hf h').comp (swap μ ν))

end HasJacobian

variable {F : Type} [Field F] [NumberField F]

private lemma same_single [MeasurableSpace (Adele F)] [BorelSpace (Adele F)]
    (μ : Measure (Adele F)) [IsAddHaarMeasure μ]
    (v : Place F) (a : v.Compˣ) (d : ℝ)
    (hj : HasJacobian μ μ ((Idele.single v a).val * ·) d) :
    d = uvol (Idele.single v a) := by
  rw [MGL.uvol_idele, Idele.modulus_single]
  let f := (Adele.single v).toAddMonoidHom
  let g : Adele F →+ v.Comp :=
    { toFun := fun x ↦ (1 - (a : v.Comp)) * Adele.eval v x
      map_zero' := by simp
      map_add' := by intro x y; rw [map_add, mul_add] }
  have hf : Measurable f := (Adele.single v).continuous.measurable
  have hg : Measurable g := (continuous_const.mul (Adele.continuous_eval v)).measurable
  have he : (fun y ↦ y - g (f y)) = ((a : v.Comp) * ·) := by
    funext y
    change y - _ * (Adele.single v y v) = _
    rw [Adele.single_same]
    ring
  have hE : (fun x ↦ x - f (g x)) = ((Idele.single v a).val * ·) := by
    funext x
    refine DFunLike.ext _ _ fun w ↦ ?_
    change x w - Adele.single v ((1 - (a : v.Comp)) * x v) w =
      (Idele.single v a w : w.Comp) * x w
    by_cases h : w = v
    · subst w; rw [Adele.single_same, Idele.single_same]; ring
    · rw [Adele.single_of_ne h, Idele.single_of_ne h, Units.val_one, one_mul, sub_zero]
  exact HasJacobian.schur (μ := μ) (ν := addHaar) hf hg (hE.symm ▸ hj)
    (he.symm ▸ jacobian_local addHaar a)

instance : IsUnitVol (Adele F) where
  jacobian μ h x := by
    have := h.haar
    obtain ⟨δ, hc, hj⟩ := exists_jacobian_add_action μ (fun (u : Idele F) y ↦ u.val * y)
      ((Units.continuous_val.comp continuous_fst).mul continuous_snd)
      (fun _ ↦ mul_add _) (fun _ ↦ one_mul _) (fun _ _ _ ↦ mul_assoc ..)
    suffices (δ x : ℝ) = uvol x by rw [← this]; exact hj x
    classical
    let e := (Idele.equiv F).symm
    obtain ⟨y, rfl⟩ := e.surjective x
    refine RestrictedProduct.mul_induction
      (p := fun z ↦ (δ (e z) : ℝ) = uvol (e z)) y ?_ ?_ ?_ ?_
    · simp
    · intro s t hs ht
      rw [map_mul, map_mul, NNReal.coe_mul, map_mul, hs, ht]
    · intro v a
      exact same_single μ v a _ (hj _)
    · exact isClosed_eq (NNReal.continuous_coe.comp (hc.comp e.continuous))
        (continuous_uvol.comp e.continuous)

end OAI.NumberTheory.Langlands

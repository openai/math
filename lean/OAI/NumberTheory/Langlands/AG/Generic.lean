module

public import OAI.NumberTheory.Langlands.AG.Formula
public import OAI.NumberTheory.Langlands.AG.Reduced

/-!
# Pullback to the generic point
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

section

variable {k : Type} [CommRing k] {X : Space k} [IsScheme X]

lemma Reduced.isIso_special (hX : Reduced X) {x : X.Pt} (hx : IsMin x) :
    IsIso (special x) := by
  have := hX.stalk x
  have point_eq (p) : point (stalkPoint x) p = x := by
    have hm := hx ((isStalk x).le p)
    have hm := (point_stalkPoint_closed x).le.trans hm
    have : p = IsLocalRing.closedPoint _ := (Specializes.antisymm
      (IsLocalRing.specializes_closedPoint p)
      ((isStalk x).embedding.isInducing.specializes_iff.mp hm)).eq
    rw [this, point_stalkPoint_closed]
  obtain ⟨ψ, hψ⟩ := residue_lift x _ point_eq
  exact ⟨ψ, stalk_ext (by rw [map_comp, map_id]; exact hψ),
    residue_ext (by rw [map_comp, hψ, map_id]; rfl)⟩

lemma Reduced.residue_lift_of_isMin (hX : Reduced X) {x : X.Pt} (hx : IsMin x)
    {A : CommAlgCat.{0} k} (s : X A) (h : ∀ p, point s p ≤ x) :
    ∃ φ, X.map φ (residuePoint x) = s := by
  have := hX.isIso_special hx
  obtain ⟨ψ, rfl⟩ := (isStalk x).lift s h
  exact ⟨inv (special x) ≫ ψ, by rw [residuePoint, ← map_comp, IsIso.hom_inv_id_assoc]⟩

end

variable {k : Type} [Field k] {X Y : Space k}

/-- If the generic point of a reduced scheme maps to a point of the same
closure dimension, its residue field constitutes the whole fiber. -/
lemma isPullback_ofResidue [IsScheme Y]
    (hX : LocallyFiniteExpansion (toPt X))
    (hY : LocallyFiniteExpansion (toPt Y))
    (hr : Reduced X)
    (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h : ptMap f x = y)
    (hx : ∀ z, x ≤ z) (he : dimCl x = dimCl y) :
    IsPullback (ofResidue x) (Spec.map (residueMap f x y h)) f (ofResidue y) := by
  have := hX.scheme
  refine isPullback_of_app (ofResidue_map ..).symm
    (fun _ _ _ h _ => app_injective _ h) ?_
  intro A s ψ e
  have hp (p) : point s p ≤ x := by
    have ey : ptMap f (point s p) = y := by
      rw [ptMap_point, e, ← ptMap_point, ptMap_ofResidue]
    by_contra hn
    have hlt : dimCl x < dimCl x + 1 :=
      (ENat.lt_add_one_iff (hX.dimCl_lt_top x).ne).mpr le_rfl
    refine hlt.not_ge (le_trans ?_ (dimCl_add_one_le (lt_of_le_not_ge (hx _) hn)))
    exact add_le_add_left
      (he.le.trans (ey ▸ hX.dimCl_image_le hY f (point s p))) _
  obtain ⟨φ, rfl⟩ := hr.residue_lift_of_isMin (fun _ _ => hx _) s hp
  refine ⟨φ, rfl, ?_⟩
  apply app_injective (ofResidue y)
  change Y.map (_ ≫ φ) _ = _
  rw [map_comp, map_residueMap, ← f.naturality, e]

end OAI.NumberTheory.Langlands.AG

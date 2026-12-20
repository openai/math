module

public import OAI.NumberTheory.BSD.C14.Cost.Defs
import OAI.NumberTheory.BSD.C14.Dual.Rebate
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.Cat.Link
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Lift cost: submodularity

Sort targets and sort witness lifts in the infimum. The cost of failure
to sort on specialization of the lifts is paid exactly by a fee rebate.

Also compatibility under isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open HeckeWeil.AR ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) {B D : A.Bundle}

private theorem dist_dcut {C : Stage} [C.Strict] {X : C.Obj} (U V : X.DCut) :
    dist U V = d1 U V :=
  (d1_toDual (OrderDual.ofDual U) (OrderDual.ofDual V)).symm

theorem fee_pays_sort {X Y : B.DCut} (hv : v.n = 1)
    (hx : B.DGood X) (hy : B.DGood Y) :
    dist (v.dspec t B (X ⊓ Y)) (v.dspec t B X ⊓ v.dspec t B Y) +
      dist (v.dspec t B (X ⊔ Y)) (v.dspec t B X ⊔ v.dspec t B Y) ≤
      2 * (B.fee X + B.fee Y - (B.fee (X ⊓ Y) + B.fee (X ⊔ Y))) := by
  have m := v.dspec_mono t B
  have i : v.dspec t B (X ⊓ Y) ≤ v.dspec t B X ⊓ v.dspec t B Y :=
    le_inf (m inf_le_left) (m inf_le_right)
  have s : v.dspec t B X ⊔ v.dspec t B Y ≤ v.dspec t B (X ⊔ Y) :=
    sup_le (m le_sup_left) (m le_sup_right)
  rw [dist_dcut, dist_dcut, d1_of_le i, d1_of_ge s,
    ← v.deficit_id_sup, v.deficit_id]
  have h := v.rebate_id t hx hy
  rw [hv] at h
  cash only [h]

private theorem dist_sort {C : Stage} [C.Strict] {X : C.Obj} (x y z w : X.DCut) :
    dist (x ⊓ y) (z ⊓ w) + dist (x ⊔ y) (z ⊔ w) ≤ dist x z + dist y w := by
  simp only [dist_dcut]
  exact d1_sort ..

theorem liftQuote_submod (hv : v.n = 1) (Y Z : (v.RL t B).DCut) :
    liftQuote v t B (Y ⊓ Z) + liftQuote v t B (Y ⊔ Z) ≤
      liftQuote v t B Y + liftQuote v t B Z := by
  rw [← sub_le_iff_le_add]
  apply le_liftQuote
  intro U hu
  rw [sub_le_comm]
  apply le_liftQuote
  intro V hV
  cash only [
    liftQuote_le v t B (Y ⊓ Z) (hu.inf hV),
    liftQuote_le v t B (Y ⊔ Z) (hu.sup hV),
    dist_sort (v.dspec t B U) (v.dspec t B V) Y Z,
    fee_pays_sort v t hv hu hV,
    dist_triangle (v.dspec t B (U ⊓ V)) (v.dspec t B U ⊓ v.dspec t B V) (Y ⊓ Z),
    dist_triangle (v.dspec t B (U ⊔ V)) (v.dspec t B U ⊔ v.dspec t B V) (Y ⊔ Z)]

theorem liftCost_submod {t : ℝ} (hv : v.n = 1) (ht : 0 ≤ t) (Y Z : (v.RL t B).DCut) :
    liftCost v t B (Y ⊓ Z) + liftCost v t B (Y ⊔ Z) ≤
      liftCost v t B Y + liftCost v t B Z := by
  simp only [liftCost, ← add_div]
  exact div_le_div_of_nonneg_right (liftQuote_submod v t hv Y Z)
    (mul_nonneg ht B.rank_nonneg)

private theorem dist_dmap_iso {C : Stage} [C.Strict] {X Y : C.Obj}
    (e : X ≅ₒ Y) (U V : Y.DCut) :
    dist (e.hom.dmap U) (e.hom.dmap V) = dist U V := by
  have hi : e.hom.dmap U ⊓ e.hom.dmap V = e.hom.dmap (U ⊓ V) :=
    (e.dmapIso.map_inf _ _).symm
  simp only [dist_dcut, d1_eq_sub, hi, ← Hom.dmap_sup, e.len_dmap]

private theorem liftQuote_iso_bound (e : B ≅ᵦ D) (Y : (v.RL t D).DCut) :
    liftQuote v t B (((v.redL t).map e.obj.hom).dmap Y) ≤ liftQuote v t D Y := by
  apply le_liftQuote
  intro X hx
  refine (liftQuote_le _ _ _ _ (hx.dmap e.hom)).trans_eq ?_
  rw [show e.hom.fiber = e.fiber.hom from rfl, v.dspec_dmap_iso, e.fee_dmap]
  exact congrArg (· + _) (dist_dmap_iso ((v.redL t).mapIso e.obj) _ _)

theorem liftQuote_dmap_iso (e : B ≅ᵦ D) (Y : (v.RL t D).DCut) :
    liftQuote v t B (((v.redL t).map e.obj.hom).dmap Y) = liftQuote v t D Y := by
  refine le_antisymm (liftQuote_iso_bound ..) ?_
  let i := (v.redL t).mapIso e.obj
  have q : i.symm.hom.dmap (i.hom.dmap Y) = Y := by
    rw [← i.dcomap_eq, i.dcomap_dmap]
  dsimp only [i] at q
  rw [← AddFun.mapIso_symm] at q
  exact (congrArg (liftQuote v t D) q.symm).trans_le
    (liftQuote_iso_bound v t e.symm (i.hom.dmap Y))

theorem liftCost_dmap_iso (e : B ≅ᵦ D) (Y : (v.RL t D).DCut) :
    liftCost v t B (((v.redL t).map e.obj.hom).dmap Y) = liftCost v t D Y := by
  rw [liftCost, liftCost, liftQuote_dmap_iso, e.rank_eq]

theorem liftCost_dcomap_iso (e : B ≅ᵦ D) (X : (v.RL t B).DCut) :
    liftCost v t D (((v.redL t).map e.obj.hom).dcomap X) = liftCost v t B X := by
  let i := (v.redL t).mapIso e.obj
  have q := i.dcomap_eq X
  dsimp only [i] at q
  rw [← AddFun.mapIso_symm] at q
  exact (congrArg (liftCost v t D) q).trans (liftCost_dmap_iso v t e.symm X)

theorem liftPrice_dmap_iso (e : B ≅ᵦ D) (Y : D.DCut) :
    liftPrice v t B (e.fiber.hom.dmap Y) = liftPrice v t D Y := by
  rw [liftPrice, v.dspec_dmap_iso, liftCost_dmap_iso]; rfl

theorem liftPrice_dcomap_iso (e : B ≅ᵦ D) (X : B.DCut) :
    liftPrice v t D (e.fiber.hom.dcomap X) = liftPrice v t B X := by
  rw [liftPrice, v.dspec_dcomap_iso, liftCost_dcomap_iso]; rfl

end OAI.NumberTheory.BSD.C14

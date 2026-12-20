module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Condition
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard

/-!
# Unit condition at both ends

The order map on multiplicative-group points (arithmetic and geometric).
The local condition is its kernel.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
open La

variable (p : ℕ)

abbrev GM := AGp.GmGroup (G p)

variable [Fact p.Prime] (v : Bool)

def ord : (GM p).pt (tip p v) →+ ℤ :=
  AddMonoidHom.mk' (fun x => (AGp.gmPt _ x).toMul.val.order)
    (by
      intro x y
      rw [map_add]
      exact HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _))

def ordG : (GM p).pt (tipg p v) →+ ℤ :=
  AddMonoidHom.mk' (fun x => (AGp.gmPt _ x).toMul.val.val.order)
    (by
      intro x y
      rw [map_add]
      exact HahnSeries.order_mul
        (fun h => Units.ne_zero _ (Subtype.ext h))
        (fun h => Units.ne_zero _ (Subtype.ext h)))

lemma ord_apply (x) : ord p v x = (AGp.gmPt _ x).toMul.val.order := rfl

lemma ordG_apply (x) : ordG p v x = (AGp.gmPt _ x).toMul.val.val.order := rfl

lemma order_Lmap {R S : Type*} [Field R] [Field S]
    (f : R →+* S) (x : LaurentSeries R) :
    (Lmap f x).order = x.order := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeff_Lmap, Ne, map_eq_zero, HahnSeries.coeff_order_eq_zero]
    exact h
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [Ne, ← map_eq_zero f, ← coeff_Lmap, HahnSeries.coeff_order_eq_zero, map_eq_zero]
    exact h

lemma ordG_base (x) : ordG p v ((GM p).map _ (tip_map_cL p v) x) = ord p v x := by
  rw [ordG_apply, ord_apply, AGp.gmPt_map]
  exact order_Lmap (ck p) _

lemma ordG_frob (x) : ordG p v ((GM p).map _ (tipg_map_φL p v) x) = ordG p v x := by
  rw [ordG_apply, ordG_apply, AGp.gmPt_map]
  exact order_Lmap (φk p).toRingHom _

lemma surjective_ord : Function.Surjective (ord p v) := by
  intro i
  let u : (L p)ˣ := Units.mk0 (HahnSeries.single i 1)
    (HahnSeries.single_ne_zero one_ne_zero)
  refine ⟨(AGp.gmPt _).symm (Additive.ofMul u), ?_⟩
  rw [ord_apply, AddEquiv.apply_symm_apply]
  exact HahnSeries.order_single one_ne_zero

lemma surjective_ordG : Function.Surjective (ordG p v) := by
  intro i
  obtain ⟨x, rfl⟩ := surjective_ord p v i
  exact ⟨_, ordG_base p v x⟩

abbrev units : Condition (GM p) where
  ar v := (ord p v).ker
  geo v := (ordG p v).ker
  base_mem v _ h := (ordG_base p v _).trans h
  frob_mem v _ h := (ordG_frob p v _).trans h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

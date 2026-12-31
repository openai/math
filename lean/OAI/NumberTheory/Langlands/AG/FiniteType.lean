module

public import OAI.NumberTheory.Langlands.AG.Formula
public import OAI.NumberTheory.Langlands.AG.DimensionDegree
public import Mathlib.RingTheory.EssentialFiniteness
import OAI.NumberTheory.Langlands.FiniteExpansionBasic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Dimension and degree on schemes locally of finite type
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space

section
variable {k : Type} [CommRing k] {K L : CommAlgCat.{0} k} {X Y : Space k}

lemma degAlg_pos_iff_tdim (hK : IsField K) (hL : IsField L)
    (φ : K ⟶ L) [Algebra.EssFiniteType k L] :
    0 < degAlg φ ↔ tdim φ = 0 := by
  let := hK.toField
  let := hL.toField
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq (fun r => (φ.hom.commutes r).symm)
  have : Algebra.EssFiniteType K L := .of_comp k K L
  rw [degAlg_pos hK]
  change Module.Finite K L ↔ Cardinal.toENat (Algebra.trdeg K L) = 0
  rw [Cardinal.toENat_eq_zero, trdeg_eq_zero_iff]
  exact ⟨fun _ => inferInstance, fun _ => Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

lemma LocallyFiniteType.locallyFiniteExpansion {f : X ⟶ Y} (h : LocallyFiniteType f) :
    LocallyFiniteExpansion f :=
  ⟨h.representable, fun _ _ _ _ _ sq _ s hs => (h.charts sq s hs).finiteExpansion⟩

lemma LocallyFiniteType.finiteType_chart (h : LocallyFiniteType (toPt X))
    {A : CommAlgCat.{0} k} {s : X A} (hs : IsChart s) : Algebra.FiniteType k A := by
  have sq : IsPullback (𝟙 X) (toPt X ≫ (ptIso k).hom) (toPt X) (ptIso k).inv :=
    .of_horiz_isIso ⟨rfl⟩
  exact RingHom.finiteType_algebraMap.mp (h.charts sq s hs)

lemma LocallyFiniteType.residue_essFiniteType (h : LocallyFiniteType (toPt X)) (x : X.Pt) :
    Algebra.EssFiniteType k (residue x) := by
  have := h.locallyFiniteExpansion.scheme
  obtain ⟨A, s, hs, p, rfl⟩ := IsScheme.exists_chart x
  have := h.finiteType_chart hs
  have : Algebra.EssFiniteType k (residueAlg p) :=
    show Algebra.EssFiniteType k p.asIdeal.ResidueField from .comp k A _
  exact .of_surjective (hs.residueIso p).inv.hom
    (CommAlgCat.algEquivOfIso (hs.residueIso p).symm).surjective

end

variable {k : Type} [Field k] {X Y : Space k}

lemma ptDegree_pos (hX : LocallyFiniteType (toPt X)) (hY : LocallyFiniteType (toPt Y))
    (f : X ⟶ Y) (x : X.Pt) :
    0 < ptDegree f x ↔ dimCl (ptMap f x) = dimCl x := by
  have := hX.residue_essFiniteType x
  have X' := hX.locallyFiniteExpansion
  have Y' := hY.locallyFiniteExpansion
  have := Y'.scheme
  rw [ptDegree_eq f x _ rfl, X'.dimCl_add f Y' x _ rfl,
    degAlg_pos_iff_tdim (Field.toIsField _) (Field.toIsField _)]
  exact ⟨fun h => by rw [h, add_zero], fun h =>
    ENat.add_right_injective_of_ne_top (Y'.dimCl_lt_top _).ne (h.symm.trans (add_zero _).symm)⟩

end OAI.NumberTheory.Langlands.AG

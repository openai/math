import OAI.CategoryTheory.DG.MarkedComparison

/-!
Coherent cones transport across an adjunction whose unit and counit lift to small diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {C : Type*} {D : Type*} [Category* C] [Relative C] [Category* D] [Relative D]

def LiftsComponents (F G : C ⥤ D) (p : ∀ x, DerivedHom (F.obj x) (G.obj x)) : Prop :=
  ∀ ⦃I : Type⦄ [SmallCategory I] (X : I ⥤ C), ∃ v : DerivedHom (X ⋙ F) (X ⋙ G),
    ∀ i, hoEval i v = p (X.obj i)

namespace LiftsComponents
omit [Relative C]
variable {F G H : C ⥤ D} {p : ∀ x, DerivedHom (F.obj x) (G.obj x)}
  {q : ∀ x, DerivedHom (G.obj x) (H.obj x)}

lemma strict (f : F ⟶ G) : LiftsComponents F G (fun x => ho (f.app x)) := by
  intro I _ X
  exact ⟨ho (whiskerLeft X f), fun i => hoEval_ho ..⟩

lemma comp (hp : LiftsComponents F G p) (hq : LiftsComponents G H q) :
    LiftsComponents F H (fun x => p x ≫ q x) := by
  intro I _ X
  obtain ⟨v, hv⟩ := hp X
  obtain ⟨w, hw⟩ := hq X
  exact ⟨v ≫ w, fun i => by rw [HoAction.comp, hv, hw]⟩

lemma inverse [PointwiseConservative D] (hp : LiftsComponents F G p) [∀ x, IsIso (p x)] :
    LiftsComponents G F (fun x => inv (p x)) := by
  intro I _ X
  obtain ⟨v, hv⟩ := hp X
  have : IsIso v := (iso_iff_hoEval v).mpr fun i => by rw [hv]; infer_instance
  refine ⟨inv v, fun i => ?_⟩
  rw [← cancel_epi (p (X.obj i)), IsIso.hom_inv_id, ← hv,
    ← HoAction.comp, IsIso.hom_inv_id, HoAction.id]
  rfl

end LiftsComponents

namespace LiftsCones
variable {L : C ⥤ D} {R : D ⥤ C}
  {l : Homotopical L} {r : Homotopical R} (a : l.lift ⊣ r.lift)

theorem adjoint {x : C} {y : D} (h : LiftsCones x (R.obj y))
    (cap : LiftsComponents (R ⋙ L) (𝟭 D) (fun z => a.counit.app (.of z))) :
    LiftsCones (L.obj x) y := by
  intro I _ Y iso p hp
  obtain ⟨z, hz⟩ := h (Y ⋙ R) (fun i => (iso i).map r.lift.mapIso)
    (fun i => a.homEquiv _ _ (p i)) (fun i j f => by
      rw [Functor.comp_map, ← r.map_ho, ← r.lift_map, ← a.homEquiv_naturality_right, hp])
  obtain ⟨v, hv⟩ := cap Y
  refine ⟨l.mapCone z ≫ v, fun i => ?_⟩
  rw [HoAction.comp, l.hoEval_mapCone, hz, hv, ← l.lift_map,
    ← a.homEquiv_counit]
  exact (a.homEquiv _ _).symm_apply_apply (p i)

theorem left_iff [PointwiseConservative C] (x y : C)
    (unit : ∀ z, IsIso (a.unit.app (.of z)))
    (cup : LiftsComponents (𝟭 C) (L ⋙ R) (fun z => a.unit.app (.of z)))
    (cap : LiftsComponents (R ⋙ L) (𝟭 D) (fun z => a.counit.app (.of z))) :
    LiftsCones (L.obj x) (L.obj y) ↔ LiftsCones x y := by
  constructor
  · intro h I _ X iso p hp
    obtain ⟨z, hz⟩ := h (X ⋙ L) (fun i => (iso i).map l.lift.mapIso)
      (fun i => l.map (p i)) fun i j f => by
        rw [Functor.comp_map, ← l.map_ho, ← l.map_comp, hp]
    obtain ⟨v, hv⟩ := cup.inverse X
    refine ⟨hoConst I (a.unit.app (.of x)) ≫ r.mapCone z ≫ v, fun i => ?_⟩
    rw [HoAction.comp, hoEval_hoConst, HoAction.comp, r.hoEval_mapCone, hz, hv,
      ← r.lift_map, ← l.lift_map, ← Functor.comp_map,
      ← a.unit.naturality_assoc, IsIso.hom_inv_id, comp_id, Functor.id_map]
  · exact fun h => (h.iso (Iso.refl _) (asIso (a.unit.app (.of y)))).adjoint a cap

end LiftsCones

end

end OAI.CategoryTheory.DG

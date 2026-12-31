module

public import OAI.NumberTheory.Langlands.AG.QC.PullPushMap
import OAI.NumberTheory.Langlands.AG.QC.PushBase
public import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-!
# Adjunction unit after flat base change

If the unit is iso after base change then the restriction of
the unit is iso as well.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open Space

variable {k : Type} [CommRing k] {P X T Y : Space k}

lemma iso_open {M N : QC X} (a : M ⟶ N)
    (h : ∀ p : X.Pt, ∃ (U : Space k) (j : U ⟶ X), OpenImm j ∧
      p ∈ Set.range (ptMap j) ∧ IsIso ((pull j).map a)) : IsIso a := by
  apply isIso_of_local
  intro A _ x
  obtain ⟨_,j,hj,hp,he⟩ := h (point x (IsLocalRing.closedPoint A))
  obtain ⟨y,rfl⟩ := hj.exists_lift_localRing x hp
  exact Hom.app_bijective ((pull j).map a) y

lemma zero_open {M : QC X}
    (h : ∀ p : X.Pt, ∃ (U : Space k) (j : U ⟶ X), OpenImm j ∧
      p ∈ Set.range (ptMap j) ∧ IsZero ((pull j).obj M)) : IsZero M := by
  have : IsIso (0 : M ⟶ M) := by
    refine iso_open _ (fun p => ?_)
    obtain ⟨_,j,hj,hp,hz⟩ := h p
    refine ⟨_,j,hj,hp,?_⟩
    rw [hz.eq_of_src ((pull j).map (0 : M ⟶ M)) (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (0 : M ⟶ M)]
  simp

variable {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}

lemma unit_pullPushMap (sq : CommSq a b f g) [HasPush b] [HasPush f] (M : QC Y) :
    (pull g).map ((pullPushAdj f).unit.app M) ≫ pullPushMap sq ((pull f).obj M) =
      (pullPushAdj b).unit.app ((pull g).obj M) ≫ (push b).map (pullComm sq M).inv := by
  apply push_ext
  erw [Functor.map_comp, Category.assoc, pullPushMap_counit, pullComm_inv_naturality_assoc,
    ← Functor.map_comp, pushCounit, (pullPushAdj f).left_triangle_components,
    (pull a).map_id, Category.comp_id, Functor.map_comp, Category.assoc,
    pushCounit_naturality, ← Category.assoc, pushCounit,
    (pullPushAdj b).left_triangle_components, Category.id_comp]
  rfl

private lemma finish {C : Type*} [Category* C] {A B D E : C}
    {f : A ⟶ B} {g : B ⟶ D} {u : A ⟶ E} {v : E ⟶ D}
    (e : f ≫ g = u ≫ v) (hg : IsIso g) (hu : IsIso u) (hv : IsIso v) : IsIso f := by
  have : IsIso (f ≫ g) := e.symm ▸ (by infer_instance : IsIso (u ≫ v))
  exact IsIso.of_isIso_comp_right _ g

lemma iso_pull_unit
    [QcSepScheme P] [QcSepScheme T] [QcSepScheme X] [QcSepScheme Y]
    (sq : IsPullback a b f g) (hg : Flat g) {M : QC Y}
    (h : IsIso ((pullPushAdj b).unit.app ((pull g).obj M))) :
    IsIso ((pull g).map ((pullPushAdj f).unit.app M)) := by
  exact finish (unit_pullPushMap sq.toCommSq M)
    (isIso_pullPushMap_flat (shortOver _) sq (shortOver _) hg) h
    (inferInstanceAs (IsIso ((push b).map (pullComm sq.toCommSq M).inv)))

end QC
end OAI.NumberTheory.Langlands.AG

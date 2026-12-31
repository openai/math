module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
public import OAI.NumberTheory.Langlands.RingHom.Explicit
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Markings and components of levels
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open Langlands

open Langlands.WeilDegree _root_.NumberField

open _root_.Topology Function
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    (r : W →ₜ* G)

local notation "C" => Subgroup.connectedComponentOfOne G

lemma ConnectedConj.refl (x : G) : ConnectedConj x x :=
  ⟨1, (C).one_mem, by simp⟩

lemma ConnectedConj.symm {x y : G} : ConnectedConj x y → ConnectedConj y x := by
  rintro ⟨t, ht, rfl⟩
  exact ⟨_, (C).inv_mem ht, by group⟩

lemma ConnectedConj.trans {x y z : G} :
    ConnectedConj x y → ConnectedConj y z → ConnectedConj x z := by
  rintro ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩
  exact ⟨_, (C).mul_mem hs ht, by group⟩

lemma component_le_open (U : Subgroup G) (h : IsOpen (U : Set G)) : C ≤ U :=
  (IsClopen.connectedComponent_subset ⟨U.isClosed_of_isOpen h, h⟩ U.one_mem)

omit [IsTopologicalGroup G] in
lemma map_open [T2Space G] (hr : Surjective r)
    (U : Subgroup W) (hU : IsOpen (U : Set W)) (hk : r.toMonoidHom.ker ≤ U) :
    IsOpen (U.map r.toMonoidHom : Set G) := by
  apply (r.continuous.isClosedMap.isQuotientMap r.continuous hr).isOpen_preimage.mp
  change IsOpen ((U.map r.toMonoidHom).comap r.toMonoidHom : Set W)
  rw [Subgroup.comap_map_eq_self hk]
  exact hU

omit [IsTopologicalGroup G] in
lemma component_of_gal_eq [ComponentArtin W] (a b : W)
    (h : GalCompact.gal W a = GalCompact.gal W b) :
    r a / r b ∈ connectedComponent (1 : G) := by
  have : a / b ∈ Subgroup.connectedComponentOfOne W := by
    rw [← ComponentArtin.ker_eq]
    simp [h]
  simpa using r.continuous.mapsTo_connectedComponent 1 this

lemma exists_field_kf [ComponentArtin W] (U : Subgroup W) (hU : IsOpen (U : Set W)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e : ClosureHom ℚ F),
      (KF W e).toSubgroup = U := by
  let g := GalCompact.gal W
  have hk : g.toMonoidHom.ker ≤ U := by
    dsimp only [g]
    rw [ComponentArtin.ker_eq]
    exact component_le_open _ hU
  obtain ⟨F, _, e, he, h⟩ := ClosureHom.exists_range
    ⟨_, map_open g (GalCompact.gal_surjective _) U hU hk⟩
  let := e.base.toAlgebra
  have : Module.Finite ℚ F := he
  let := NumberField.of_module_finite ℚ F
  refine ⟨F, _, inferInstance, e, ?_⟩
  have eq : (KF W e).toSubgroup = e.range.comap g.toMonoidHom :=
    Subgroup.ext fun x => mem_KF _ _ _
  rw [eq]
  rw [h]
  exact Subgroup.comap_map_eq_self hk

-- Change group context for Lie variable
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsCompactLie H] (q : W →ₜ* H)

lemma component_isOpen : IsOpen (connectedComponent (1 : H)) := by
  have := IsMatrixLie.locallyPathConnectedSpace H
  exact isOpen_connectedComponent

theorem exists_componentField [ComponentArtin W] :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e : ClosureHom ℚ F),
      ComponentField q e := by
  obtain ⟨F, _, _, e, h⟩ := exists_field_kf
    ((Subgroup.connectedComponentOfOne H).comap q.toMonoidHom)
    (component_isOpen.preimage q.continuous)
  refine ⟨F, _, inferInstance, e, fun w => ?_⟩
  change w ∈ (KF W e).toSubgroup ↔ _
  rw [h]
  rfl
end

lemma normal_component : (C).Normal := by
  constructor
  intro x hx t
  have hc : Continuous (fun y : G => t * y * t⁻¹) := by fun_prop
  change _ ∈ connectedComponent (1 : G)
  simpa using hc.mapsTo_connectedComponent 1 hx

theorem ComponentField.galois {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (h : ComponentField r e) : e.base.IsGalois := by
  apply (e.normal_range_iff e.finite).mp
  let g := (GalCompact.gal W).toMonoidHom
  have hg : Surjective g := GalCompact.gal_surjective W
  apply (Subgroup.normal_comap_iff_of_surjective hg).mp
  have eq : e.range.comap g = (C).comap r.toMonoidHom :=
    Subgroup.ext fun x => (mem_KF _ _ _).symm.trans (h x)
  rw [eq]
  exact Subgroup.Normal.comap normal_component _

lemma component_le_image [T2Space G] (hr : Surjective r)
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (hk : ∀ w, r w = 1 → w ∈ KF W e) :
    C ≤ (KF W e).toSubgroup.map r.toMonoidHom := by
  apply component_le_open
  exact map_open r hr _ (KF W e).isOpen' (fun _ hx => hk _ hx)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

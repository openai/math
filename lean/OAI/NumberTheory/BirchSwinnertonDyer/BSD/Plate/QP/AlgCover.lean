module
public import OAI.NumberTheory.BirchSwinnertonDyer.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.Sheets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.RET
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positive

/-!
# Pointed algebraic covers

Fundamental group criterion for lifting and realization.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Common
open scoped Analytic

namespace BSD.Plate.QP

attribute [local instance] PathConnectedSpace.of_locallyPathConnectedSpace
variable {k : Type} [Field k] {X Y Z : QP k} {σ : k →+* ℂ}
  {u : X ⟶ Z} {v : Y ⟶ Z}
  {x : X.space.pt σ} {y : Y.space.pt σ} {z : Z.space.pt σ}

/-- Image of fundamental group at a complex point. -/
abbrev Hom.sheetGroup (u : X ⟶ Z) (h : u.hom.app σ x = z) :=
  loopSub (u.hom.continuous_app σ) h

lemma mem_sheetGroup_iff (hu : u.hom.IsEtCover)
    (hx : u.hom.app σ x = z) (γ) :
    γ ∈ u.sheetGroup hx ↔
      (hu.top σ).isCoveringMap.monodromy γ ⟨x,hx⟩ = ⟨x,hx⟩ :=
  ((hu.top σ).isCoveringMap.monodromy_eq_self_iff γ ⟨x,hx⟩).symm


lemma sheetGroup_le {a : X ⟶ Y} (ha : a ≫ v = u) (hax : a.hom.app σ x = y)
    (hx : u.hom.app σ x = z) (hy : v.hom.app σ y = z) :
    u.sheetGroup hx ≤ v.sheetGroup hy :=
  loopSub_le_of_comp (a.hom.continuous_app σ) _ _ hax hy hx (by subst u; rfl)

lemma sheetGroup_finiteIndex (hu : u.hom.IsEtCover)
    (hx : u.hom.app σ x = z) : (u.sheetGroup hx).FiniteIndex :=
  (hu.top σ).isCoveringMap.loopSub_finiteIndex hx ((hu.top σ).finite z)

lemma sheetGroup_index [PreconnectedSpace (X.space.pt σ)]
    (hu : u.hom.IsEtCover) (hx : u.hom.app σ x = z) :
    (u.sheetGroup hx).index = Nat.card (u.hom.app σ ⁻¹' {z}) := by
  have : ConnectedSpace (X.space.pt σ) := ⟨⟨x⟩⟩
  exact (hu.top σ).isCoveringMap.loopSub_index hx


lemma sheetGroup_eq_of_index [ConnectedSpace (Z.space.pt σ)]
    (hu : u.hom.IsEtCover) (hx : u.hom.app σ x = z)
    (H : Subgroup (FundamentalGroup (Z.space.pt σ) z))
    (le : u.sheetGroup hx ≤ H)
    (hs : Nat.card (u.hom.app σ ⁻¹' {z}) ≤ H.index) :
    ConnectedSpace (X.space.pt σ) ∧ u.sheetGroup hx = H := by
  obtain ⟨_,h⟩ := (hu.top σ).isCoveringMap.loopSub_eq_of_index hx
    ((hu.top σ).finite z) H le hs
  exact ⟨inferInstance,h⟩

lemma lift_ext_cover [PreconnectedSpace (X.space.pt σ)]
    (hv : v.hom.IsEtCover) (x : X.space.pt σ) {a b : X ⟶ Y}
    (he : a ≫ v = b ≫ v) (h : a.hom.app σ x = b.hom.app σ x) : a = b :=
  hom_ext (Sch.hom_ext_complex (σ := σ) (congrFun
    ((hv.top σ).isCoveringMap.eq_of_comp_eq (a.hom.continuous_app σ)
      (b.hom.continuous_app σ)
      (congrArg (fun t ↦ t.hom.app σ) he) x h)))


variable [IsAlgClosed k]

lemma lift_of_sheetGroup_le [PreconnectedSpace (X.space.pt σ)]
    (hv : v.hom.IsEtCover)
    (hx : u.hom.app σ x = z) (hy : v.hom.app σ y = z)
    (h : u.sheetGroup hx ≤ v.sheetGroup hy) :
    ∃ a : X ⟶ Y, a ≫ v = u ∧ a.hom.app σ x = y := by
  have : ConnectedSpace (X.space.pt σ) := ⟨⟨x⟩⟩
  obtain ⟨f,hf,hg,hx'⟩ := (hv.top σ).isCoveringMap.lift_of_loopSub_le
    (u.hom.continuous_app σ) hx hy h
  obtain ⟨a,ha,rfl⟩ := hv.full σ u.hom f hf (congrFun hg)
  exact ⟨⟨a⟩,hom_ext ha,hx'⟩

lemma iso_of_sheetGroup_eq [PreconnectedSpace (X.space.pt σ)]
    [PreconnectedSpace (Y.space.pt σ)]
    (hu : u.hom.IsEtCover) (hv : v.hom.IsEtCover)
    (hx : u.hom.app σ x = z) (hy : v.hom.app σ y = z)
    (h : u.sheetGroup hx = v.sheetGroup hy) :
    ∃ a : X ≅ Y, a.hom ≫ v = u ∧ a.hom.hom.app σ x = y := by
  obtain ⟨a,ha,rfl⟩ := lift_of_sheetGroup_le hv hx hy h.le
  obtain ⟨b,hb,hx'⟩ := lift_of_sheetGroup_le hu hy hx h.ge
  exact ⟨⟨a,b,
    lift_ext_cover hu x (by rw [Category.assoc,hb,ha,Category.id_comp]) hx',
    lift_ext_cover hv _ (by simp [ha,hb]) (congrArg (a.hom.app σ) hx')⟩,ha,rfl⟩



lemma isIso_of_sheetGroup_top [PreconnectedSpace (X.space.pt σ)]
    [PreconnectedSpace (Z.space.pt σ)]
    (hu : u.hom.IsEtCover)
    (hx : u.hom.app σ x = z) (h : u.sheetGroup hx = ⊤) : IsIso u := by
  obtain ⟨a,ha,he⟩ := lift_of_sheetGroup_le (u := 𝟙 Z) (x := z)
    hu rfl hx (by rw [h]; exact le_top)
  exact ⟨a,
    lift_ext_cover hu x (by simp [ha])
      ((congrArg (a.hom.app σ) hx).trans he),
    ha⟩

/-- Every finite cover, QP version. -/
lemma exists_etCover (Z : QP k) (σ : k →+* ℂ) {T : Type} [TopologicalSpace T]
    (p : T → Z.space.pt σ) (hp : IsFiniteCover p) :
    ∃ (X : QP k) (u : X ⟶ Z), u.hom.IsEtCover ∧
      ∃ h : X.space.pt σ ≃ₜ T, p ∘ h = u.hom.app σ := by
  obtain ⟨Y,u,⟨_,_⟩,h,e⟩ := Z.space.exists_etCover σ p hp
  let X := Z.ofSmooth u inferInstance inferInstance (Z.qp.of_affineHom u)
  exact ⟨X,⟨u⟩,⟨by assumption, by assumption⟩,h,e⟩


lemma realizeSheet [ConnectedSpace (Z.space.pt σ)]
    (H : Subgroup (FundamentalGroup (Z.space.pt σ) z)) [H.FiniteIndex] :
    ∃ (X : QP k) (u : X ⟶ Z), u.hom.IsEtCover ∧ ConnectedSpace (X.space.pt σ) ∧
      ∃ x : X.space.pt σ, ∃ h : u.hom.app σ x = z, u.sheetGroup h = H := by
  obtain ⟨E,_,_,p,hp,⟨y,hy⟩,e⟩ := exists_finiteCover_of_subgroup H
  obtain ⟨X,u,hu,h,he⟩ := Z.exists_etCover σ p hp
  obtain ⟨x,rfl⟩ := h.surjective y
  have hx : u.hom.app σ x = z := by rw [← he]; exact hy
  refine ⟨X,u,hu,h.symm.surjective.connectedSpace h.symm.continuous,x,hx,?_⟩
  refine (loopSub_homeo h hp.isCoveringMap.continuous
    (u.hom.continuous_app σ) he hx hy).trans ?_
  ext γ
  exact (hp.isCoveringMap.monodromy_eq_self_iff γ ⟨h x,hy⟩).symm.trans (e γ)


omit [IsAlgClosed k]

abbrev Hom.sheetMap (u : X ⟶ Z) (h : u.hom.app σ x = z) :=
  loopPush (u.hom.continuous_app σ) h

lemma sheetMap_injective (hu : u.hom.IsEtCover) (hx : u.hom.app σ x = z) :
    Function.Injective (u.sheetMap hx) :=
  (hu.top σ).isCoveringMap.loopPush_injective hx

lemma map_sheetGroup {a : X ⟶ Y} (ha : a ≫ v = u)
    (hax : a.hom.app σ x = y)
    (hx : u.hom.app σ x = z) (hy : v.hom.app σ y = z) :
    (a.sheetGroup hax).map (v.sheetMap hy) = u.sheetGroup hx :=
  loopSub_comp_of_eq _ _ _ hax hy hx (by subst u; rfl)

lemma comap_sheetGroup (hv : v.hom.IsEtCover) {a : X ⟶ Y} (ha : a ≫ v = u)
    (hax : a.hom.app σ x = y)
    (hx : u.hom.app σ x = z) (hy : v.hom.app σ y = z) :
    (u.sheetGroup hx).comap (v.sheetMap hy) = a.sheetGroup hax := by
  rw [← map_sheetGroup ha hax hx hy, Subgroup.comap_map_eq_self_of_injective
    (sheetMap_injective hv hy)]

lemma etCover_of_comp (hu : u.hom.IsEtCover) (hv : v.hom.IsEtCover) {a : X ⟶ Y}
    (ha : a ≫ v = u) : a.hom.IsEtCover :=
  Sch.NatHom.IsEtCover.of_comp (by subst u; exact hu) hv


end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer

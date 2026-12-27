module

import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Clopen subsets and full faithfulness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Topology

namespace BSD.Common.Sch
open scoped Analytic

variable {k K : Type} [Field k] [Field K]

lemma fiber_unique_bcProj (X : Sch k) (σ : k →+* K) (x : X.pt (.id k))
    (y z : (X.bc σ).scheme.left)
    (hy : X.bcProj σ y = X.support x) (hz : X.bcProj σ z = X.support x) : y = z := by
  obtain ⟨p,hp,hp'⟩ := (X.isPullback_bc σ).exists_lift (spMap σ ≫ X.probe x) (𝟙 _)
    (by rw [Category.assoc, probe_over, spMap_id, Category.comp_id, Category.id_comp])
  have h : IsPullback p (spMap σ) (X.bcProj σ) (X.probe x) := by
    apply IsPullback.of_right _ hp (X.isPullback_bc σ).flip
    rw [hp', probe_over, spMap_id]
    exact .of_id_fst
  obtain ⟨a,rfl,_⟩ := Scheme.exists_preimage_of_isPullback h _ _ hy
  obtain ⟨b,rfl,_⟩ := Scheme.exists_preimage_of_isPullback h _ _ hz
  exact congrArg p (Subsingleton.elim a b)

lemma preconnected_bc_algClosed [IsAlgClosed k] (X : Sch k)
    [LocallyOfFiniteType X.scheme.hom] [PreconnectedSpace X.scheme.left]
    (σ : k →+* K) : PreconnectedSpace (X.bc σ).scheme.left := by
  let p := X.bcProj σ
  have hs : Function.Surjective p :=
    have : Surjective p := (X.fpqc_bcProj (ff_field σ)).1.1
    p.surjective
  have : UniversallyOpen p :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ).flip inferInstance
  constructor
  intro U V huo hvo huv hune hvne
  have hu := p.isOpenMap _ huo
  have hv := p.isOpenMap _ hvo
  have ne := isPreconnected_univ _ _ hu hv
    (by
      rw [← Set.image_union]; rintro x _; obtain ⟨y,rfl⟩ := hs x
      exact ⟨y, huv (Set.mem_univ y), rfl⟩)
    (by simpa using hune) (by simpa using hvne)
  rw [Set.univ_inter] at ne
  obtain ⟨_, ⟨⟨y, hy, ey⟩, ⟨z,hz,ez⟩⟩, x, rfl⟩ :=
    dense_support.inter_open_nonempty _ (hu.inter hv) ne
  obtain rfl := X.fiber_unique_bcProj σ x _ _ ey ez
  exact ⟨_, True.intro, hy, hz⟩

lemma connected_bc_algClosed [IsAlgClosed k] (X : Sch k)
    [LocallyOfFiniteType X.scheme.hom] [ConnectedSpace X.scheme.left]
    (σ : k →+* K) : ConnectedSpace (X.bc σ).scheme.left := by
  have : Surjective (X.bcProj σ) := (X.fpqc_bcProj (ff_field σ)).1.1
  have := X.preconnected_bc_algClosed σ
  exact { toNonempty := (X.bcProj σ).surjective.nonempty }
-- Repeated from `Common.component_open` (avoid larger dependency).
private lemma component_open_ET {X : Scheme.{0}} [IsLocallyNoetherian X] (x : X) :
    IsOpen (connectedComponent x) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rw [connectedComponent_eq hy]
  obtain ⟨i,z,rfl⟩ := X.affineCover.exists_eq y
  have : AlgebraicGeometry.IsNoetherian (X.affineCover.X i) := {}
  exact ⟨_, (X.affineCover.f i).continuous.image_connectedComponent_subset z,
    (X.affineCover.f i).isOpenMap _ (SmoothIntegral.clopen_component z).isOpen,
    z, mem_connectedComponent, rfl⟩


section Clopen

variable [IsAlgClosed k] (X : Sch k) [LocallyOfFiniteType X.scheme.hom]

lemma connected_pt_algClosed [ConnectedSpace X.scheme.left] (σ : k →+* ℂ) :
    ConnectedSpace (X.pt σ) := by
  have : LocallyOfFiniteType (X.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
  have := X.connected_bc_algClosed σ
  exact (X.bc σ).connected_complex

lemma component_iff_support (σ : k →+* ℂ) (x y : X.pt σ) :
    y ∈ connectedComponent x ↔ X.support y ∈ connectedComponent (X.support x) := by
  refine ⟨fun h => (X.continuous_support σ).mapsTo_connectedComponent _ h, ?_⟩
  intro hy
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  let P : X.OpenSub := OpenSub.ofOpens ⟨_, component_open_ET (X.support x)⟩
  have e : (P.opens : Set X.scheme.left) = connectedComponent (X.support x) := by
    rw [OpenSub.opens_ofOpens]
    rfl
  have : LocallyOfFiniteType P.obj.scheme.hom := by
    rw [← Over.w P.ι.scheme]; infer_instance
  have : ConnectedSpace P.obj.scheme.left := by
    rw [P.ι.scheme.left.isOpenEmbedding.isEmbedding.toHomeomorph.connectedSpace_iff,
      ← isConnected_iff_connectedSpace, P.range_ι, e]
    exact isConnected_connectedComponent
  have := P.obj.connected_pt_algClosed σ
  have hpx : P.contains x := by
    rw [P.contains_local]
    exact e.ge mem_connectedComponent
  have hpy := (P.contains_local y).mpr (e.ge hy)
  exact (isPreconnected_range (P.ι.continuous_app σ)).subset_connectedComponent
    (show x ∈ _ from ⟨⟨x,hpx⟩,rfl⟩) ⟨⟨y,hpy⟩,rfl⟩

lemma exists_clopen (σ : k →+* ℂ) {s : Set (X.pt σ)} (hs : IsClopen s) :
    ∃ P : X.OpenSub, IsClosed (P.opens : Set X.scheme.left) ∧
      ∀ x : X.pt σ, P.contains x ↔ x ∈ s := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  let S : Set X.scheme.left := {z | ∃ x ∈ s, z ∈ connectedComponent (X.support x)}
  have e (x y : X.scheme.left) (h : y ∈ connectedComponent x) : x ∈ S ↔ y ∈ S := by
    constructor
    · rintro ⟨z,hz,hx⟩
      exact ⟨z,hz,by rw [connectedComponent_eq hx]; exact h⟩
    · rintro ⟨z,hz,hy⟩
      exact ⟨z,hz,by rw [connectedComponent_eq hy, ← connectedComponent_eq h]; exact mem_connectedComponent⟩
  have op : IsOpen S := isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨_,fun _ hy => (e x _ hy).mp hx, component_open_ET x, mem_connectedComponent⟩
  refine ⟨OpenSub.ofOpens ⟨S,op⟩, ?_, fun x => ?_⟩
  · rw [OpenSub.opens_ofOpens, ← isOpen_compl_iff]
    exact isOpen_iff_forall_mem_open.mpr fun x hx =>
      ⟨_,fun _ hy hz => hx ((e x _ hy).mpr hz), component_open_ET x, mem_connectedComponent⟩
  · rw [OpenSub.contains_local, OpenSub.opens_ofOpens]
    exact ⟨fun ⟨z,hz,hx⟩ => hs.connectedComponent_subset hz
        ((X.component_iff_support σ z x).mpr hx),
      fun hx => ⟨x,hx,mem_connectedComponent⟩⟩

lemma component_contains_point (σ : k →+* ℂ) (x : X.pt σ) :
    ∃ y : X.pt (.id k), X.map σ rfl y ∈ connectedComponent x := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  obtain ⟨_,hx,y,rfl⟩ := dense_support.inter_open_nonempty _ (component_open_ET (X.support x))
    ⟨_,mem_connectedComponent⟩
  exact ⟨y, by rw [component_iff_support, support_map]; exact hx⟩

end Clopen

namespace NatHom

variable {X Y Z : Sch k} [LocallyOfFiniteType X.scheme.hom]

lemma lift_section_clopen (u : Y ⟶ X) [Etale u.scheme.left]
    (σ : k →+* ℂ) (p : X.pt σ → Y.pt σ) (h : ∀ x, u.app σ (p x) = x)
    (P : Y.OpenSub) (hP : ∀ y, P.contains y ↔ y ∈ Set.range p) :
    ∃ v : X ⟶ Y, v ≫ u = 𝟙 X ∧ v.app σ = p := by
  have fix (z : P.obj.pt σ) : p (u.app σ z.1) = z.1 := by
    obtain ⟨x,e⟩ := (hP _).mp z.2
    rw [← e,h]
  have : Etale (P.ι ≫ u).scheme.left := by rw [scheme_comp,Over.comp_left]; infer_instance
  have : IsIso (P.ι ≫ u) := isIso_of_etale_bijective _ (σ := σ)
    ⟨fun x y e => Subtype.ext ((fix x).symm.trans ((congrArg p e).trans (fix y))),
      fun x => ⟨⟨p x,(hP _).mpr ⟨x,rfl⟩⟩, h x⟩⟩
  let v := inv (P.ι ≫ u) ≫ P.ι
  have hv : v ≫ u = 𝟙 X := by rw [show v = _ from rfl, Category.assoc, IsIso.inv_hom_id]
  refine ⟨v,hv, funext fun x => ?_⟩
  exact (fix _).symm.trans (congrArg p congr($(hv).app σ x))

theorem IsEtCover.lift_section [IsAlgClosed k] [IsSeparated X.scheme.hom]
    {u : Y ⟶ X} (hu : u.IsEtCover)
    (σ : k →+* ℂ) (p : X.pt σ → Y.pt σ) (hp : Continuous p)
    (h : ∀ x, u.app σ (p x) = x) :
    ∃ v : X ⟶ Y, v ≫ u = 𝟙 X ∧ v.app σ = p := by
  obtain ⟨_,_⟩ := hu
  have : IsSeparated Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have := Y.t2Space_pt σ
  have ho : IsOpen (Set.range p) := by
    have hl : IsLocalHomeomorph p := by
      refine IsLocalHomeomorph.of_comp ?_ (u.isLocalHomeomorph_app σ) hp
      rw [show u.app σ ∘ p = id from funext h]
      exact (Homeomorph.refl _).isLocalHomeomorph
    exact hl.isOpenMap.isOpen_range
  have hc : IsClosed (Set.range p) := by
    convert isClosed_eq (hp.comp (u.continuous_app σ)) continuous_id using 1
    ext y
    exact ⟨by rintro ⟨x,rfl⟩; exact congrArg p (h x), fun e => ⟨_,e⟩⟩
  obtain ⟨P,-,e⟩ := Y.exists_clopen σ ⟨hc,ho⟩
  exact lift_section_clopen u σ p h P e

theorem IsEtCover.full [IsAlgClosed k] [IsSeparated X.scheme.hom]
    {u : Z ⟶ Y} (hu : u.IsEtCover)
    (σ : k →+* ℂ) (v : X ⟶ Y) (p : X.pt σ → Z.pt σ) (hp : Continuous p)
    (h : ∀ x, u.app σ (p x) = v.app σ x) :
    ∃ w : X ⟶ Z, w ≫ u = v ∧ w.app σ = p := by
  let q : X.pt σ → (fiberProd u v).pt σ := fun x => ⟨(p x, x), h x⟩
  have sq := fiberSquare u v
  obtain ⟨w,hw,e⟩ := (hu.of_ptPullback sq).lift_section σ q
    (sq.continuous_iff.mpr ⟨hp,continuous_id⟩) (fun _ => rfl)
  refine ⟨w ≫ fiberFst u v, ?_, ?_⟩
  · rw [Category.assoc, sq.w, ← Category.assoc, hw, Category.id_comp]
  · funext x; rw [comp_app, e]; rfl

end NatHom

lemma hom_ext_complex {X Y : Sch k} [Smooth X.scheme.hom]
    [LocallyOfFiniteType Y.scheme.hom] [IsSeparated Y.scheme.hom]
    {u v : X ⟶ Y} {σ : k →+* ℂ} (h : ∀ x, u.app σ x = v.app σ x) :
    u = v := by
  apply bc_injective_ff (ff_field σ)
  have : Smooth (X.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
  have : LocallyOfFiniteType (Y.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (Y.isPullback_bc σ) inferInstance
  have : IsSeparated (Y.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (Y.isPullback_bc σ) inferInstance
  have := SmoothIntegral.reduced (X.bc σ).scheme.hom
  exact hom_ext_ac h

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer

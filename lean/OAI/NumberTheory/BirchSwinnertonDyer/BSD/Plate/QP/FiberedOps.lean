module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
public import OAI.NumberTheory.BirchSwinnertonDyer.Trivial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
import OAI.NumberTheory.BirchSwinnertonDyer.Top

/-!
# Composites of fibered families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false
open AlgebraicGeometry _root_.Topology Topology TopologicalSpace

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {B C : Type} [TopologicalSpace B] [TopologicalSpace C]

namespace Plate.QP

variable {X Y : QP R} {σ : Param R B} {τ : Param k B}

lemma Fibered.trivialize [ContractibleSpace B] [MetrizableSpace B]
    (h : X.Fibered σ) (b : B) :
    ∃ e : X.space.total σ ≃ₜ B × X.space.pt (σ b),
      (∀ x, (e x).1 = x.1) ∧ ∀ y, e ⟨b,y⟩ = (b,y) := by
  obtain ⟨e,he,w⟩ := (IsBundle.isProduct h).exists_trivialization b
  let i := X.space.inclHomeo σ b
  refine ⟨e.trans (.prodCongr (.refl _) i.symm),he, fun y => ?_⟩
  change ((e (i y)).1, i.symm (e (i y)).2) = _
  rw [w]
  exact Prod.ext rfl (i.symm_apply_apply y)

lemma Fibered.exists_contractible_mem [ContractibleSpace B] [MetrizableSpace B]
    (h : X.Fibered σ) (x : X.space.total σ) : ∃ s ∈ 𝓝 x, ContractibleSpace s := by
  obtain ⟨e,_⟩ := h.trivialize x.1
  obtain ⟨s,hx,hs,hc⟩ := (OpenLC.basis (e x).2).ex_mem
  refine ⟨_, ((continuous_snd.comp e.continuous).continuousAt (hs.mem_nhds hx)), ?_⟩

  have : ContractibleSpace (Set.univ : Set B) := (Homeomorph.Set.univ B).contractibleSpace
  exact ((e.subtype (fun _ => ⟨fun hx => ⟨True.intro,hx⟩, And.right⟩)).trans
    (Homeomorph.Set.prod Set.univ s)).contractibleSpace

/-- Fibered composition on a contractible parameter. -/
lemma Fibered.of_total [ContractibleSpace B] [MetrizableSpace B]
    (h : Y.Fibered σ) (u : X ⟶ Y) (hu : IsBundle (u.hom.total σ)) :
    X.Fibered σ :=
  IsProduct.isBundle (hu.homotopyStable.isProduct_comp
    (IsBundle.isProduct h) (.refl hu.continuous))

lemma Threaded.of_total (h : Y.Threaded σ) (u : X ⟶ Y)
    (hu : ∀ (A : Type) [TopologicalSpace A] [MetrizableSpace A] [ContractibleSpace A]
      (g : A → B) (hg : Continuous g), IsBundle (u.hom.total (σ.pull g hg))) :
    X.Threaded σ :=
  fun _ _ _ _ g hg => (h g hg).of_total u (hu _ g hg)

lemma Threaded.of_bundle (h : Y.Threaded σ) (u : X ⟶ Y)
    (hu : IsBundle (u.hom.total σ)) : X.Threaded σ :=
  h.of_total u (fun _ _ _ _ g hg => hu.pull (u.hom.topPB_pullTotal σ g hg))


section Along

variable {A : QP k} (p : A.space.PointMap R)

lemma isBundle_total_projAlong (hx : X.Fibered (p.paramTotal τ)) :
    IsBundle ((X.projAlong p).hom.total τ) :=
  IsBundle.pull hx (.of_isHomeomorph (X.space.continuous_projTotal _)
    (X.space.alongTotal p τ).isHomeomorph .id (fun _ => rfl))

lemma Threaded.along (hx : X.Threaded (p.paramTotal τ)) (ha : A.Threaded τ) :
    (X.along p).Threaded τ :=
  ha.of_total (X.projAlong p) fun _ _ _ _ g hg =>
    isBundle_total_projAlong p ((hx.of_eq _
      (A.space.pullTotal τ g hg) (fun _ => rfl) (A.space.continuous_pullTotal τ g hg)).fibered_of_cover
      (ha g hg).exists_contractible_mem)

lemma Woven.along (hx : X.Woven) (ha : A.Woven) : (X.along p).Woven :=
  woven_iff.mpr ((hx.threaded _).along p (ha.threaded _))

lemma Woven.restrict (hx : X.Woven) (a : k →+* R) (ha : a.Smooth) (h : (spec a ha).Woven) :
    (X.restrict a ha).Woven :=
  hx.along _ h

end Along


section Cover

variable (u : X ⟶ Y) [IsProper u.hom.scheme.left] [Etale u.hom.scheme.left]

lemma Hom.isFiniteCover_total (σ : Param R B) : IsFiniteCover (u.hom.total σ) := by
  let η := Param.universal R
  have h : IsFiniteCover (u.hom.total η) :=
    IsFiniteCover.of_proper (u.hom.isProperMap_total η) (u.hom.isLocalHomeomorph_total η)
  exact h.pull (u.hom.topPB_mapTotal σ (.id ℂ) (fun _ => rfl) σ.continuous_val continuous_id)

include u

lemma Fibered.cover [OpenLC B] (hy : Y.Fibered σ) : X.Fibered σ :=
  IsBundle.comp_cover (q := Y.space.projTotal σ) hy (u.isFiniteCover_total σ).isCoveringMap

lemma Threaded.cover (hy : Y.Threaded σ) : X.Threaded σ :=
  hy.of_bundle u (u.isFiniteCover_total _).isBundle

lemma Woven.cover (hy : Y.Woven) : X.Woven :=
  woven_iff.mpr ((hy.threaded _).cover u)

end Cover

end Plate.QP
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

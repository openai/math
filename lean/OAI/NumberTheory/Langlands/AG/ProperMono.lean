module

public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

import OAI.NumberTheory.Langlands.AG.ImageCover
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Radicial
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Space.PointValues

/-! # Perfect-local universally closed morphisms injective on perfect fields -/

public section
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

lemma affine_ptInj [IsScheme X] {f : X ⟶ Spec A} (hc : IsClosedMap (ptMap f))
    (hi : Function.Injective (ptMap f)) : IsAffine X := by
  refine Affine.isAffine (f := f) ?_ (.spec _)
  refine TargetLocal.of_image_closed Affine (fun h => h.affine) (relZariski f)
    hc.isClosed_range fun t => ?_
  obtain ⟨c,ht⟩ := Chart.cover t
  let U := (ptMap f '' c.rangeᶜ)ᶜ
  let j := ((Spec A).onSet U).ι
  have hj : OpenImm j := openImm_onSet (hc _ c.isOpen_range.isClosed_compl).isOpen_compl
  have er : Set.range (ptMap j) = U := range_ptMap_onSet U
  have e : Set.range (ptMap c.ι) = ptMap f ⁻¹' Set.range (ptMap j) := by
    rw [er,c.range_ptMap]
    unfold U
    rw [Set.preimage_compl,Set.preimage_image_eq _ hi,compl_compl]
  obtain ⟨g,sq⟩ := c.openImm.exists_isPullback hj e
  refine ⟨_,j,hj,e.le (by rw [c.range_ptMap]; exact ht),
    BaseStable.factor Affine sq ?_ (pb.isPullback ..) (𝟙 _) (Category.id_comp _)⟩
  exact Affine.of_comp ((IsAffine.spec _).affine (.spec _) _) hj.separated

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

lemma injective_ptMap_perfect {f : X ⟶ Y}
    (h : ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p],
      Function.Injective (f.app (A := CommAlgCat.of k K))) :
    Function.Injective (ptMap f) := by
  intro x y e
  obtain ⟨z,rfl,rfl⟩ := (pb.isPullback f f).exists_pt _ _ e
  obtain ⟨_,_,_,_,_,a,rfl⟩ := pointPerfect p z
  exact congrArg (fun x => point x ⊥) (h _ a.2)

private lemma closed_spec [PerfectRing A p] [IsReduced B] (φ : A ⟶ B)
    (hc : UniversallyClosed (Spec.map φ))
    (h : ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p],
      Function.Injective ((Spec.map φ).app (A := CommAlgCat.of k K))) :
    ClosedImm (Spec.map φ) := by
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B :=
    ⟨(integralMap_spec _).mp (hc.integralMap (affine_spec _))⟩
  refine (closedImm_spec φ).mpr (surjective_radicial p ?_)

  intro K _ _ u v
  let := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  let C := CommAlgCat.of k K
  let r (u : B →ₐ[A] K) : B ⟶ C := CommAlgCat.ofHom {
    u.toRingHom with
    commutes' := fun x => by rw [← φ.hom.commutes]; exact u.commutes _
  }
  obtain ⟨L,_,_,_,_,ρ,-⟩ := residuePerfect p (⊥ : PrimeSpectrum C)
  have e : r u ≫ ρ = r v ≫ ρ := by
    apply h L
    rw [Spec.map_app, Spec.map_app, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun x => (u.commutes x).trans (v.commutes x).symm
  apply AlgHom.ext
  intro b
  have inj : Function.Injective ρ.hom :=
    (show K →+* L from ρ.hom.toRingHom).injective
  exact inj (congrArg (fun a => a.hom b) e)

variable [PerfectRing k p]

private lemma closed_affine [PerfectLocal p X] [IsScheme X] [PerfectRing A p]
    {f : X ⟶ Spec A} (hc : UniversallyClosed f)
    (h : ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p],
      Function.Injective (f.app (A := CommAlgCat.of k K))) :
    ClosedImm f := by
  obtain ⟨B,⟨e⟩⟩ := affine_ptInj hc.isClosedMap (injective_ptMap_perfect p h)
  have : PerfectLocal p (Spec B) := (ZarEquiv.of_iso e.inv).perfectLocal p
  have : PerfectRing B p := (isPerfect_spec p B).mp (PerfectLocal.isPerfect p)
  have : IsReduced B := presentation_reduced_ring B p
  have t : ClosedImm (e.hom ≫ f) := by
    let φ : A ⟶ B := (e.hom ≫ f).app (𝟙 B)
    have he : Spec.map φ = e.hom ≫ f := ofPoint_app_id _
    rw [← he]
    refine closed_spec p φ ?_ ?_
    · rw [he]
      exact (ClosedImm.of_isIso _).universallyClosed.comp hc
    · rw [he]
      exact fun K _ _ _ _ => (h K).comp (app_injective e.hom)
  rw [← e.inv_hom_id_assoc f]
  exact (ClosedImm.of_isIso _).comp t


variable [PerfectLocal p X] [PerfectLocal p Y] {f : X ⟶ Y}

lemma PerfectLocal.closedImm_of_injective (hr : Representable f) (hc : UniversallyClosed f)
    (h : ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p],
      Function.Injective (f.app (A := CommAlgCat.of k K))) :
    ClosedImm f := by
  let I := Σ A : CommAlgCat.{0} k, Y (core p A)
  let a (i : I) := ofPoint i.2
  have hz : ZarJoint a := fun _ x =>
    ((PerfectLocal.zarEquiv (p := p)).surj x).mono (by
      rintro B _ ⟨y,e⟩
      exact ⟨⟨B,y⟩, core.proj ..,e⟩)
  refine TargetLocal.of_joint ClosedImm hr.relZariski hz (fun i => ?_)
  have : IsScheme (pb f (a i)) := hr (pb.isPullback ..)
  refine closed_affine p (hc.pb_snd _) ?_
  rintro K _ _ _ _ ⟨⟨x,z⟩,ex⟩ ⟨⟨y,w⟩,ey⟩ e
  obtain rfl : z = w := e
  obtain rfl := h K (ex.trans ey.symm)
  rfl

lemma PerfectLocal.isIso_of_bijective (hr : Representable f) (hc : UniversallyClosed f)
    (h : ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p],
      Function.Bijective (f.app (A := CommAlgCat.of k K))) :
    IsIso f := by
  have hi := closedImm_of_injective p hr hc fun K _ _ _ _ => (h K).injective
  have hs : Function.Surjective (ptMap f) := by
    intro y
    obtain ⟨_,_,_,_,_,z,rfl⟩ := pointPerfect p y

    obtain ⟨x,rfl⟩ := (h _).surjective z
    exact ⟨point x ⊥,rfl⟩
  exact hi.isIso_of_reduced (perfectPresentation p Y).reduced hs

end OAI.NumberTheory.Langlands.AG

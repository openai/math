module

public import OAI.NumberTheory.Langlands.AG.RelativeProp
import OAI.NumberTheory.Langlands.AG.Radicial
import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.ImageCover
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-! Representable, universally closed injections between perfect spaces. -/
@[expose] public section
noncomputable section
open CategoryTheory Set Function
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {f : X ⟶ Y}

/-- Injective on field-valued points. -/
def FieldMono (f : X ⟶ Y) : Prop :=
  ∀ K : CommAlgCat.{0} k, IsField K → Injective (f.app : X K → Y K)

lemma FieldMono.ptMap_inj (h : FieldMono f) : Injective (ptMap f) := by
  intro x y
  cases x; cases y
  rw [ptMap_point, ptMap_point, point_eq_iff_field, point_eq_iff_field]
  rintro ⟨K, w, a, φ, ψ, hp, hq, e⟩
  exact ⟨K, w, a, φ, ψ, hp, hq, h (CommAlgCat.of k K) (Field.toIsField K) (by rwa [f.naturality, f.naturality])⟩

lemma FieldMono.pb_snd (h : FieldMono f) (g : Z ⟶ Y) : FieldMono (pb.snd f g) := by
  intro K hK x y e
  change x.val.2 = y.val.2 at e
  exact Subtype.ext (Prod.ext (h _ hK (by rw [x.2, y.2, e])) e)

private lemma affine_uc (hy : IsAffine Y) (hi : Injective (ptMap f))
    (hr : Representable f) (h : UniversallyClosed f) : Affine f := by
  have := hy.scheme
  have := hr.scheme
  refine TargetLocal.of_image_closed Affine (fun he => he.affine) hr.relZariski
    h.isClosed_range fun x => ?_
  obtain ⟨A, a, ha, hx⟩ := IsScheme.exists_chart x
  rw [← range_ptMap_ofPoint] at hx
  change OpenImm (ofPoint a) at ha
  let V := (ptMap f '' (range (ptMap (ofPoint a)))ᶜ)ᶜ
  let j := (Y.onSet V).ι
  have r : range (ptMap j) = V := range_ptMap_onSet _
  refine ⟨_, j, openImm_onSet (h.isClosedMap _ ha.isOpen.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rw [r]
    rintro ⟨x', hx', e⟩
    exact hx' ((hi e).symm ▸ hx)
  let i := pb.snd (ofPoint a) (pb.fst f j)
  have s := pb.isPullback (ofPoint a) (pb.fst f j)
  have : IsIso i := by
    refine (ha.base s).isIso fun z => ?_
    change z ∈ range _
    rw [s.flip.range_ptMap]
    by_contra hn
    exact r.subset ⟨_, ((pb.isPullback f j).pt_comm z).symm⟩ ⟨_, hn, rfl⟩
  rw [← IsIso.inv_hom_id_assoc i (pb.snd f j)]
  exact (Affine.of_isIso _).comp (((IsAffine.spec _).affine hy _).base
    (s.paste_vert (pb.isPullback f j)))

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

omit [PerfectRing k p] in
private lemma closed_spec {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (h : UniversallyClosed (Spec.map φ)) (hi : FieldMono (Spec.map φ)) :
    ClosedImm (Spec.map φ) := by
  have : IsReduced B := presentation_reduced_ring _ p
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨(universallyClosed_spec φ).mp h⟩
  refine (closedImm_spec φ).mpr (surjective_radicial p (R := A) (S := B) ?_)
  intro K _ _ u v
  let := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  let g (w : B →ₐ[A] K) : B ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom (show B →ₐ[k] K from { w with
      commutes' := fun x => by
        rw [← φ.hom.commutes]
        exact w.commutes _ })
  have eq : g u = g v := hi _ (Field.toIsField K) (by
    change φ ≫ g u = φ ≫ g v
    ext y; exact (u.commutes y).trans (v.commutes y).symm)
  ext t
  exact ConcreteCategory.congr_hom eq t

lemma UniversallyClosed.closedImm [PerfectLocal p X] [PerfectLocal p Y]
    (h : UniversallyClosed f) (hr : Representable f) (hi : FieldMono f) : ClosedImm f := by
  refine TargetLocal.of_perfect p ClosedImm hr.relZariski fun A _ g => ?_
  have m := hi.pb_snd g
  have u := h.base (pb.isPullback f g)
  have a := affine_uc (.spec _) m.ptMap_inj (hr.base (pb.isPullback f g)) u
  obtain ⟨B, ⟨e⟩⟩ := a.isAffine (.spec _)
  have := PerfectLocal.of_iso p e.symm
  have := (isPerfect_spec p B).mp (PerfectLocal.isPerfect p)
  obtain ⟨φ, w⟩ := Spec.map_surjective (e.hom ≫ pb.snd f g)
  rw [← e.inv_hom_id_assoc (pb.snd f g), ← w]
  refine (ClosedImm.of_isIso _).comp (closed_spec p φ (w.symm ▸
    (ClosedImm.of_isIso _).universallyClosed.comp u) ?_)
  rw [w]
  intro K hK x y r
  exact (Space.mono_iff_injective _).mp (inferInstance : Mono e.hom) K (m _ hK r)

end OAI.NumberTheory.Langlands.AG

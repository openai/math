module

import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Classes on the spectrum of a local ring by continuity

Constant coefficients on arbitrary schemes.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Spread Et

universe u

variable {A : Type u} [AddCommGroup A] {X Y : Scheme.{0}}

/-- Classes on Y come from open neighborhoods in X. -/
public structure FromOpens (A : Type u) [AddCommGroup A] (p : Y ⟶ X) : Prop where
  lift {i : ℤ} (a : cohom A Y i) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j)
      (g : Y ⟶ U) (_ : g ≫ j = p) (b : cohom A U i), (pull A g).H i b = a
  vanish {i : ℤ} (a : cohom A X i) (h : (pull A p).H i a = 0) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j)
      (g : Y ⟶ U) (_ : g ≫ j = p), (pull A j).H i a = 0

variable [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}]


private lemma fromOpens_tower {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (T : Tower (WithTop I)) [T.Good] (p : T.obj ⊤ ⟶ X)
    (j : ∀ i : I, T.obj i ⟶ X) (ho : ∀ i, IsOpenImmersion (j i))
    (sq : ∀ (i k : I) (h : (i : WithTop I) ≤ k), T.map h ≫ j i = j k)
    (base : ∀ i, T.map le_top ≫ j i = p) : FromOpens A p := by
  have L := isHColim T A
  constructor
  · intro i a
    obtain ⟨⟨k,hk⟩,b,hb⟩ := (L i).surj a
    obtain ⟨k,rfl⟩ := WithTop.ne_top_iff_exists.mp hk
    exact ⟨_,j k,inferInstance,_,base k,b,hb⟩
  · intro i a ha
    obtain ⟨k⟩ := ‹Nonempty I›
    rw [← base k,pull_comp,Cx.Hom.comp_H,AddMonoidHom.comp_apply] at ha
    obtain ⟨⟨l,hl⟩,h,h'⟩ := (L i).eq_zero (i := ⟨k,WithTop.coe_ne_top⟩) ha
    obtain ⟨l,rfl⟩ := WithTop.ne_top_iff_exists.mp hl
    refine ⟨_,j l,inferInstance,_,base l, ?_⟩
    rw [← sq k l h,pull_comp,Cx.Hom.comp_H]
    exact h'

open RingTower

omit [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}] in
private lemma away_sq {R : Type} [CommRing R] (x : R)
    {D : Type} [CommRing D] [Algebra R D] (h : IsUnit (algebraMap R D x))
    (i : Sp R ⟶ X) :
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift x h)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x))) ≫ i =
    Spec.map (CommRingCat.ofHom (algebraMap R D)) ≫ i := by
  rw [← Spec.map_comp_assoc]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext fun y => IsLocalization.Away.lift_eq x h y)

private lemma fromOpens_localize {R : Type} [CommRing R] (S : Submonoid R)
    (D : Type) [CommRing D] [Algebra R D] [IsLocalization S D]

    (i : Sp R ⟶ X) [IsOpenImmersion i] :
    FromOpens A (Sp.map (algebraMap R D) ≫ i) := by
  let j := fun k : Denom S =>
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away k.val))) ≫ i
  have : ∀ k, IsOpenImmersion (j k) := fun _ => inferInstance
  refine fromOpens_tower (localize S D).spec _ j this ?_ ?_
  · intro k l h
    change Spec.map ((localize S D).map h) ≫ _ = _
    unfold j localize
    rw [localizeAlong_map_coe]
    exact away_sq k.val _ i
  · intro k
    change Spec.map ((localize S D).map le_top) ≫ _ = Spec.map _ ≫ _
    unfold j localize
    rw [localizeAlong_map_top]
    exact away_sq k.val _ i

public lemma fromOpens_stalk (A : Type u) [AddCommGroup A] (x : X) :
    FromOpens A (X.fromSpecStalk x) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  let _ := (X.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  exact fromOpens_localize (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) hU.fromSpec

public lemma fromOpens_generic (A : Type u) [AddCommGroup A]
    [IrreducibleSpace X] {K : Type} [Field K] (p : Sp K ⟶ X) [Flat p] [Mono p] :
    FromOpens A p := by
  obtain ⟨e,rfl⟩ := p.exists_iso_generic_of_flat_mono
  have L := fromOpens_stalk A (genericPoint X)
  constructor
  · intro i a
    obtain ⟨U,j,_,g,w,b,h⟩ := L.lift ((pull A e.inv).H i a)
    refine ⟨U,j,inferInstance,e.hom ≫ g, by rw [Category.assoc,w], b, ?_⟩
    rw [pull_comp,Cx.Hom.comp_H,AddMonoidHom.comp_apply,h,
      ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp,
      e.hom_inv_id,pull_id,Cx.Hom.id_H]
    rfl
  · intro i a h
    apply_fun (pull A e.inv).H i at h
    rw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp,
      e.inv_hom_id_assoc] at h
    obtain ⟨U,j,_,g,w,q⟩ := L.vanish a h
    exact ⟨U,j,inferInstance,e.hom ≫ g,by rw [Category.assoc,w],q⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

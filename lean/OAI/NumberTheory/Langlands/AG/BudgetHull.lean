module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Proper generic lifts

Given a lifted field point of a proper cartesian groupoid map over
a principal point, first take its stable hull then perfectize by
evaluating on the core. The resulting groupoid still captures all
object and arrow points of the base.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}



open PrimeSpectrum in
lemma affine_closed_cut {A : CommAlgCat.{0} k} {S : Set (Spec A).Pt} (h : IsClosed S) :
    ∃ (B : CommAlgCat.{0} k) (f : Spec B ⟶ Spec A),
      ClosedImm f ∧ range (ptMap f) = S := by
  obtain ⟨B,φ,s,e⟩ : ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B), Function.Surjective φ ∧
      RingHom.ker φ.hom.toRingHom = vanishingIdeal (ptSpec A '' S) := by
    let J := vanishingIdeal (ptSpec A '' S)
    exact ⟨CommAlgCat.of k (A ⧸ J), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J),
      Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  refine ⟨B, Spec.map φ, (closedImm_spec _).mpr s, ?_⟩
  apply image_injective.mpr (ptSpec A).injective
  have a : ptSpec A ∘ ptMap (Spec.map φ) = comap φ.hom.toRingHom ∘ ptSpec B :=
    funext (ptSpec_ptMap φ)
  rw [← range_comp, a, (ptSpec B).surjective.range_comp,
    range_comap_of_surjective _ _ s, e, zeroLocus_vanishingIdeal_eq_closure,
    ((ptSpec A).isClosedMap _ h).closure_eq]


lemma universallyClosed_onSet {S : Set X.Pt} (h : IsClosed S) :
    UniversallyClosed (X.onSet S).ι := by
  intro A T g i f sq
  obtain ⟨B,j,c,e⟩ := affine_closed_cut (h.preimage (continuous_ptMap f))
  let w : Spec B ⟶ (X.onSet S).space := {
    app b := ⟨(j ≫ f).app b, fun q => by
      rw [← ptMap_point, ptMap_comp]
      exact (show ptMap j (point b q) ∈ ptMap f ⁻¹' S by rw [← e]; exact ⟨_,rfl⟩)⟩
    naturality φ b := Subtype.ext ((j ≫ f).naturality φ b) }
  let a := sq.lift w j rfl
  have re : a ≫ i = j := sq.lift_snd ..
  apply UniversallyClosed.isClosedMap
  refine UniversallyClosed.of_surjective (f:=a) ?_ ?_
  · rw [re]; exact c.universallyClosed
  intro x
  have mem : ptMap i x ∈ range (ptMap i) := ⟨_,rfl⟩
  rw [sq.flip.range_ptMap, range_ptMap_onSet, ← e] at mem
  obtain ⟨y, hy⟩ := mem
  have := sq.mono_snd_of_mono
  refine ⟨y, injective_ptMap i ?_⟩
  rwa [← ptMap_comp, re]


variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma budget_core_equiv (X : Space k) : PerfectEquiv p (X.coreProj p) := by
  intro A _
  refine Function.bijective_iff_has_inverse.mpr
    ⟨X.map (inv (core.proj p A)), ?_, ?_⟩
  · intro x
    erw [coreProj_app, ← X.map_comp, IsIso.hom_inv_id, X.map_id]
  · intro x
    rw [coreProj_app, ← X.map_comp, IsIso.inv_hom_id, X.map_id]

namespace GD

def budgetCore (G : GD X) : GD (X.onCore p) where
  arr := G.arr.onCore p
  src := G.src.onCore p
  tgt := G.tgt.onCore p
  id := G.id.onCore p
  inv := G.inv.onCore p
  comp a b h := G.comp a b h
  map_comp _ _ _ _ := G.map_comp ..
  src_id _ := G.src_id ..
  tgt_id _ := G.tgt_id ..
  src_inv _ := G.src_inv ..
  tgt_inv _ := G.tgt_inv ..
  src_comp _ _ _ := G.src_comp ..
  tgt_comp _ _ _ := G.tgt_comp ..
  id_comp _ _ _ := G.id_comp ..
  comp_id _ _ _ := G.comp_id ..
  comp_inv _ _ := G.comp_inv ..
  inv_comp _ _ := G.inv_comp ..
  assoc _ _ _ _ _ := G.assoc ..

def budgetMap (G : GD X) : Map (G.budgetCore p) G (X.coreProj p) where
  arr := G.arr.coreProj p
  src _ := G.src.naturality ..
  tgt _ := G.tgt.naturality ..
  comp _ _ _ := G.map_comp ..


lemma principal_hull (x : X.Pt) {y}
    (e : ptMap (X.onSet (G.hull {x})).ι y = x) :
    (G.onSet (G.hull {x})).PrincipalPoint y := by
  intro S c s ys
  have h := G.isClosed_hull {x}
  have k := hull_min (s:={x}) (by exact singleton_subset_iff.mpr ⟨y,ys,e⟩)
    ((universallyClosed_onSet h).isClosedMap S c)
    ((G.stable_hull {x}).cart_onSet.image s)
  exact eq_univ_iff_forall.mpr fun z => by
    obtain ⟨w,ws,he⟩ := k ((range_ptMap_onSet _).subset ⟨z,rfl⟩)
    exact injective_ptMap _ he ▸ ws

lemma Map.transfer_principal {f : Y ⟶ X} (F : Map H G f)
    (hf : IsHomeomorph (ptMap f)) (hs : Function.Surjective (ptMap F.arr))
    {y} (hy : G.PrincipalPoint (ptMap f y)) :
    H.PrincipalPoint y := by
  intro S c s ys
  have t : G.Stable (ptMap f '' S) := by
    rintro a
    obtain ⟨b,rfl⟩ := hs a
    rw [F.pt_src, F.pt_tgt, hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact s b
  have e := hy (hf.isClosedMap S c) t ⟨_,ys,rfl⟩
  rw [← preimage_image_eq S hf.injective, e]
  rfl


lemma upgrade {f : Y ⟶ X} (F : Map H G f) (hc : F.Cart)
    (hu : UniversallyClosed f) {K : Type} [Field K] [Algebra k K] [PerfectRing K p]
    (y : Y (CommAlgCat.of k K)) (hx : G.PrincipalPoint (point (f.app y) ⊥)) :
    ∃ (Z : Space k) (I : GD Z) (i : Z ⟶ Y) (C : Map I H i) (z : Z (CommAlgCat.of k K)),
      PerfectLocal p Z ∧ PerfectLocal p I.arr ∧ i.app z = y ∧ I.PrincipalPoint (point z ⊥) ∧
        UniversallyClosed (i ≫ f) ∧ Function.Surjective (ptMap (i ≫ f)) ∧
        Function.Surjective (ptMap (C.trans F).arr) ∧
        (∀ (L : CommAlgCat.{0} k) [PerfectRing L p], Function.Injective (i.app (A:=L))) := by
  let S := H.hull {point y ⊥}
  let u : (Y.onSet S).space (CommAlgCat.of k K) := ⟨y, fun q => by
    rw [Subsingleton.elim q ⊥]; exact H.mem_hull_singleton _⟩

  let a := (Y.onSet S).ι
  let J := H.onSet S
  let A := (H.onSetMap S).trans F
  have c : A.Cart := ((H.stable_hull _).cart_onSet).trans hc
  have U : UniversallyClosed (a ≫ f) := (universallyClosed_onSet (H.isClosed_hull _)).comp hu
  have surj : Function.Surjective (ptMap (a ≫ f)) := range_eq_univ.mp
    (hx U.isClosed_range c.range ⟨point u ⊥, rfl⟩)
  have sa : Function.Surjective (ptMap A.arr) := by
    rw [← range_eq_univ, c.sq.range_ptMap, range_eq_univ.mpr surj, preimage_univ]
  have e := budget_core_equiv p (Y.onSet S).space
  have s := (budget_core_equiv p J.arr).isHomeomorph.surjective
  obtain ⟨z,hz⟩ := (e _).2 u
  refine ⟨_, _, _, (J.budgetMap p).trans (H.onSetMap S), z, inferInstance,
    inferInstanceAs (PerfectLocal p (J.arr.onCore p)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [comp_app, hz]; rfl
  · apply (J.budgetMap p).transfer_principal e.isHomeomorph s
    rw [ptMap_point, hz]
    exact principal_hull _ rfl
  · rw [Category.assoc]
    exact UniversallyClosed.comp
      (fun _ _ _ _ _ sq => (e.base sq).isHomeomorph.isClosedMap) U

  · rw [Category.assoc, ptMap_comp']
    exact surj.comp e.isHomeomorph.surjective
  · change Function.Surjective (ptMap ((J.budgetMap p).arr ≫ A.arr))
    rw [ptMap_comp']
    exact sa.comp s
  · exact fun L _ => fun _ _ h => (e L).1 (app_injective a h)

end GD
end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
public import OAI.NumberTheory.Langlands.AG.GenericDimension

import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Finding a finite étale part of a proper map -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k] [ProperFiniteAPI k] {K : CommAlgCat.{0} k}
variable {X Y U : Space k} {g : X ⟶ Spec K}

public lemma finite_part (hK : IsField K) {f : Y ⟶ X} (hf : Proper f)
    (hg : FiniteType g) [IrreducibleSpace X.Pt] [IrreducibleSpace Y.Pt] (hd : dim Y ≤ dim X)
    {u : U ⟶ Y} (hu : OpenImm u) (hne : Nonempty U.Pt) (he : Etale (u ≫ f)) :
    ∃ (V W : Space k) (j : V ⟶ X) (l : W ⟶ U) (a : W ⟶ V),
      OpenImm j ∧ Nonempty V.Pt ∧ OpenImm l ∧ (l ≫ u) ≫ f = a ≫ j ∧
      FiniteMap a ∧ Etale a ∧ Function.Surjective (ptMap a) := by
  have := hg.representable.scheme
  obtain ⟨x,y,hx,hy,h⟩ := generic_pair hg (hf.finiteType.comp hg) hK hd
  obtain ⟨s,hs,hxs,hf₀⟩ := hf.finite_near (y := x) ((Set.finite_singleton y).subset (fun z hz => h z hz))
  have hxu : x ∈ Set.range (ptMap (u ≫ f)) := Specializes.mem_open
    (hx _) (he.smooth.flat.isOpenMap he.smooth.locallyFinitePresentation).isOpen_range
      ⟨hne.some,rfl⟩
  have hsur : Function.Surjective (ptMap f) := fun z => (show x ⤳ z from hx z).mem_closed
    hf.universallyClosed.isClosed_range (by obtain ⟨t,ht⟩ := hxu; exact ⟨_, by rw [← ht, ptMap_comp]⟩)
  let t := ptMap f '' (Set.range (ptMap u))ᶜ
  have ht : IsClosed t := hf.universallyClosed.isClosedMap _ hu.isOpen.isClosed_compl
  have hxt : x ∉ t := by
    rintro ⟨z,hz,ez⟩
    apply hz
    rw [h z ez]
    exact Specializes.mem_open (hy _) hu.isOpen ⟨hne.some,rfl⟩
  let i := (X.onSet s).ι
  let V := (X.onSet (s ∩ tᶜ)).space
  let j : V ⟶ X := (X.onSet (s ∩ tᶜ)).ι
  have hj : OpenImm j := openImm_onSet (hs.inter ht.isOpen_compl)
  have ej : Set.range (ptMap j) = s ∩ tᶜ := range_ptMap_onSet _
  obtain ⟨b,eb⟩ : ∃ b, b ≫ i = j :=
    (openImm_onSet hs).exists_lift j <| ej.le.trans <|
      Set.inter_subset_left.trans (range_ptMap_onSet _).ge
  let W := pb (pb.snd f i) b
  let a : W ⟶ V := pb.snd _ _
  let d : W ⟶ Y := pb.fst _ _ ≫ pb.fst f i
  have sq : IsPullback d a f j :=
    eb ▸ (pb.isPullback _ _).paste_horiz (pb.isPullback f i)
  obtain ⟨l,el⟩ := hu.exists_lift d (by
    rintro _ ⟨z,rfl⟩
    by_contra hz
    have hfz : ptMap f (ptMap d z) ∈ t := ⟨_,hz,rfl⟩
    exact (ej.le ((sq.range_ptMap).le ⟨z,rfl⟩)).2 hfz)
  have := hu.mono
  have := hj.mono
  have hl : OpenImm l := OpenImm.of_comp (g := u) (el.symm ▸ hj.base sq.flip)
  have w : (l ≫ u) ≫ f = a ≫ j := by rw [el, sq.w]
  have sq' : IsPullback (𝟙 W) a (l ≫ u ≫ f) j := .of_horiz_isIso_mono ⟨w⟩
  exact ⟨V,W,j,l,a,hj,⟨(ej.ge ⟨hxs,hxt⟩).choose⟩,hl,w,hf₀.pb_snd b,
    (hl.etale.comp he).base sq', fun z => sq.flip.range_ptMap.ge (hsur _)⟩

end OAI.NumberTheory.Langlands.AG

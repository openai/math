module

public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.ImIdeal

import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ImageCover
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Fiber
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Locality and flat pullback of Cartier property -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QIdeal

open Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

/-- Effective Cartier near a point. -/
def CartierAt (I : QIdeal X) (x : X.Pt) : Prop :=
  ∃ (A : CommAlgCat.{0} k) (y : X A), IsChart y ∧ x ∈ Set.range (point y) ∧
    ∃ t : A, IsRegular t ∧ I.val y = Ideal.span {t}

lemma CartierAt.map {I : QIdeal X} {j : Y ⟶ X}
    (hj : OpenImm j) {y : Y.Pt} (h : (I.pull j).CartierAt y) :
    I.CartierAt (ptMap j y) := by
  obtain ⟨A,x,hx,⟨p,rfl⟩,e⟩ := h
  exact ⟨_,j.app x, by rw [IsChart, ← ofPoint_comp]; exact hx.comp hj, ⟨p,rfl⟩, e⟩

lemma CartierAt.pull [IsScheme Y] {I : QIdeal X} {j : Y ⟶ X}
    (hj : Flat j) {y : Y.Pt} (h : I.CartierAt (ptMap j y)) : (I.pull j).CartierAt y := by
  obtain ⟨A,x,hx,h,t,ht,e⟩ := h
  obtain ⟨B,z,hz,hy,φ,g⟩ := chartAbove j hx y h
  refine ⟨B,z,hz,hy,φ t,?_,?_⟩
  · let := φ.hom.toRingHom.toAlgebra
    have : Module.Flat A B := hj.chart hz hx g
    have H : IsLeftRegular (φ t) :=
      (Module.Flat.isSMulRegular_of_isRegular ht : IsSMulRegular B t)
    exact ⟨H,fun _ _ e => H (by dsimp only at *; rw [mul_comm, e, mul_comm])⟩
  · rw [val_pull, ← g, I.naturality, e, Ideal.map_span, Set.image_singleton]

lemma Cartier.pull [IsScheme Y] {I : QIdeal X} (h : I.Cartier) {j : Y ⟶ X}
    (hj : Flat j) : (I.pull j).Cartier := fun _ => CartierAt.pull hj (h _)

lemma cartier_support [IsScheme X] {f : Y ⟶ X} (hf : ClosedImm f)
    (h : ∀ y, (imIdeal f).CartierAt (ptMap f y)) : (imIdeal f).Cartier := by
  intro x
  by_cases hx : x ∈ Set.range (ptMap f)
  · obtain ⟨y,rfl⟩ := hx; exact h y
  rw [(imIdeal.defines hf).pt_range] at hx
  obtain ⟨_,z,hz,hx,e⟩ := IsScheme.exists_chart_subset (imIdeal f).isOpen_good hx
  exact ⟨_,z,hz,hx,1,isRegular_one,by rw [Ideal.span_singleton_one, val_eq_top]; exact fun _ => e ⟨_, rfl⟩⟩

lemma Cartier.open_sub [IsScheme X] {g : Y ⟶ X} (h : (imIdeal g).Cartier)
    (hg : ClosedImm g) {i : Z ⟶ Y} (hi : OpenImm i) (hc : ClosedImm (i ≫ g)) :
    (imIdeal (i ≫ g)).Cartier := by
  obtain ⟨U,hU,e⟩ := hg.pt.isInducing.isOpen_iff.mp hi.pt.isOpen_range
  have hu := openImm_onSet hU
  have := hu.representable.scheme
  have := hu.mono
  obtain ⟨j,sq⟩ := hi.exists_isPullback (f := g) hu (by rw [range_ptMap_onSet,e])
  have sq' : IsPullback (𝟙 _) j (i ≫ g) (X.onSet U).ι :=
    (OpenImm.of_isIso _).isPullback_of_range (by rw [Category.id_comp,sq.w])
      (fun z _ => ⟨z, by simp⟩)
  apply cartier_support hc
  intro z
  rw [sq.w, ptMap_comp]
  apply CartierAt.map hu
  rw [← sq.w, hc.pull_imIdeal sq', ← hg.pull_imIdeal sq]
  exact h.pull hu.etale.smooth.flat _

end OAI.NumberTheory.Langlands.AG.QIdeal

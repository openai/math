module

public import OAI.NumberTheory.Langlands.AG.InvSystem.ApproxBasic
public import OAI.NumberTheory.Langlands.AG.InvSystem.Spec
public import Mathlib.RingTheory.FinitePresentation
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra

/-! # Approximation for affine systems and continuity on points -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

open Limits Space

variable {X : Space k} {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A}

lemma AffineApprox.lift_point [Nonempty ι] [IsDirectedOrder ι] (h : AffineApprox X.toPt)
    (hc : IsColimit c) (x : X c.pt) :
    ∃ (i : ι) (y : X (A.obj i)), X.map (c.ι.app i) y = x := by
  have ha := spec_isLimit hc
  obtain ⟨i, f, hf⟩ := ((approx_toPt_iff ha).mp (h ha (fun i => .spec _))).1 (ofPoint x)
  refine ⟨i, f.app (𝟙 _), ?_⟩
  erw [← f.naturality]
  exact (congrArg (·.app (𝟙 _)) hf).trans (ofPoint_id _)

lemma AffineApprox.uniq_point [Nonempty ι] [IsDirectedOrder ι] (h : AffineApprox X.toPt)
    (hc : IsColimit c) {i : ι} (x y : X (A.obj i))
    (e : X.map (c.ι.app i) x = X.map (c.ι.app i) y) :
    ∃ (j : ι) (a : i ≤ j), X.map (A.map (homOfLE a)) x = X.map (A.map (homOfLE a)) y := by
  obtain ⟨j, a, hj⟩ := (h (spec_isLimit hc) (fun i => .spec _)).uniq (i := i)
    (ofPoint x) (ofPoint y) rfl (ext_spec e)
  exact ⟨j, a, congrArg (·.app (𝟙 _)) hj⟩

def affineRead {Y : Space k} {R : CommAlgCat.{0} k} (e : Spec R ≅ Y)
    (f : Y ⟶ X) : X R := f.app (e.hom.app (𝟙 _))

set_option backward.isDefEq.respectTransparency.types false in
lemma affineRead_bijective {Y : Space k} {R : CommAlgCat.{0} k} (e : Spec R ≅ Y) :
    Function.Bijective (affineRead (X := X) e) := by
  constructor
  · intro f g h
    exact (cancel_epi e.hom).mp (ext_spec h)
  · intro x
    exact ⟨e.inv ≫ ofPoint x, by simp [affineRead]⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma affineRead_map {Y Z : Space k} {R S : CommAlgCat.{0} k}
    {e : Spec R ≅ Y} {d : Spec S ≅ Z} {g : Z ⟶ Y} {φ : R ⟶ S}
    (h : d.hom ≫ g = Spec.map φ ≫ e.hom) (f : Y ⟶ X) :
    affineRead d (g ≫ f) = X.map φ (affineRead e f) := by
  unfold affineRead
  rw [← f.naturality, ← e.hom.naturality, comp_app, ← comp_app d.hom, h]
  simp

lemma affineApprox_of_point (h : ∀ {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A} (_ : IsColimit c),
    (∀ x : X c.pt, ∃ (i : ι) (y : X (A.obj i)), X.map (c.ι.app i) y = x) ∧
    (∀ (i : ι) (x y : X (A.obj i)), X.map (c.ι.app i) x = X.map (c.ι.app i) y →
      ∃ (j : ι) (a : i ≤ j), X.map (A.map (homOfLE a)) x = X.map (A.map (homOfLE a)) y)) :
    AffineApprox X.toPt := by
  intro ι _ _ _ s L π hπ ha
  obtain ⟨A, c, hc, e, e₀, he, he₀⟩ := hπ.exists_model ha
  have rπ (i : ι) (x : s.obj i ⟶ X) :
      affineRead e₀ (π i ≫ x) = X.map (c.ι.app i) (affineRead (e i) x) :=
    affineRead_map (he₀ i) x
  rw [approx_toPt_iff hπ]
  constructor
  · intro x
    obtain ⟨i, y, hy⟩ := (h hc).1 (affineRead e₀ x)
    obtain ⟨z, rfl⟩ := (affineRead_bijective (e i)).2 y
    exact ⟨i, z, (affineRead_bijective e₀).1 ((rπ i z).trans hy)⟩
  · intro i x y hxy
    obtain ⟨j, a, hj⟩ := (h hc).2 i (affineRead (e i) x) (affineRead (e i) y)
      ((rπ i x).symm.trans ((congrArg _ hxy).trans (rπ i y)))
    refine ⟨j, a, (affineRead_bijective (e j)).1 ?_⟩
    rw [affineRead_map (he a), affineRead_map (he a), hj]

lemma affineApprox_spec (R : CommAlgCat.{0} k) [Algebra.FinitePresentation k R] :
    AffineApprox (Spec R).toPt :=
  affineApprox_of_point fun hc => ⟨AlgebraColim.lift_hom hc,
    fun _ _ _ => AlgebraColim.eq_hom hc⟩

end OAI.NumberTheory.Langlands.AG.InvSystem

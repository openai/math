module

public import OAI.NumberTheory.Langlands.AG.Cartier

import OAI.NumberTheory.Langlands.AG.Kernel
import OAI.NumberTheory.Langlands.AG.FpqcTools
import OAI.NumberTheory.Langlands.IsBC.Ker
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

import OAI.NumberTheory.Langlands.AG.QCFlat

import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.CartierDense

/-! # Cartier divisors from an atlas -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X U : Space k} {A : CommAlgCat.{0} k} {I : QIdeal X}
  {M K : QC X} {i : K ⟶ unit X}

lemma line_pt (hi : I.IsSheaf i) (x : X A) (hf : Flat (ofPoint x))
    (t : A) (ht : IsRegular t) (e : I.val x = Ideal.span {t}) :
    HasRank A (K.obj x) 1 := by
  let f := LinearMap.toSpanSingleton A A t
  have hg : LinearMap.range (i.appL x) = LinearMap.range f :=
    (congrArg (fun J => J.val x) hi.image).trans
      (e.trans (LinearMap.range_toSpanSingleton t).symm)
  exact (HasRank.self A).equiv <|
    (LinearEquiv.ofInjective f ht.right).trans <|
      (LinearEquiv.ofEq _ _ hg.symm).trans
        (LinearEquiv.ofInjective _ (hi.injective x hf)).symm

lemma detect_pt (hi : I.IsSheaf i) (x : X A) (hf : Flat (ofPoint x))
    (g : M ⟶ K) (hg : imageIdeal (g ≫ i) = imageIdeal i)
    {B : CommAlgCat.{0} k} (f : A ⟶ B) :
    Function.Surjective (g.app (X.map f x)) := by
  suffices Function.Surjective (g.appL x) from
    (K.isBC f rfl).surjective_of_square
      (f := M.mapL f rfl) (p' := g.appL (X.map f x)) (g.naturality f rfl) this
  intro m
  obtain ⟨n, e⟩ : i.app x m ∈ (imageIdeal (g ≫ i)).val x := hg.symm ▸ ⟨_,rfl⟩
  exact ⟨n, hi.injective x hf e⟩

lemma stamp_atlas [IsScheme U] {p : U ⟶ X} (hp : Flat p) (hs : FpqcSurj p)
    (hI : (I.pull p).Cartier) : I.Stamped := by
  obtain ⟨K,i,hi⟩ := I.exists_sheaf p hp hs
  choose A x hx hr t ht e using hI
  have hu : ZarJoint (fun z => ofPoint (x z)) :=
    .of_open hx fun z => ⟨z, by rw [range_ptMap_ofPoint]; exact hr z⟩
  have hj := hs.joint.comp fun _ => hu.fpqc
  simp_rw [ofPoint_comp] at hj
  have hl : K.IsLine := hj.hasRank fun ⟨_,z⟩ B f =>
    (line_pt hi (p.app (x z)) (hp.ofPoint (hx z).flat) (t z) (ht z) (e z)).baseChange
      (K.isBC f rfl)
  refine ⟨⟨⟨K,hl⟩,i⟩, ⟨hi.mono, ?_, ?_⟩, hi.image⟩
  · exact fun g h => hi.lift g (h.trans hi.image.le)
  · intro M g hg
    exact hj.qc_surjective fun ⟨_,z⟩ B f =>
      detect_pt hi (p.app (x z)) (hp.ofPoint (hx z).flat) g hg f

public theorem cartierAPI : CartierAPI where
  atlas hp hs _ hI := stamp_atlas hp hs hI
  scheme hI := stamp_atlas (p := 𝟙 _) (CompStable.id _)
    (by intro A x; exact .of_forall fun _ => ⟨_, rfl⟩) hI
  dense := QIdeal.cartier_dense

end OAI.NumberTheory.Langlands.AG

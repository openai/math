import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.BigradedDG.Morita.DegreeSupport

/-!
Representation by full inclusions and extension of a pointed kernel along a Morita equivalence.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PointedCategory

variable {I : Type} (X : PointedCategory) (g : I → X) (i : I)

abbrev fullSubcategory : PointedCategory := atObject (X.A.restrict g) i

variable (e : g i = X.basepoint)

/-- Full inclusion. -/
def fullInclusion (e : g i = X.basepoint) : PointedFunctor (X.fullSubcategory g i) X :=
  PointedFunctor.of _ _ (X.A.inclusion g) e

lemma represents_fullInclusion (x) : (X.fullInclusion g i e).Represents x (g x) :=
  PointedFunctor.represents_of ..

lemma fullyFaithful_fullInclusion : (X.fullInclusion g i e).FullyFaithful :=
  (PointedFunctor.fullyFaithful_of ..).mpr (fullyFaithful_incl _ _)

lemma morita_fullInclusion (h : X.category.Generates g) :
    (X.fullInclusion g i e).IsMoritaEquivalence :=
  ⟨X.fullyFaithful_fullInclusion .., (PointedFunctor.generates_of_represents _ _
        (X.represents_fullInclusion g i e)).mpr h⟩

end PointedCategory

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

def PointedFunctor.fitsMorita {X Y : PointedCategory} {f : X → Y}
    (F : QuasiFunctor X.A Y.A f) (h : F.FullyFaithful)
    (g : Y.category.Generates f) (u : Y.category.Isomorphic (f X.basepoint) Y.basepoint) :
    { v : PointedFunctor X Y // v.IsMoritaEquivalence ∧ ∀ x, v.Represents x (f x) } := by
  have t := (F.mark_rep X.basepoint).change_right u.symm.some
  let P : PointedBimodule X.A Y.A X.basepoint Y.basepoint := ⟨F.bimodule, _, t.gr⟩
  have s (x) : P.kernelClass.Represents x (f x) :=
    KernelClass.represents_iff.mpr ⟨_, F.mark_rep x⟩
  let v : PointedFunctor X Y :=
    ⟨P.kernelClass, KernelClass.representsBasepoint_iff.mpr t, fun x => ⟨_, s x⟩⟩
  have r (x) : v.Represents x (f x) := s x
  refine ⟨v, ⟨?_, (generates_of_represents v f r).mpr g⟩, r⟩
  exact KernelClass.contains_iff.mpr (KernelClass.contains_iff.mp
    (show (F.pointedAt X.basepoint).kernelClass.Contains from (fullyFaithful_pointedFunctor F X.basepoint).mpr h))

def PointedCategory.fitsFullSubcategory {I : Type} (X : PointedCategory) (f : I → X) (i : I)
    (h : X.category.Generates f) (u : X.category.Isomorphic (f i) X.basepoint) :
    { v : PointedFunctor (X.fullSubcategory f i) X // v.IsMoritaEquivalence ∧ ∀ x,
        v.Represents x (f x) } :=
  PointedFunctor.fitsMorita (X.A.inclusion f) (fullyFaithful_incl _ _) h u

variable {W X Y Z : PointedCategory}

namespace PointedFunctor

lemma rightAdjoint_corep (v : PointedFunctor X Y) :
    Bimodule.RepresentsColumn v.rightAdjoint.rep.point := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  rw [rightAdjoint_pointedFunctor F.rightAdjointData]
  obtain ⟨p⟩ := KernelClass.eq_iff.mp (F.rightAdjointData.atPt X.basepoint).kernelClass.rep_eq.symm
  rw [← p.map_point]
  exact (F.rightAdjointData.generator_corepresentable X.basepoint).map p.map

lemma corep_of_represents {v : PointedFunctor X Y} {x y} (h : v.Represents x y) :
    ∃ t : v.rightAdjoint.rep.bimodule.cohomology y x, Bimodule.RepresentsColumn t := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  have u := (represents_pointedFunctor F X.basepoint x).iso h
  rw [rightAdjoint_pointedFunctor F.rightAdjointData]
  obtain ⟨p⟩ := KernelClass.eq_iff.mp (F.rightAdjointData.atPt X.basepoint).kernelClass.rep_eq.symm
  exact ⟨_, ((F.rightAdjointData.generator_corepresentable x).change_left u.some).map p.map⟩

def composeWithAdjoint (v : PointedFunctor X Z) (w : PointedFunctor Y Z) :
    PointedBimodule X.A Y.A X.basepoint Y.basepoint :=
  v.kernel.rep.comp w.rightAdjoint.rep

lemma kernelClass_composeWithAdjoint (v : PointedFunctor X Z) (w : PointedFunctor Y Z) :
    (composeWithAdjoint v w).kernelClass = v.kernel ≫ᶜ w.rightAdjoint := by
  rw [composeWithAdjoint, KernelClass.comp_eq, KernelClass.rep_eq, KernelClass.rep_eq]

section
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
    {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
    {x : I} {z z' : J} {y : K} {t : P.cohomology x z} {s : Q.cohomology z' y}

private lemma via {A B C : Cochain} (f : CohomologyMap B C) (g : CohomologyMap A B)
    (hf : Bijective f) (hg : Bijective g) :
    ∃ h : CohomologyMap C A, Bijective h :=
  ⟨_, (f.comp g).inv_bijective (hf.comp hg)⟩

private lemma test (r : Bimodule.RepresentsRow t) (g : Bimodule.RepresentsColumn s) :
    ∃ f : CohomologyMap ((P ⊚ Q).c x y) (B.homComplex z' z), Bijective f :=
  via (CohomologyMap.atLeft (P.insertPair Q x z y) r.gr)
    (CohomologyMap.atRight (Q.pairLeft ..) g.gr)
    (r.barPairing_bij Q y) (g.bij z)

private lemma barPair_ne_zero {u : Q.cohomology z y}
    (r : Bimodule.RepresentsRow t) (g : Bimodule.RepresentsColumn u)
    (ne : B.one z ≠ 0) : t ⋈ u ≠ 0 := by
  intro h
  have b : u = 0 := by
    apply (r.barPairing_bij Q y).injective
    dsimp only
    rw [h]
    simp
  apply ne
  apply (g.bij z).injective
  dsimp only
  rw [b]
  simp

end

lemma read_composeWithAdjoint {v : PointedFunctor X Z} {w : PointedFunctor Y Z} {x y z z'}
    (p : v.Represents x z) (q : w.Represents y z') :
    ∃ f : CohomologyMap ((composeWithAdjoint v w).bimodule.c x y) (Z.A.homComplex z' z),
      Bijective f := by
  obtain ⟨t, r⟩ := p
  obtain ⟨s, g⟩ := corep_of_represents q
  exact test r g

lemma composeWithAdjoint_ne (v : PointedFunctor X Z) (w : PointedFunctor Y Z)
    (ne : Z.A.one Z.basepoint ≠ 0) : (composeWithAdjoint v w).point ≠ 0 :=
  barPair_ne_zero v.representsBasepoint w.rightAdjoint_corep ne

end PointedFunctor

namespace Completion

section
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
    {x : I} {y : J} {z : K}

private lemma mark {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule A C}
    {t : P.cohomology x y} {u : R.cohomology x z}
    (r : Bimodule.RepresentsRow t) (g : Homogeneous 0 u)
    (e : DerivedEquivalence (P ⊚ Q) R) :
    ∃ s : Q.cohomology y z, Homogeneous 0 s ∧ e.cohomMap (t ⋈ s) = u := by
  let f := CohomologyMap.atLeft (P.insertPair Q x y z) r.gr
  have b : Bijective f := r.barPairing_bij Q z
  let w := e.cohomMap.inv (e.bijective x z)
  refine ⟨_, (f.inv b).map_degree (w.map_degree g), ?_⟩
  have h : t ⋈ (f.inv b) (w u) = w u := f.apply_inv b (w u)
  rw [h]
  exact e.cohomMap.apply_inv _ _

private lemma lift (P : PointedBimodule A B x y) (r : Bimodule.RepresentsRow P.point)
    {Q : Morita.Bimodule B C} (R : PointedBimodule A C x z)
    (e : DerivedEquivalence (P.bimodule ⊚ Q) R.bimodule) :
    ∃ (s : Q.cohomology y z) (g : Homogeneous 0 s),
      P.kernelClass ≫ᶜ (PointedBimodule.mk Q s g).kernelClass = R.kernelClass := by
  obtain ⟨s, g, h⟩ := mark r R.point_degree e
  refine ⟨s, g, ?_⟩
  rw [← KernelClass.comp_eq]
  exact KernelClass.eq_of ⟨e, h⟩

end

variable (H : PerfectHull X.A) (K : PerfectHull Y.A)

lemma represents_of_extension {f : X → Y}
    (F : QuasiFunctor X.A Y.A f)
    (h : f X.basepoint = Y.basepoint)
    (G : H.category ⥤ₕ K.category)
    (e : DerivedEquivalence (H.inclusion.bimodule ⊚ G.underlying.bimodule)
        (F.bimodule ⊚ K.inclusion.bimodule))
    (x : H.category) :
    (map (hull X H) (hull Y K) (PointedFunctor.of _ _ F h)).Represents x (G.obj x) := by
  induction h using inductionOnBasepoint with | refl T a =>
  let Z : PointedCategory := atObject T.underlying (a X.basepoint)
  let S := hull X H
  let U := hull Z K
  obtain ⟨s, g, w⟩ := lift (H.inclusion.pointedAt X.basepoint) (H.inclusion.mark_rep X.basepoint)
    ((F.pointedAt X.basepoint).comp (K.inclusion.pointedAt (a X.basepoint))) e
  have eq :
      (S.map U (F.pointed X.basepoint)).kernel = (PointedBimodule.mk G.underlying.bimodule s
          g).kernelClass := by
    apply S.morita.precancel_kernelClass
    rw [← PointedFunctor.kernel_compose, embed_map]
    exact w.symm
  change (S.map U (F.pointed X.basepoint)).kernel.Represents x (G.obj x)
  rw [eq]
  exact KernelClass.represents_iff.mpr ⟨_, G.underlying.mark_rep x⟩

end Completion

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed

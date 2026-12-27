module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Point tests

More lemmas using `GoodBase`: for a smooth scheme we can test factorization
through an immersion (hence also morphism equality), generation of a
line bundle etc on all complex points, varying base map. QP wrappers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open BSD.Common BSD.Plate

variable {R : Type} [CommRing R]

namespace BSD.Common.Sch

variable {X Y Z : Sch R}

-- cf lift_closed_scheme
private lemma lift_immersion_scheme {A B C : Scheme.{0}} (i : B ⟶ C) [IsImmersion i]
    (f : A ⟶ C) [AlgebraicGeometry.IsReduced A]
    (h : Set.range f ⊆ Set.range i) : ∃ g, g ≫ i = f := by
  have : Surjective (pullback.snd i f) := ⟨fun a ↦ by
    obtain ⟨b,hb⟩ := h (Set.mem_range_self a)
    obtain ⟨_, -, ha⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hb
    exact ⟨_,ha⟩⟩
  have : IsClosedImmersion (pullback.snd i f) := by
    constructor
    exact ⟨(pullback.snd i f).isEmbedding, by
      rw [Set.range_eq_univ.mpr (pullback.snd i f).surjective]
      exact isClosed_univ⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i f)
  exact ⟨inv (pullback.snd i f) ≫ pullback.fst i f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

lemma lift_immersion (i : Y ⟶ Z) [IsImmersion i.scheme.left]
    (u : X ⟶ Z) [AlgebraicGeometry.IsReduced X.scheme.left]
    (h : Set.range u.scheme.left ⊆ Set.range i.scheme.left) :
    ∃ v : X ⟶ Y, v ≫ i = u := by
  obtain ⟨g,hg⟩ := lift_immersion_scheme _ _ h
  let v : X.scheme ⟶ Y.scheme := Over.homMk g
    (by rw [← Over.w i.scheme, ← Category.assoc, hg, Over.w])
  refine ⟨(toOver R).preimage v, (toOver R).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage]
  ext1
  exact hg

variable [GoodBase R] [Smooth X.scheme.hom]

lemma reduced_good (X : Sch R) [Smooth X.scheme.hom] :
    AlgebraicGeometry.IsReduced X.scheme.left := by
  obtain ⟨k, _, _, a, ha⟩ := GoodBase.witness (R := R)
  have : Smooth (spMap a) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr ha
  exact SmoothIntegral.reduced (X.scheme.hom ≫ spMap a)

lemma lift_test (i : Y ⟶ Z) [IsImmersion i.scheme.left] (u : X ⟶ Z)
    (h : ∀ (r : R →+* ℂ) x, u.app r x ∈ Set.range (i.app r)) :
    ∃ v : X ⟶ Y, v ≫ i = u := by
  have := reduced_good X
  apply lift_immersion
  rintro _ ⟨x,rfl⟩
  obtain ⟨⟨r,x⟩,rfl⟩ := All.surjective_support x
  obtain ⟨y,hy⟩ := h r x
  exact ⟨Y.support y, by rw [← support_app, hy, support_app]; rfl⟩

lemma ext_test {u v : X ⟶ Y} (h : ∀ (r : R →+* ℂ) x, u.app r x = v.app r x) : u = v := by
  have := Y.diagonal_isImmersion
  obtain ⟨w,hw⟩ := lift_test Y.diagonal (prodLift u v)
    (fun _ x => ⟨_,Prod.ext rfl (h _ x)⟩)
  have h₁ : w = u := congrArg (· ≫ prodFst Y Y) hw
  have h₂ : w = v := congrArg (· ≫ prodSnd Y Y) hw
  exact h₁.symm.trans h₂

end BSD.Common.Sch

namespace BSD.Plate.QP

variable [GoodBase R] {X Y Z : QP R}

lemma lift_test (i : Y ⟶ Z) [IsImmersion i.hom.scheme.left] (u : X ⟶ Z)
    (h : ∀ (r : R →+* ℂ) x, u.hom.app r x ∈ Set.range (i.hom.app r)) :
    ∃ v : X ⟶ Y, v ≫ i = u := by
  obtain ⟨v,hv⟩ := Sch.lift_test _ _ h
  exact ⟨⟨v⟩, hom_ext hv⟩

lemma ext_test {u v : X ⟶ Y} (h : ∀ (r : R →+* ℂ) x, u.hom.app r x = v.hom.app r x) : u = v :=
  hom_ext (Sch.ext_test h)

end BSD.Plate.QP

namespace BSD.Common.LineBundle

variable [GoodBase R] {X : Sch R} [Smooth X.scheme.hom] {L : LineBundle X}

lemma Generated.test {I : Type} (s : I → L.Section)
    (h : ∀ (r : R →+* ℂ) (x : X.pt r), ∃ i, (s i).app x ≠ 0) : Generated s := by
  apply Generated.of_field
  intro k _ a x
  obtain ⟨y,e⟩ := Sch.All.surjective_support (X.support x)
  obtain ⟨i,hi⟩ := h _ y.pt
  rw [← Section.mem_basicOpen_field, Sch.OpenSub.contains_local] at hi
  exact ⟨i, by rwa [← Section.mem_basicOpen_field, Sch.OpenSub.contains_local, ← e]⟩

lemma Section.IsFrame.test (s : L.Section)
    (h : ∀ (r : R →+* ℂ) (x : X.pt r), s.app x ≠ 0) : s.IsFrame := by
  rw [Section.isFrame_iff_field]
  intro k _ a x
  obtain ⟨_, hx⟩ := Generated.field (Generated.test (fun _ : Unit => s) (fun _ _ => ⟨(), h _ _⟩)) x
  exact hx

end BSD.Common.LineBundle

end OAI.NumberTheory.BirchSwinnertonDyer

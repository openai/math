module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FPBasic
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Universal property of cokernel completion

Given additive F:E→D with D additive with cokernels, we can extend F to
FP(E)→D uniquely up to unique isomorphism in such a way as to preserve
finite colimits. The extension is also left exact if F is, E has finite
limits and D is abelian.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive RightFreyd

universe u v u' v'

namespace BSD.SharedCat.FP

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

variable {D : Type u'} [Category.{v'} D]

section Extend

variable [Preadditive D] [HasCokernels D] (F : E ⥤ D) [F.Additive]
    {X Y Z : FP E}

lemma mateExists (f : X ⟶ Y) :
    ∃ g : cokernel (F.map X.d) ⟶ cokernel (F.map Y.d),
      ∀ a, (y E).map a ≫ π Y = π X ≫ f →
        cokernel.π _ ≫ g = F.map a ≫ cokernel.π _ := by
  obtain ⟨a, ha⟩ := surj_π (π X ≫ f)
  obtain ⟨b, hb⟩ := (map_π_zero (X.d ≫ a)).mp (by rw [Functor.map_comp_assoc, ha]; simp)
  refine ⟨cokernel.desc _ (F.map a ≫ cokernel.π _) ?_, fun c hc => ?_⟩
  · rw [← Functor.map_comp_assoc, ← hb]
    simp
  · obtain ⟨t, ht⟩ := (map_π_zero (a-c)).mp (by simp [ha, hc])
    rw [cokernel.π_desc, ← sub_eq_zero, ← sub_comp, ← F.map_sub, ← ht]
    simp

/-- Extend additively and right exactly. -/
def extend : FP E ⥤ D where
  obj X := cokernel (F.map X.d)
  map f := (mateExists F f).choose
  map_id X := by
    rw [← cancel_epi (cokernel.π _),
      (mateExists F (𝟙 X)).choose_spec (𝟙 X.gen) (by simp)]
    simp
  map_comp {X Y Z} f g := by
    obtain ⟨a, ha⟩ := surj_π (π X ≫ f)
    obtain ⟨b, hb⟩ := surj_π (π Y ≫ g)
    rw [← cancel_epi (cokernel.π _),
      (mateExists F (f ≫ g)).choose_spec (a ≫ b) (by rw
        [Functor.map_comp_assoc, hb, ← Category.assoc, ha, Category.assoc]),
      ← Category.assoc _ (mateExists F f).choose,
      (mateExists F f).choose_spec a ha, Category.assoc,
      (mateExists F g).choose_spec b hb, Functor.map_comp_assoc]

def proj (X : FP E) : F.obj X.gen ⟶ (extend F).obj X := cokernel.π _

instance (X : FP E) : Epi (proj F X) :=
  inferInstanceAs (Epi (cokernel.π (F.map X.d)))

@[reassoc] lemma proj_map (f : X ⟶ Y) (a : X.gen ⟶ Y.gen)
    (ha : (y E).map a ≫ π Y = π X ≫ f) :
    proj F X ≫ (extend F).map f = F.map a ≫ proj F Y :=
  (mateExists F f).choose_spec a ha

@[reassoc (attr := simp)] lemma d_proj (X : FP E) :
    F.map X.d ≫ proj F X = 0 := cokernel.condition _

instance : (extend F).Additive where
  map_add {X Y} f g := by
    obtain ⟨a, ha⟩ := surj_π (π X ≫ f)
    obtain ⟨b, hb⟩ := surj_π (π X ≫ g)
    rw [← cancel_epi (proj F X), proj_map F (f+g) (a+b) (by simp [ha, hb]),
      comp_add, proj_map F f a ha, proj_map F g b hb, F.map_add, add_comp]

lemma π_y (P : E) : π ((y E).obj P) = 𝟙 _ := by
  change _ = (quotient E).map (𝟙 ((rightFunctor E).obj P))
  apply eq_of_rightHomotopy
  refine ⟨0, ?_⟩
  change 𝟙 _ - 𝟙 _ = _
  erw [zero_comp, sub_self]

instance (P : E) : IsIso (proj F ((y E).obj P)) := by
  change IsIso (cokernel.π (F.map 0))
  exact coequalizer.π_of_eq (F.map_zero _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Comparison on free objects. -/
def extendIso : y E ⋙ extend F ≅ F :=
  (NatIso.ofComponents (fun P ↦ asIso (proj F ((y E).obj P))) (fun {P Q} f => by
    exact (proj_map F ((y E).map f) f (by erw [π_y, π_y, Category.id_comp,
      Category.comp_id])).symm)).symm
attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

lemma desc_proj (X : FP E) {T : D} (k : F.obj X.gen ⟶ T) (h : F.map X.d ≫ k = 0) :
    ∃ t, proj F X ≫ t = k := ⟨_, cokernel.π_desc _ _ h⟩

set_option backward.isDefEq.respectTransparency false in
private lemma preservesAux (f : X.arr ⟶ Y.arr) :
    PreservesColimit (parallelPair ((quotient E).map f) 0) (extend F) := by
  let g : X ⟶ Y := (quotient E).map f
  let Z : FP E := (quotient E).obj (Candidate.cokernel f)
  let q : Y ⟶ Z := (quotient E).map (Candidate.π f)
  have h : g ≫ q = 0 := (Candidate.cokernelCofork f).condition
  have hq : proj F Y ≫ (extend F).map q = proj F Z := by
    erw [proj_map F q (𝟙 _) (by erw [show π Y ≫ q = π Z from πCandidate f,
      (y E).map_id, Category.id_comp]), F.map_id, Category.id_comp]
  have : Epi ((extend F).map q) := epi_of_epi_fac hq
  apply preservesColimit_of_preserves_colimit_cocone (Candidate.isColimitCokernelCofork f)
  refine (isColimitMapCoconeCoforkEquiv' (extend F) h).symm ?_
  refine CokernelCofork.IsColimit.ofπ' _ _ fun k hk => Nonempty.some ?_

  have hh : F.map f.right ≫ proj F Y ≫ k = 0 := by
    rw [← proj_map_assoc F g _ (π_quot f).symm, hk, comp_zero]
  have hk' : F.map Z.d ≫ proj F Y ≫ k = 0 := by
    erw [show Z.d = biprod.desc Y.d f.right from rfl, biprod.desc_eq, F.map_add,
      add_comp, F.map_comp_assoc, F.map_comp_assoc, d_proj_assoc, hh]
    simp
  obtain ⟨t, ht⟩ := desc_proj F Z _ hk'
  exact ⟨t, by erw [← cancel_epi (proj F Y), ← Category.assoc, hq, ht]⟩

instance [HasZeroObject D] : PreservesFiniteColimits (extend F) := by
  have {X Y : FP E} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) (extend F) := by
    obtain ⟨f, rfl⟩ := (quotient E).map_surjective f
    exact preservesAux F f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

end Extend

section Transformations

variable (F G : FP E ⥤ D) [PreservesFiniteColimits F]

set_option backward.isDefEq.respectTransparency false in
/-- Natural transformations out of a right exact extension are determined
freely on generators. -/
theorem bijective :
    Function.Bijective (fun f : F ⟶ G => Functor.whiskerLeft (y E) f) := by
  let L (X : FP E) := isColimitCoforkMapOfIsColimit F _ (presentation X)
  constructor
  · intro f g h
    have H (P : E) : f.app ((y E).obj P) = g.app ((y E).obj P) := NatTrans.congr_app h _
    ext X
    refine Cofork.IsColimit.hom_ext (L X) ?_
    change F.map (π X) ≫ _ = F.map (π X) ≫ _
    rw [f.naturality, g.naturality, H]
  · intro f
    have hn {P Q : E} (a : P ⟶ Q) :
        F.map ((y E).map a) ≫ f.app Q = f.app P ≫ G.map ((y E).map a) :=
      f.naturality a
    have (X : FP E) : ∃ t, F.map (π X) ≫ t = f.app X.gen ≫ G.map (π X) := by
      refine ⟨_, (Cofork.IsColimit.desc' (L X) _ ?_).property⟩
      erw [← (y E).map_zero X.rel X.gen, ← Category.assoc, hn,
        ← Category.assoc (F.map _), hn, Category.assoc, Category.assoc,
        ← G.map_comp, ← G.map_comp, d_π, (y E).map_zero, zero_comp]
    choose g hg using this
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro X Y k
      obtain ⟨a, ha⟩ := surj_π (π X ≫ k)
      refine Cofork.IsColimit.hom_ext (L X) ?_
      change F.map (π X) ≫ _ = F.map (π X) ≫ _
      rw [← F.map_comp_assoc, ← ha, F.map_comp_assoc, hg, ← Category.assoc, hn,
        ← Category.assoc (F.map _), hg, Category.assoc, Category.assoc,
        ← G.map_comp, ← G.map_comp, ha]
    · ext P
      have h := hg ((y E).obj P)
      erw [π_y, F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h
      exact h

end Transformations

section Lex

variable [Abelian D] [HasFiniteLimits E]
    (F : FP E ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    [PreservesFiniteLimits (y E ⋙ F)]

set_option backward.isDefEq.respectTransparency false in
private lemma mono {X Y : FP E} (f : X ⟶ Y) [Mono f] : Mono (F.map f) := by
  apply mono_of_cancel_zero
  intro T k hk
  obtain ⟨T₁, p, _, x, hx⟩ := surjective_up_to_refinements_of_epi (F.map (π X)) k
  obtain ⟨a, ha⟩ := surj_π (π X ≫ f)
  have h : (x ≫ F.map ((y E).map a)) ≫ F.map (π Y) = 0 := by
    rw [Category.assoc, ← F.map_comp, ha, F.map_comp, ← Category.assoc, ← hx,
      Category.assoc, hk, comp_zero]
  obtain ⟨T₂, q, _, t, ht⟩ :=
    (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
      (isColimitCoforkMapOfIsColimit' F _ (presentation Y)) _).mp h
  obtain ⟨z, hz, -⟩ := ((IsPullback.of_hasPullback a Y.d).map (y E ⋙ F)).exists_lift
    (q ≫ x) t (by rw [Category.assoc]; exact ht)
  have w : (y E).map (pullback.fst a Y.d) ≫ π X = 0 := by
    rw [← cancel_mono f, Category.assoc, ← ha, ← Functor.map_comp_assoc, pullback.condition]
    simp
  rw [Functor.comp_map] at hz
  rw [← cancel_epi p, hx, ← cancel_epi q, ← Category.assoc, ← hz,
    Category.assoc, ← F.map_comp, w]
  simp

/-- To test left exactness of a right exact functor, check on free objects. -/
theorem lex : PreservesFiniteLimits F :=
  ((Functor.preservesFiniteLimits_tfae F).out 1 4 :).mp fun S h =>
    have := h.mono_f
    ⟨(((Functor.preservesFiniteColimits_tfae F).out 4 1 :).mp inferInstance S h).1,
      mono F S.f⟩

instance (G : E ⥤ D) [G.Additive] [PreservesFiniteLimits G] :
    PreservesFiniteLimits (extend G) :=
  have := preservesFiniteLimits_of_natIso (extendIso G).symm
  lex (extend G)

end Lex

section

variable {F G : FP E ⥤ D} [PreservesFiniteColimits F]

lemma hom_ext {f g : F ⟶ G} (h : ∀ P, f.app ((y E).obj P) = g.app ((y E).obj P)) :
    f = g := by
  apply (bijective F G).1
  ext P
  exact h P

/-- Lift a natural transformation from free objects. -/
def lift (f : y E ⋙ F ⟶ y E ⋙ G) : F ⟶ G :=
  ((bijective F G).2 f).choose

@[simp]
lemma whisker_lift (f : y E ⋙ F ⟶ y E ⋙ G) :
    Functor.whiskerLeft (y E) (lift f) = f :=
  ((bijective F G).2 f).choose_spec

@[simp]
lemma lift_app (f : y E ⋙ F ⟶ y E ⋙ G) (P : E) :
    (lift f).app ((y E).obj P) = f.app P := NatTrans.congr_app (whisker_lift f) P

variable [PreservesFiniteColimits G]

/-- Lift a comparison isomorphism from free objects. -/
def liftIso (f : y E ⋙ F ≅ y E ⋙ G) : F ≅ G where
  hom := lift f.hom
  inv := lift f.inv
  hom_inv_id := hom_ext fun P ↦ by
    rw [NatTrans.comp_app, lift_app, lift_app]
    exact (f.app P).hom_inv_id
  inv_hom_id := hom_ext fun P ↦ by
    rw [NatTrans.comp_app, lift_app, lift_app]
    exact (f.app P).inv_hom_id

@[simp] lemma liftIso_hom_app (f : y E ⋙ F ≅ y E ⋙ G) (P : E) :
    (liftIso f).hom.app ((y E).obj P) = f.hom.app P := lift_app _ _

@[simp] lemma liftIso_inv_app (f : y E ⋙ F ≅ y E ⋙ G) (P : E) :
    (liftIso f).inv.app ((y E).obj P) = f.inv.app P := lift_app _ _

end

end BSD.SharedCat.FP

end OAI.NumberTheory.BirchSwinnertonDyer

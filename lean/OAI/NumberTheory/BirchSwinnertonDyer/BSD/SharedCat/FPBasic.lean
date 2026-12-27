module

public import Mathlib.CategoryTheory.Preadditive.FreydCategory.RightFreyd
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Cokernel completion of an additive category

We use Mathlib's `RightFreyd E` for the category of finitely presented
additive presheaves. Concretely it's defined by presentations, which we
exploit directly to show:

* y:E→FP E preserves limits and lands on projectives.
* FP E has finite colimits.
* If E has finite limits, FP E is abelian.

See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FP.Universal` for extension of functors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive RightFreyd

universe u v u' v'

namespace BSD.SharedCat

/-- Right Freyd category = cokernel completion. -/
abbrev FP (E : Type u) [Category.{v} E] [Preadditive E] := RightFreyd E

namespace FP

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- Canonical embedding. -/
def y (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] :
    E ⥤ FP E :=
  functor E

instance : (y E).Additive := inferInstanceAs (functor E).Additive
instance : (y E).Full := inferInstanceAs (functor E).Full
instance : (y E).Faithful := inferInstanceAs (functor E).Faithful

omit [HasFiniteBiproducts E] in
/-- Presentation arrow. -/
abbrev arr (X : FP E) : Arrow E := X.as

instance instBiprod : HasFiniteBiproducts (FP E) := by
  constructor
  intro J
  have : HasFiniteProducts (Arrow E) := ⟨fun _ => inferInstance⟩
  have : HasFiniteBiproducts (Arrow E) := .of_hasFiniteProducts
  constructor
  intro F
  exact inferInstanceAs (HasBiproduct ((quotient E).obj ∘ (arr ∘ F)))

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

instance instColimits : HasFiniteColimits (FP E) :=
  have : HasCoequalizers (FP E) := hasCoequalizers_of_hasCokernels
  hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

abbrev gen (X : FP E) := X.arr.right
abbrev rel (X : FP E) := X.arr.left
abbrev d (X : FP E) : X.rel ⟶ X.gen := X.arr.hom

variable {X Y Z : FP E} {P Q : E}

section
set_option backward.isDefEq.respectTransparency false

abbrev pArrow (X : FP E) (f : P ⟶ X.gen) : (rightFunctor E).obj P ⟶ X.arr :=
  Arrow.homMk 0 f (by simp [rightFunctor])

/-- Presentation projection. -/
def π (X : FP E) : (y E).obj X.gen ⟶ X :=
  (quotient E).map (pArrow X (𝟙 X.gen))

instance (X : FP E) : Epi (π X) :=
  have : IsIso (pArrow X (𝟙 X.gen)).right := inferInstanceAs (IsIso (𝟙 X.gen))
  epi_of_isIso_right (pArrow X (𝟙 X.gen))

lemma map_π (f : (rightFunctor E).obj P ⟶ X.arr) :
    (y E).map f.right ≫ π X = (quotient E).map f := by
  refine ((quotient E).map_comp ((rightFunctor E).map f.right) (pArrow X (𝟙 _))).symm.trans ?_
  apply eq_of_rightHomotopy
  refine ⟨0, ?_⟩
  rw [Arrow.comp_right]
  change f.right ≫ 𝟙 _ - f.right = _
  rw [Category.comp_id, sub_self, zero_comp]

lemma surj_π (f : (y E).obj P ⟶ X) :
    ∃ a, (y E).map a ≫ π X = f := by
  obtain ⟨f, rfl⟩ := (quotient E).map_surjective f
  exact ⟨_, map_π f⟩

lemma map_π_zero (a : P ⟶ X.gen) :
    (y E).map a ≫ π X = 0 ↔ ∃ b, b ≫ X.d = a := by
  rw [show a = (pArrow X a).right from rfl, map_π, quotient_map_eq_zero_iff]
  constructor
  · rintro ⟨⟨b, hb⟩⟩
    exact ⟨b, by simpa using hb.symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨b, by simpa using hb.symm⟩⟩

@[reassoc] lemma π_quot (f : X.arr ⟶ Y.arr) :
    π X ≫ (quotient E).map f = (y E).map f.right ≫ π Y := by
  unfold π
  rw [← Functor.map_comp, ← map_π]
  rw [Arrow.comp_right]
  change (y E).map (𝟙 _ ≫ f.right) ≫ π Y = _ ≫ π Y
  rw [Category.id_comp]

@[reassoc (attr := simp)] lemma d_π (X : FP E) : (y E).map X.d ≫ π X = 0 :=
  (map_π_zero _).2 ⟨𝟙 _, Category.id_comp _⟩

lemma desc_π (X : FP E) {Y : FP E} (g : (y E).obj X.gen ⟶ Y) (h : (y E).map X.d ≫ g = 0) :
    ∃ f, π X ≫ f = g := by
  obtain ⟨a, rfl⟩ := surj_π g
  rw [← Functor.map_comp_assoc, map_π_zero] at h
  obtain ⟨b, h⟩ := h
  exact ⟨_, π_quot (X := X) (Y := Y) (Arrow.homMk b a h)⟩

end

def presentation (X : FP E) :
    IsColimit (CokernelCofork.ofπ (π X) (d_π X)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun g h => ⟨_, (X.desc_π g h).choose_spec⟩

/-! ## Testing limits on free objects -/

set_option backward.isDefEq.respectTransparency false in
private lemma nonempty_isLimit {J : Type u'} [Category.{v'} J]
    {F : J ⥤ FP E} (c : Cone F)
    (exist : ∀ (P : E) (s : (j : J) → ((y E).obj P ⟶ F.obj j)),
      (∀ ⦃i j⦄ (f : i ⟶ j), s i ≫ F.map f = s j) →
      ∃ m, ∀ j, m ≫ c.π.app j = s j)
    (uniq : ∀ (P : E) (f g : (y E).obj P ⟶ c.pt),
      (∀ j, f ≫ c.π.app j = g ≫ c.π.app j) → f = g) :
    Nonempty (IsLimit c) := by
  have (s : Cone F) : ∃ m, ∀ j, m ≫ c.π.app j = s.π.app j := by
    obtain ⟨m, hm⟩ := exist _ (fun j ↦ π s.pt ≫ s.π.app j) (by intros; simp)
    obtain ⟨f, hf⟩ := s.pt.desc_π m (by apply uniq; intro j; simp [hm])
    exact ⟨f, fun j ↦ by rw [← cancel_epi (π s.pt), ← Category.assoc, hf, hm]⟩
  choose m hm using this
  refine ⟨⟨m, hm, fun s f hf ↦ ?_⟩⟩
  rw [← cancel_epi (π s.pt)]
  apply uniq
  intro j
  simp [hm, hf]
set_option backward.isDefEq.respectTransparency false in
instance : PreservesLimitsOfSize.{v', u'} (y E) where
  preservesLimitsOfShape {J _} := ⟨fun {F} ↦ ⟨fun {c} hc ↦ by
    apply nonempty_isLimit
    · intro P s hs
      change ∀ ⦃i j⦄ (f : i ⟶ j), s i ≫ (y E).map (F.map f) = s j at hs
      let t : Cone F := ⟨P, fun j => (y E).preimage (s j), fun i j f => by
        erw [Functor.const_obj_map, Category.id_comp]
        apply (y E).map_injective
        simp [hs]⟩
      refine ⟨(y E).map (hc.lift t), fun j ↦ ?_⟩
      rw [Functor.mapCone_π_app, ← Functor.map_comp, hc.fac]
      exact Functor.map_preimage _ _
    · intro P f g h
      obtain ⟨f, rfl⟩ := (y E).map_surjective f
      obtain ⟨g, rfl⟩ := (y E).map_surjective g
      refine (y E).congr_map (hc.hom_ext fun j ↦ (y E).map_injective ?_)
      simpa using h j ⟩⟩

def isKernel (i : X ⟶ Y) (f : Y ⟶ Z) (h : i ≫ f = 0) [Mono i]
    (exist : ∀ (P : E) (k : (y E).obj P ⟶ Y), k ≫ f = 0 → ∃ m, m ≫ i = k) :
    IsLimit (KernelFork.ofι i h) := by
  refine KernelFork.IsLimit.ofι' _ _ fun {A} k hk => Nonempty.some ?_
  obtain ⟨m, hm⟩ := exist _ (π A ≫ k) (by simp [hk])
  obtain ⟨l, hl⟩ := A.desc_π m (by rw [← cancel_mono i]; simp [hm])
  exact ⟨l, by rw [← cancel_epi (π A), ← Category.assoc, hl, hm]⟩

/-! ## Cokernels -/

lemma πCandidate (f : X.arr ⟶ Y.arr) :
    π Y ≫ (quotient E).map (Candidate.π f) = π ((quotient E).obj (Candidate.cokernel f)) := by
  erw [π_quot (X := Y) (Y := (quotient E).obj (Candidate.cokernel f)) (Candidate.π f)]
  erw [show (Candidate.π f).right = 𝟙 _ from rfl, (y E).map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Free-element criterion for exactness at a cokernel. -/
lemma lift_image (f : X ⟶ Y) (k : (y E).obj P ⟶ Y)
    (h : k ≫ cokernel.π f = 0) : ∃ t, t ≫ f = k := by
  obtain ⟨f, rfl⟩ := (quotient E).map_surjective f
  obtain ⟨a, rfl⟩ := surj_π k
  let Z : FP E := (quotient E).obj (Candidate.cokernel f)
  let q : Y ⟶ Z := (quotient E).map (Candidate.π f)
  have hd : (quotient E).map f ≫ q = 0 := (Candidate.cokernelCofork f).condition
  have hq : π Y ≫ q = π Z := πCandidate f

  have : (y E).map a ≫ π Z = 0 := by
    erw [← hq, ← cokernel.π_desc _ _ hd, ← Category.assoc, ← Category.assoc, h, zero_comp]
  obtain ⟨b, rfl⟩ := (map_π_zero (X := Z) _).mp this
  change P ⟶ Y.rel ⊞ X.gen at b
  refine ⟨(y E).map (b ≫ biprod.snd) ≫ π X, ?_⟩
  erw [Category.assoc, π_quot f]
  have : b ≫ Z.d = (b ≫ biprod.fst) ≫ Y.d + (b ≫ biprod.snd) ≫ f.right := by
    rw [Category.assoc, Category.assoc, ← comp_add]
    congr 1
    exact biprod.desc_eq
  erw [this, Functor.map_add, add_comp, (y E).map_comp_assoc _ Y.d, d_π, comp_zero, zero_add,
    ← Functor.map_comp_assoc]

instance (P : E) : Projective ((y E).obj P) where
  factors f e _ := lift_image _ _ (by rw [cokernel.π_of_epi, comp_zero])

instance : IsNormalMonoCategory (FP E) where
  normalMonoOfMono f _ :=
    ⟨_, _, cokernel.condition f, isKernel _ _ _ fun _ => lift_image f⟩

/-! ## Finite limits case

Assume now also that E has finite limits. Pulling back relations
yields a weak kernel on free elements; twice yields kernels.
-/

variable [HasFiniteLimits E]

private lemma weakKer (f : X ⟶ Y) :
    ∃ (P : E) (g : (y E).obj P ⟶ X), g ≫ f = 0 ∧
      ∀ (S : E) (k : (y E).obj S ⟶ X), k ≫ f = 0 → ∃ m, m ≫ g = k := by
  obtain ⟨a, ha⟩ := surj_π (π X ≫ f)
  refine ⟨pullback a Y.d, (y E).map (pullback.fst ..) ≫ π X, ?_, fun S k hk => ?_⟩
  · rw [Category.assoc, ← ha, ← Functor.map_comp_assoc, pullback.condition]
    simp
  · obtain ⟨b, rfl⟩ := surj_π k
    rw [Category.assoc, ← ha, ← Functor.map_comp_assoc, map_π_zero] at hk
    obtain ⟨t, ht⟩ := hk
    exact ⟨(y E).map (pullback.lift _ _ ht.symm), by rw
      [← Functor.map_comp_assoc, pullback.lift_fst]⟩

instance : HasKernels (FP E) where
  has_limit {X Y} f := ⟨by
    obtain ⟨P, g, hg, hg'⟩ := weakKer f
    obtain ⟨Q, a, ha, ha'⟩ := weakKer g
    let i := cokernel.desc a g ha
    have hi : cokernel.π a ≫ i = g := cokernel.π_desc _ _ _
    have : Mono i := by
      refine mono_of_cancel_zero _ fun {Z} k hk => ?_
      obtain ⟨t, ht⟩ := Projective.factors (π Z ≫ k) (cokernel.π a)
      obtain ⟨m, rfl⟩ := ha' _ t (by rw [← hi, ← Category.assoc, ht, Category.assoc, hk, comp_zero])
      rw [← cancel_epi (π Z), ← ht]
      simp
    have h : i ≫ f = 0 := by rw [← cancel_epi (cokernel.π a), ← Category.assoc, hi, hg, comp_zero]
    refine ⟨_, isKernel i f h fun S k hk => ?_⟩
    obtain ⟨m, rfl⟩ := hg' S k hk
    exact ⟨m ≫ cokernel.π a, by rw [Category.assoc, hi]⟩⟩

instance : IsNormalEpiCategory (FP E) where
  normalEpiOfEpi {X Y} f _ := by
    refine ⟨_, _, kernel.condition f, CokernelCofork.IsColimit.ofπ' _ _ fun {Z} k hk =>
      Nonempty.some ?_⟩
    have h {T : FP E} (a : T ⟶ X) (ha : a ≫ f = 0) : a ≫ k = 0 := by
      rw [← kernel.lift_ι f _ ha, Category.assoc, hk, comp_zero]
    obtain ⟨t, ht⟩ := Projective.factors (π Y) f
    obtain ⟨d, hd⟩ := Y.desc_π (t ≫ k) (by rw [← Category.assoc, h]; simp [ht])
    obtain ⟨b, hb⟩ := Projective.factors (π X ≫ f) (π Y)
    refine ⟨d, ?_⟩
    rw [← cancel_epi (π X), ← Category.assoc, ← hb, Category.assoc, hd,
      ← Category.assoc, ← sub_eq_zero, ← sub_comp]
    exact h _ (by simp [ht, hb])

instance : Abelian (FP E) where

end FP

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

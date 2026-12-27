/-
Cone assembly and accompanying limit arguments here adapt (with changes)
Mathlib's CategoryTheory.Limits.Pi. Credit notice for that source (not
authorship of this file); license copy `LICENSE` at the repository root:

Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.CategoryTheory.Pi.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Products of abelian categories

We provide abelian structure on `∀ i, C i`, using limits in product categories;
we need universe-polymorphic analogues of some constructions from
Kim Morrison's `CategoryTheory.Limits.Pi` (mathlib, Apache 2.0).
-/
@[expose] public section

universe w v v' u u'

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.Pi
open _root_.CategoryTheory _root_.CategoryTheory.Pi

open Limits BSD.SharedCat

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {X Y Z : ∀ i, C i}

private lemma eu {A : I → Type*} (p : (i : I) → A i → Prop)
    (h : ∃! x : ∀ i, A i, ∀ i, p i (x i)) (i : I) :
    ∃! a, p i a := by
  classical
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨_, hx i, fun a ha => ?_⟩
  simpa using congrFun (hu (Function.update x i a)
    ((Function.forall_update_iff x p).mpr ⟨ha, fun j _ => hx j⟩)) i

variable {J : Type*} [Category* J] {F : J ⥤ ∀ i, C i}

section Limits

/-- Assembling a cone. -/
def coneMk (c : ∀ i, Cone (F ⋙ eval C i)) : Cone F where
  pt i := (c i).pt
  π :=
    { app := fun j i => (c i).π.app j
      naturality := fun _ _ f => funext fun i => (c i).π.naturality f }

/-- A cone is limiting iff each component is (reverse direction). -/
def isLimitOfEval {c : Cone F} (h : ∀ i, IsLimit ((eval C i).mapCone c)) : IsLimit c where
  lift s i := (h i).lift ((eval C i).mapCone s)
  fac s j := funext fun i => (h i).fac ((eval C i).mapCone s) j
  uniq s m hm := funext fun i => (h i).uniq ((eval C i).mapCone s) (m i)
    (fun j => congrFun (hm j) i)

lemma hasLimit [∀ i, HasLimit (F ⋙ eval C i)] : HasLimit F :=
  .mk ⟨coneMk (fun _ => limit.cone _), isLimitOfEval fun _ => limit.isLimit _⟩

instance [∀ i, HasLimitsOfShape J (C i)] : HasLimitsOfShape J (∀ i, C i) where
  has_limit _ := hasLimit

instance [∀ i, HasFiniteLimits (C i)] : HasFiniteLimits (∀ i, C i) where
  out _ := inferInstance

instance evalPreservesLimits (i : I) : PreservesLimitsOfSize (eval C i) := by
  classical
  refine ⟨fun {J} _ => ⟨fun {F} => ⟨fun {c} hc => ⟨.ofExistsUnique ?_⟩⟩⟩⟩
  intro s
  obtain ⟨s, rfl⟩ : ∃ t : ∀ j, Cone (F ⋙ eval C j), s = t i :=
    ⟨Function.update (fun j => (eval C j).mapCone c) i s, by rw [Function.update_self]⟩
  refine eu (fun j (l : (s j).pt ⟶ c.pt j) =>
    ∀ k, l ≫ c.π.app k j = (s j).π.app k) ?_ i
  refine ⟨hc.lift (coneMk s), fun j k => congrFun (hc.fac (coneMk s) k) j, fun l h =>
    hc.uniq (coneMk s) l fun k => funext fun j => h j k⟩

lemma mono_iff (f : X ⟶ Y) : Mono f ↔ ∀ i, Mono (f i) := by
  constructor
  · intro _ i
    change Mono ((eval C i).map f)
    infer_instance
  · intro h
    constructor
    intro _ _ _ h'
    exact funext fun i => (cancel_mono (f i)).mp (congrFun h' i)

variable {A : Type*} [Category* A]

lemma preservesLimitOfEval (H : A ⥤ ∀ i, C i) (K : J ⥤ A)
    (h : ∀ i, PreservesLimit K (H ⋙ eval C i)) : PreservesLimit K H where
  preserves hc := ⟨isLimitOfEval fun i => isLimitOfPreserves (H ⋙ eval C i) hc⟩

lemma preservesFiniteLimitsOfEval (H : A ⥤ ∀ i, C i)
    (h : ∀ i, PreservesFiniteLimits (H ⋙ eval C i)) : PreservesFiniteLimits H where
  preservesFiniteLimits _ := ⟨preservesLimitOfEval _ _ fun _ => inferInstance⟩

instance (H : ∀ i, A ⥤ C i) [∀ i, PreservesLimitsOfShape J (H i)] :
    PreservesLimitsOfShape J (Functor.pi' H) :=
  ⟨fun {K} => preservesLimitOfEval _ _ fun i =>
    inferInstanceAs (PreservesLimit K (H i))⟩

instance (H : ∀ i, A ⥤ C i) [∀ i, PreservesFiniteLimits (H i)] :
    PreservesFiniteLimits (Functor.pi' H) where
  preservesFiniteLimits _ := inferInstance

variable {D : I → Type u'} [∀ i, Category.{v'} (D i)]

instance (H : ∀ i, C i ⥤ D i) [∀ i, PreservesLimitsOfShape J (H i)] :
    PreservesLimitsOfShape J (Functor.pi H) :=
  inferInstanceAs (PreservesLimitsOfShape J (Functor.pi' fun i => eval C i ⋙ H i))

instance (H : ∀ i, C i ⥤ D i) [∀ i, PreservesFiniteLimits (H i)] :
    PreservesFiniteLimits (Functor.pi H) where
  preservesFiniteLimits _ := inferInstance

instance {K : Type*} (f : K → I) : PreservesLimitsOfSize (comap C f) :=
  ⟨fun {J} _ =>
    inferInstanceAs (PreservesLimitsOfShape J (Functor.pi' fun k => eval C (f k)))⟩

end Limits

section Colimits

/-- Assembling a cocone. -/
def coconeMk (c : ∀ i, Cocone (F ⋙ eval C i)) : Cocone F where
  pt i := (c i).pt
  ι :=
    { app := fun j i => (c i).ι.app j
      naturality := fun _ _ f => funext fun i => (c i).ι.naturality f }

/-- A cocone is colimiting iff each component is (reverse direction). -/
def isColimitOfEval {c : Cocone F} (h : ∀ i, IsColimit ((eval C i).mapCocone c)) : IsColimit c where
  desc s i := (h i).desc ((eval C i).mapCocone s)
  fac s j := funext fun i => (h i).fac ((eval C i).mapCocone s) j
  uniq s m hm := funext fun i => (h i).uniq ((eval C i).mapCocone s) (m i)
    (fun j => congrFun (hm j) i)

lemma hasColimit [∀ i, HasColimit (F ⋙ eval C i)] : HasColimit F :=
  .mk ⟨coconeMk (fun _ => colimit.cocone _), isColimitOfEval fun _ => colimit.isColimit _⟩

instance [∀ i, HasColimitsOfShape J (C i)] : HasColimitsOfShape J (∀ i, C i) where
  has_colimit _ := hasColimit

instance [∀ i, HasFiniteColimits (C i)] : HasFiniteColimits (∀ i, C i) where
  out _ := inferInstance

instance evalPreservesColimits (i : I) : PreservesColimitsOfSize (eval C i) := by
  classical
  refine ⟨fun {J} _ => ⟨fun {F} => ⟨fun {c} hc => ⟨.ofExistsUnique ?_⟩⟩⟩⟩
  intro s
  obtain ⟨s, rfl⟩ : ∃ t : ∀ j, Cocone (F ⋙ eval C j), s = t i :=
    ⟨Function.update (fun j => (eval C j).mapCocone c) i s, by rw [Function.update_self]⟩
  refine eu (fun j (l : c.pt j ⟶ (s j).pt) =>
    ∀ k, c.ι.app k j ≫ l = (s j).ι.app k) ?_ i
  refine ⟨hc.desc (coconeMk s), fun j k => congrFun (hc.fac (coconeMk s) k) j, fun l h =>
    hc.uniq (coconeMk s) l fun k => funext fun j => h j k⟩

lemma epi_iff (f : X ⟶ Y) : Epi f ↔ ∀ i, Epi (f i) := by
  constructor
  · intro _ i
    change Epi ((eval C i).map f)
    infer_instance
  · intro h
    constructor
    intro _ _ _ h'
    exact funext fun i => (cancel_epi (f i)).mp (congrFun h' i)

variable {A : Type*} [Category* A]

lemma preservesColimitOfEval (H : A ⥤ ∀ i, C i) (K : J ⥤ A)
    (h : ∀ i, PreservesColimit K (H ⋙ eval C i)) : PreservesColimit K H where
  preserves hc := ⟨isColimitOfEval fun i => isColimitOfPreserves (H ⋙ eval C i) hc⟩

lemma preservesFiniteColimitsOfEval (H : A ⥤ ∀ i, C i)
    (h : ∀ i, PreservesFiniteColimits (H ⋙ eval C i)) : PreservesFiniteColimits H where
  preservesFiniteColimits _ := ⟨preservesColimitOfEval _ _ fun _ => inferInstance⟩

instance (H : ∀ i, A ⥤ C i) [∀ i, PreservesColimitsOfShape J (H i)] :
    PreservesColimitsOfShape J (Functor.pi' H) :=
  ⟨fun {K} => preservesColimitOfEval _ _ fun i =>
    inferInstanceAs (PreservesColimit K (H i))⟩

instance (H : ∀ i, A ⥤ C i) [∀ i, PreservesFiniteColimits (H i)] :
    PreservesFiniteColimits (Functor.pi' H) where
  preservesFiniteColimits _ := inferInstance

variable {D : I → Type u'} [∀ i, Category.{v'} (D i)]

instance (H : ∀ i, C i ⥤ D i) [∀ i, PreservesColimitsOfShape J (H i)] :
    PreservesColimitsOfShape J (Functor.pi H) :=
  inferInstanceAs (PreservesColimitsOfShape J (Functor.pi' fun i => eval C i ⋙ H i))

instance (H : ∀ i, C i ⥤ D i) [∀ i, PreservesFiniteColimits (H i)] :
    PreservesFiniteColimits (Functor.pi H) where
  preservesFiniteColimits _ := inferInstance

instance {K : Type*} (f : K → I) : PreservesColimitsOfSize (comap C f) :=
  ⟨fun {J} _ =>
    inferInstanceAs (PreservesColimitsOfShape J (Functor.pi' fun k => eval C (f k)))⟩

end Colimits

section Preadditive

variable [∀ i, Preadditive (C i)]

instance : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f g h := funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i)

@[simp] lemma hom_zero_apply (i : I) : (0 : X ⟶ Y) i = 0 := rfl

@[simp] lemma hom_add_apply (f g : X ⟶ Y) (i : I) : (f + g) i = f i + g i := rfl

@[simp] lemma hom_sub_apply (f g : X ⟶ Y) (i : I) : (f - g) i = f i - g i := rfl

@[simp] lemma hom_neg_apply (f : X ⟶ Y) (i : I) : (-f) i = -f i := rfl

instance (i : I) : (eval C i).Additive where
  map_add := by intros; rfl

@[simp] lemma hom_sum_apply {α : Type*} (s : Finset α) (f : α → (X ⟶ Y)) (i : I) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  (eval C i).map_sum _ _

lemma isZero_iff : IsZero X ↔ ∀ i, IsZero (X i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact funext_iff

variable {A : Type*} [Category* A] [Preadditive A]
variable {D : I → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]

instance (H : ∀ i, A ⥤ C i) [∀ i, (H i).Additive] : (Functor.pi' H).Additive where
  map_add := funext fun i => (H i).map_add

instance (H : ∀ i, C i ⥤ D i) [∀ i, (H i).Additive] : (Functor.pi H).Additive where
  map_add := funext fun i => (H i).map_add

instance {K : Type*} (f : K → I) : (comap C f).Additive where
  map_add := rfl

instance [∀ i, IsNormalMonoCategory (C i)] : IsNormalMonoCategory (∀ i, C i) where
  normalMonoOfMono f hf := by
    have := (mono_iff f).mp hf
    let n i := normalMonoOfMono (f i)
    refine ⟨⟨fun i => (n i).Z, fun i => (n i).g, funext fun i => (n i).w,
      KernelFork.IsLimit.ofι' _ _ ?_⟩⟩
    intro _ k h
    let l i := NormalMono.lift' (f i) (k i) (congrFun h i)
    exact ⟨fun i => (l i).1, funext fun i => (l i).2⟩

instance [∀ i, IsNormalEpiCategory (C i)] : IsNormalEpiCategory (∀ i, C i) where
  normalEpiOfEpi f hf := by
    have := (epi_iff f).mp hf
    let n i := normalEpiOfEpi (f i)
    refine ⟨⟨fun i => (n i).W, fun i => (n i).g, funext fun i => (n i).w,
      CokernelCofork.IsColimit.ofπ' _ _ ?_⟩⟩
    intro _ k h
    let l i := NormalEpi.desc' (f i) (k i) (congrFun h i)
    exact ⟨fun i => (l i).1, funext fun i => (l i).2⟩

end Preadditive

variable [∀ i, Abelian (C i)]

instance : Abelian (∀ i, C i) where

lemma exact_iff (S : ShortComplex (∀ i, C i)) :
    S.Exact ↔ ∀ i, (S.map (eval C i)).Exact := by
  refine ⟨fun h i => h.map _, fun h => ?_⟩
  simp only [ShortComplex.exact_iff_isZero_homology] at h ⊢
  exact isZero_iff.mpr fun i => (h i).of_iso (S.mapHomologyIso (eval C i)).symm

lemma shortExact_iff (S : ShortComplex (∀ i, C i)) :
    S.ShortExact ↔ ∀ i, (S.map (eval C i)).ShortExact := by
  refine ⟨fun h i => h.map_of_exact _, fun h => ?_⟩
  exact {
    exact := (exact_iff S).mpr fun i => (h i).exact
    mono_f := (mono_iff _).mpr fun i => (h i).mono_f
    epi_g := (epi_iff _).mpr fun i => (h i).epi_g
  }

/-- Assembling a short complex. -/
@[simps]
def shortComplex (S : ∀ i, ShortComplex (C i)) : ShortComplex (∀ i, C i) where
  X₁ i := (S i).X₁
  X₂ i := (S i).X₂
  X₃ i := (S i).X₃
  f i := (S i).f
  g i := (S i).g
  zero := funext fun i => (S i).zero

@[simp] lemma shortComplex_eval (S : ∀ i, ShortComplex (C i)) (i : I) :
    (shortComplex S).map (eval C i) = S i := rfl

end CategoryTheory.Pi

namespace CategoryTheory.Subobject
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits BSD.SharedCat

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable {X Y : ∀ i, C i}

/-- A component subobject in a product category. -/
def evalPi (S : Subobject X) (i : I) : Subobject (X i) := fmap (Pi.eval C i) S

lemma fmap_eval (S : Subobject X) (i : I) : fmap (Pi.eval C i) S = S.evalPi i := rfl

lemma le_iff_evalPi {S T : Subobject X} :
    S ≤ T ↔ ∀ i, S.evalPi i ≤ T.evalPi i := by
  simp only [evalPi]
  refine ⟨fun h i => fmap_mono _ h, fun h => ?_⟩
  simp only [fmap_eq_mk] at h
  let g i := ofMkLEMk _ _ (h i)
  exact le_of_comm (fun i => g i)
    (funext fun i => ofMkLEMk_comp (h i))

lemma evalPi_ext {S T : Subobject X} (h : ∀ i, S.evalPi i = T.evalPi i) : S = T :=
  le_antisymm (le_iff_evalPi.mpr fun i => (h i).le) (le_iff_evalPi.mpr fun i => (h i).ge)

/-- Assembling component inclusions. -/
def piArrow (S : ∀ i, Subobject (X i)) : (fun i => (S i : C i)) ⟶ X :=
  fun i => (S i).arrow

omit [∀ i, Abelian (C i)] in
@[simp] lemma piArrow_apply (S : ∀ i, Subobject (X i)) (i : I) :
    piArrow S i = (S i).arrow := rfl

instance piArrow_mono (S : ∀ i, Subobject (X i)) : Mono (piArrow S) :=
  (Pi.mono_iff _).mpr fun i => inferInstanceAs (Mono (S i).arrow)

/-- Assembling component subobjects. -/
def pi (S : ∀ i, Subobject (X i)) : Subobject X :=
  mk (piArrow S)

@[simp] lemma evalPi_pi (S : ∀ i, Subobject (X i)) (i : I) :
    (pi S).evalPi i = S i := by
  rw [evalPi, pi, fmap_mk]
  change imageSubobject (S i).arrow = _
  rw [imageSubobject_mono, mk_arrow]

@[simp] lemma pi_evalPi (S : Subobject X) : pi S.evalPi = S :=
  evalPi_ext (evalPi_pi _)

@[simp] lemma pi_le_pi {S T : ∀ i, Subobject (X i)} :
    pi S ≤ pi T ↔ ∀ i, S i ≤ T i := by
  rw [le_iff_evalPi]
  simp

/-- Subobjects in a product category identify with families, as posets. -/
def evalPiOrderIso (X : ∀ i, C i) : Subobject X ≃o ∀ i, Subobject (X i) where
  toFun := evalPi
  invFun := pi
  left_inv := pi_evalPi
  right_inv S := funext (evalPi_pi S)
  map_rel_iff' := le_iff_evalPi.symm

@[simp] lemma evalPi_image (f : X ⟶ Y) (i : I) :
    (imageSubobject f).evalPi i = imageSubobject (f i) :=
  fmap_image (Pi.eval C i) f

@[simp] lemma evalPi_kernel (f : X ⟶ Y) (i : I) :
    (kernelSubobject f).evalPi i = kernelSubobject (f i) :=
  fmap_kernel (Pi.eval C i) f

lemma evalPi_mk (f : X ⟶ Y) [Mono f] (i : I) :
    (mk f).evalPi i = imageSubobject (f i) :=
  fmap_mk (Pi.eval C i) f

@[simp] lemma evalPi_push (S : Subobject X) (f : X ⟶ Y) (i : I) :
    (S.push f).evalPi i = (S.evalPi i).push (f i) :=
  fmap_push (Pi.eval C i) f S

@[simp] lemma evalPi_pull (S : Subobject Y) (f : X ⟶ Y) (i : I) :
    (S.pull f).evalPi i = (S.evalPi i).pull (f i) :=
  fmap_pull (Pi.eval C i) f S

@[simp] lemma evalPi_top (i : I) : (⊤ : Subobject X).evalPi i = ⊤ :=
  fmap_top (Pi.eval C i)

@[simp] lemma evalPi_bot (i : I) : (⊥ : Subobject X).evalPi i = ⊥ :=
  fmap_bot (Pi.eval C i)

@[simp] lemma evalPi_sup (S T : Subobject X) (i : I) :
    (S ⊔ T).evalPi i = S.evalPi i ⊔ T.evalPi i :=
  fmap_sup (Pi.eval C i) S T

@[simp] lemma evalPi_inf (S T : Subobject X) (i : I) :
    (S ⊓ T).evalPi i = S.evalPi i ⊓ T.evalPi i :=
  fmap_inf (Pi.eval C i) S T

lemma evalPi_fmap_pi {D : I → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Abelian (D i)]
    (F : ∀ i, C i ⥤ D i) (S : Subobject X) (i : I) :
    (S.fmap (Functor.pi F)).evalPi i = (S.evalPi i).fmap (F i) := by
  rw [evalPi, ← fmap_comp]
  exact fmap_comp_of_mono (Pi.eval C i) (F i) S

lemma evalPi_fmap_pi' {A : Type*} [Category* A] {Z : A}
    (F : ∀ i, A ⥤ C i) (S : Subobject Z) (i : I) :
    (S.fmap (Functor.pi' F)).evalPi i = S.fmap (F i) :=
  (fmap_comp _ (Pi.eval C i) S).symm

lemma evalPi_fmap_comap {J : Type*} (f : J → I) (S : Subobject X) (j : J) :
    (S.fmap (Pi.comap C f)).evalPi j = S.evalPi (f j) :=
  (fmap_comp _ (Pi.eval _ j) S).symm

variable [∀ i, SubobjectComplete (C i)]

instance : SubobjectComplete (∀ i, C i) where
  exists_isLUB {X} s := by
    refine ⟨pi (fun i => ⨆ x ∈ s, x.evalPi i), ?_, ?_⟩
    · intro x hx
      refine le_iff_evalPi.mpr fun i => ?_
      rw [evalPi_pi]
      exact le_iSup₂ (f := fun x (_ : x ∈ s) => x.evalPi i) x hx
    · intro y hy
      refine le_iff_evalPi.mpr fun i => ?_
      rw [evalPi_pi]
      exact iSup₂_le fun _ hx => le_iff_evalPi.mp (hy hx) i

lemma evalPi_iSup {J : Sort*} (S : J → Subobject X) (i : I) :
    (⨆ j, S j).evalPi i = ⨆ j, (S j).evalPi i :=
  (congrFun ((evalPiOrderIso X).map_iSup S) i).trans iSup_apply

lemma evalPi_iInf {J : Sort*} (S : J → Subobject X) (i : I) :
    (⨅ j, S j).evalPi i = ⨅ j, (S j).evalPi i :=
  (congrFun ((evalPiOrderIso X).map_iInf S) i).trans iInf_apply

end CategoryTheory.Subobject

end OAI.NumberTheory.BirchSwinnertonDyer

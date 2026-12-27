module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

/-!
# Serre quotients

Instances and small API for mathlib's concrete localization by a Serre class.

* `P : ObjectProperty C` with `[P.IsSerreClass]`
* `P.isoModSerre.Localization` the quotient category
* `P.isoModSerre.Q` the quotient functor

Use this import for canonical instances rather than adding your own.
-/

@[expose] public section

noncomputable section

universe v v' u u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.Serre

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P : ObjectProperty C) [P.IsSerreClass]
local notation "W" => P.isoModSerre
local notation "Q" => P.isoModSerre.Q
local notation "Cq" => P.isoModSerre.Localization

instance : Abelian Cq := ObjectProperty.SerreClassLocalization.abelian Q P

instance : PreservesFiniteLimits Q :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits Q P

instance : PreservesFiniteColimits Q :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits Q P

/-- Induction on objects: `induction X using OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.ind`. -/
@[elab_as_elim]
def ind {motive : Cq → Sort*} (obj : ∀ X : C, motive ((Q).obj X))
    (A : Cq) : motive A :=
  obj ((Localization.Construction.objEquiv W).symm A)

variable {X Y Z : C}

/-- Clear a denominator on the left. -/
theorem exists_roof (f : (Q).obj X ⟶ (Q).obj Y) :
    ∃ (Z : C) (s : Z ⟶ X) (g : Z ⟶ Y), W s ∧ (Q).map s ≫ f = (Q).map g := by
  obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction Q W f
  exact ⟨_, φ.s, φ.f, φ.hs, φ.map_s_comp_map _ _⟩

/-- Clear a denominator on the right. -/
theorem exists_coroof (f : (Q).obj X ⟶ (Q).obj Y) :
    ∃ (Z : C) (s : Y ⟶ Z) (g : X ⟶ Z), W s ∧ f ≫ (Q).map s = (Q).map g := by
  obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction Q W f
  exact ⟨_, φ.s, φ.f, φ.hs, φ.map_comp_map_s _ _⟩

open Localization.Construction

variable {D : Type u'} [Category.{v'} D] (F : C ⥤ D)

section

variable [Abelian D]

/-- Criterion for an exact functor to descend through `Q`. -/
theorem inverts_of_kills [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ X, P X → IsZero (F.obj X)) : (W).IsInvertedBy F := by
  intro X Y f hf
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff] at hf
  rw [isIso_iff_mono_and_epi, Preadditive.mono_iff_isZero_kernel,
    Preadditive.epi_iff_isZero_cokernel]
  exact ⟨(h _ hf.1).of_iso (PreservesKernel.iso F f).symm,
    (h _ hf.2).of_iso (PreservesCokernel.iso F f).symm⟩

instance [PreservesFiniteLimits F] (h : (W).IsInvertedBy F) :
    PreservesFiniteLimits (lift F h) := by
  rw [← ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff Q P, fac]
  infer_instance

instance [PreservesFiniteColimits F] (h : (W).IsInvertedBy F) :
    PreservesFiniteColimits (lift F h) := by
  rw [← ObjectProperty.SerreClassLocalization.preservesFiniteColimits_comp_iff Q P, fac]
  infer_instance

end

/-!
## Strict lift

Use `Localization.Construction.lift F h`; this has the definitional
object map `(lift F h).obj (Q.obj X) = F.obj X`.

For calculations only on objects `Q.obj X` and arrows between them,
`onHom` below is a version of the map on arrows typed using this
definitional equality to avoid rewriting issues.
-/

variable (h : P.isoModSerre.IsInvertedBy F)

/-- Image by the lifted functor of an arrow between `Q.obj`s. -/
def onHom (f : (Q).obj X ⟶ (Q).obj Y) : F.obj X ⟶ F.obj Y := (lift F h).map f

@[simp] theorem onHom_map (f : X ⟶ Y) : onHom P F h ((Q).map f) = F.map f := by
  have e := Functor.congr_hom (fac F h) f
  change onHom P F h ((Q).map f) = 𝟙 _ ≫ F.map f ≫ 𝟙 _ at e
  simpa using e

theorem lift_map (f : X ⟶ Y) : (lift F h).map ((Q).map f) = F.map f :=
  onHom_map P F h f

@[simp] theorem onHom_id (X : C) : onHom P F h (𝟙 ((Q).obj X)) = 𝟙 (F.obj X) :=
  (lift F h).map_id _

theorem onHom_comp (f : (Q).obj X ⟶ (Q).obj Y) (g : (Q).obj Y ⟶ (Q).obj Z) :
    onHom P F h (f ≫ g) = onHom P F h f ≫ onHom P F h g := (lift F h).map_comp ..

theorem onHom_naturality (G : C ⥤ D) (hG : (W).IsInvertedBy G)
    (τ : F ⟶ G) (f : (Q).obj X ⟶ (Q).obj Y) :
    onHom P F h f ≫ τ.app Y = τ.app X ≫ onHom P G hG f := by
  obtain ⟨Z, s, g, hs, he⟩ := exists_roof P f
  have := h s hs
  rw [← cancel_epi (F.map s), ← Category.assoc,
    ← onHom_map P F h s, ← onHom_comp, he, onHom_map, τ.naturality,
    onHom_map, ← Category.assoc, τ.naturality, Category.assoc,
    ← onHom_map P G hG s, ← onHom_comp, he, onHom_map]

end BSD.SharedCat.Serre

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Limits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Category.Grp.Abelian

import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Reduced abelian sheaves form an abelian category

The inclusion into all abelian sheaves preserves limits and colimits,
so transfers abelianness by the coimage-to-image comparison.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Probe

universe u
variable {P : Probe.{u}}

instance : P.toSheaf.Additive where
  map_add := by intros; rfl

instance (U : P.C) : (RAb.eval U).Additive where
  map_add := by intros; rfl


theorem coimageImageComparison_iso {X Y : P.RAb} (f : X ⟶ Y) :
    IsIso (Abelian.coimageImageComparison f) := by
  let i := Abelian.PreservesCoimageImageComparison.iso P.toSheaf f
  exact (isIso_iff_of_reflects_iso _ P.toSheaf).mp
    ((Arrow.isIso_iff_isIso_of_isIso i.hom).mpr (by infer_instance))

instance : Abelian P.RAb :=
  letI : ∀ {X Y : P.RAb} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) :=
    fun f => coimageImageComparison_iso f
  Abelian.ofCoimageImageComparisonIsIso

instance : HasFiniteBiproducts P.RAb := Abelian.hasFiniteBiproducts

namespace RAb

variable {X Y : P.RAb} {U : P.C}

theorem injective (f : X ⟶ Y) [Mono f] : Function.Injective (fun x : X U => f x) :=
  (AddCommGrpCat.mono_iff_injective ((eval U).map f)).mp inferInstance

theorem mono_iff (f : X ⟶ Y) :
    Mono f ↔ ∀ U, Function.Injective (fun x : X U => f x) :=
  ⟨fun _ _ => injective f, fun h => ⟨fun _ _ e =>
    hom_ext _ _ fun x => h _ (congr_apply e x)⟩⟩

theorem app_eq_iff (f : X ⟶ Y) [Mono f] (x x' : X U) : f x = f x' ↔ x = x' :=
  (injective f).eq_iff

theorem loc_surj (f : X ⟶ Y) [Epi f] (y : Y U) :
    Loc (fun a => ∃ x, f x = Y.res a y) := by
  have h := (Sheaf.isLocallySurjective_iff_epi' _ (P.toSheaf.map f)).mpr inferInstance
  exact Presheaf.imageSieve_mem P.top (P.toSheaf.map f).hom (U := Opposite.op U) y

theorem epi_iff (f : X ⟶ Y) :
    Epi f ↔ ∀ ⦃U⦄ (y : Y U), Loc (fun a => ∃ x, f x = Y.res a y) := by
  refine ⟨fun _ _ => loc_surj f, fun h => ⟨?_⟩⟩
  intro Z g k e
  refine hom_ext _ _ fun y => Z.sheaf.sep ((h y).mono ?_)
  rintro V a ⟨x,hx⟩
  rw [g.natural, k.natural, ←hx]
  exact congr_apply e x

@[simp] theorem inv_apply (f : X ⟶ Y) [IsIso f] (x : X U) : inv f (f x) = x :=
  congr_apply (IsIso.hom_inv_id f) x

@[simp] theorem apply_inv (f : X ⟶ Y) [IsIso f] (y : Y U) : f (inv f y) = y :=
  congr_apply (IsIso.inv_hom_id f) y

@[simp] theorem iso_inv_hom (e : X ≅ Y) (x : X U) : e.inv (e.hom x) = x :=
  congr_apply e.hom_inv_id x

@[simp] theorem iso_hom_inv (e : X ≅ Y) (y : Y U) : e.hom (e.inv y) = y :=
  congr_apply e.inv_hom_id y

theorem surjective (f : X ⟶ Y) [IsIso f] : Function.Surjective (fun x : X U => f x) :=
  fun y => ⟨_, apply_inv f y⟩

theorem epi_of_surjective (f : X ⟶ Y) (h : ∀ U, Function.Surjective (fun x : X U => f x)) :
    Epi f :=
  (epi_iff f).mpr fun _ _ => Loc.pure fun _ => h _ _


theorem isIso_iff (f : X ⟶ Y) :
    IsIso f ↔ ∀ U, Function.Bijective (fun x : X U => f x) := by
  refine ⟨fun _ _ => ⟨injective f, surjective f⟩, fun h => ?_⟩
  have := (mono_iff f).mpr fun U => (h U).1
  have := epi_of_surjective f fun U => (h U).2
  exact isIso_of_mono_of_epi f

end RAb
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer

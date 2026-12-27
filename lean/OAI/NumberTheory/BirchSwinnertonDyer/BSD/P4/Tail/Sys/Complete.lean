module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits.IsLimit.LimitEpi

/-!
# Complete systems

Systems with zero limit in the original category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite Filter
open BSD.SharedCat

universe v u

variable {C : Type u} [Category.{v} C]
variable [HasCofilteredLimitsOfSize.{v,v} C]

/-- Limit of the system in the original category. -/
def plain : Sys C ⥤ C := run ⋙ Pro.extension (𝟭 C)

/-- A system is complete if its limit in the original category vanishes. -/
def Complete : ObjectProperty (Sys C) := fun X => IsZero (plain.obj X)

section
variable [Abelian C] [AB5StarOfSize.{v,v} C]

instance : PreservesFiniteLimits (plain (C := C)) := comp_preservesFiniteLimits _ _
instance : PreservesFiniteColimits (plain (C := C)) := comp_preservesFiniteColimits _ _
instance : (plain (C := C)).Additive := Functor.additive_of_preserves_binary_products _

instance : (Complete (C := C)).IsSerreClass :=
  inferInstanceAs (Functor.kernel (plain (C := C))).IsSerreClass

end

lemma complete_iff [HasLimitsOfShape ℝᵒᵖ C] (X : Sys C) :
    Complete X ↔ IsZero (limit X.tw) :=
  let e : plain.obj X ≅ limit X.tw :=
    preservesLimitIso (Pro.extension (𝟭 C)) (X.tw ⋙ Pro.const) ≪≫ lim.mapIso
      (Functor.associator .. ≪≫
       Functor.isoWhiskerLeft X.tw (Pro.constCompExtensionIso _) ≪≫ X.tw.rightUnitor)
  e.isZero_iff

lemma Complete.shift {X : Sys C} (h : Complete X) (d : ℝ) :
    Complete ((shift d).obj X) :=
  IsZero.of_iso h ((Pro.extension (𝟭 C)).mapIso (runShift d X))

variable [Abelian C] [AB5StarOfSize.{v,v} C]

/-- The Nakayama argument for complete systems. -/
lemma Complete.isZero {X : Sys C} (h : Complete X) (e : Epi (tr1 X)) : IsZero X := by
  let := hasCofilteredLimitsOfShape_small.{v} ℝᵒᵖ C
  rw [isZero_iff]
  filter_upwards [(epi_tr1_iff X).mp e] with i he
  let := hasCofilteredLimitsOfShape_small.{v} (Over (op i)) C
  let := hasExactCofilteredLimitsOfShape_small.{v} (Over (op i)) C
  have : Epi (limit.π X.tw (op i)) :=
    (limit.isLimit X.tw).epi_π_of_epi_map _ (fun a => he _ a.unop.le)
  exact IsZero.of_epi (limit.π X.tw (op i)) ((complete_iff X).mp h)

/-- The two size conditions on a system. -/
structure Good (X : Sys C) : Prop where
  strict : Strict X
  complete : Complete X

omit [AB5StarOfSize.{v,v} C] in
lemma Good.shift {X : Sys C} (h : Good X) (d : ℝ) :
    Good ((shift d).obj X) :=
  ⟨h.strict.shift d, h.complete.shift d⟩

lemma Good.of_mono {X Y : Sys C} (f : X ⟶ Y) [Mono f] (h : Good Y) :
    Good X :=
  ⟨h.strict.of_mono f, Complete.prop_of_mono f h.complete⟩

omit [AB5StarOfSize.{v,v} C]

lemma Good.of_limit {J : Type*} [Category* J] (F : J ⥤ Sys C)
    [PreservesLimit F (Sys.shift 1)] [PreservesLimit F plain]
    {c : Cone F} (hc : IsLimit c) (hf : ∀ j, Good (F.obj j)) :
    Good c.pt := by
  refine ⟨strict_of_limit F hc (fun j => (hf j).strict), ?_⟩
  change IsZero (plain.obj c.pt)
  rw [IsZero.iff_id_eq_zero]
  apply (isLimitOfPreserves plain hc).hom_ext
  intro j
  exact IsZero.eq_of_tgt (hf j).complete _ _

lemma Good.of_isZero {X : Sys C} (h : IsZero X) : Good X :=
  ⟨⟨fun _ _ _ => ((Sys.shift 1).map_isZero h).eq_of_tgt ..⟩,
   plain.map_isZero h⟩

lemma Good.biproduct {ι : Type*} [Finite ι] (F : ι → Sys C) [HasBiproduct F] (hf : ∀ i, Good (F i)) :
    Good (⨁ F) := by
  let := Fintype.ofFinite ι
  exact of_limit (Discrete.functor F) (Limits.biproduct.isLimit F) (fun i => hf i.as)

lemma Good.biprod {X Y : Sys C} (hX : Good X) (hY : Good Y) :
    Good (X ⊞ Y) := by
  exact of_limit (pair X Y) (BinaryBiproduct.isBilimit X Y).isLimit
    (by rintro ⟨_|_⟩ <;> assumption)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys

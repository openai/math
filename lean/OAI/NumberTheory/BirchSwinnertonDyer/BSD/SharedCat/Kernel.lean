module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SubobjectComplete
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected

/-!
# Kernel of the localization map

In an abelian category with exact sequential colimits:

* ∪ of kernels of multiplication computes kernel of ι;
* localization preserves jointly monic families into torsion-free targets.

Also generic lemmas on kernel as ∪ of kernels in a connected colimit.
-/

public section

universe v u w w'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable {J : Type w} [Category.{w'} J] [IsConnected J]
variable [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
variable {X : C} {F : J ⥤ C} (α : ∀ j, X ⟶ F.obj j)
  (hn : ∀ ⦃i j⦄ (φ : i ⟶ j), α i ≫ F.map φ = α j) (g : X ⟶ colimit F)
  (h : ∀ j, α j ≫ colimit.ι F j = g)

include hn h

theorem comp_eq_zero_of_colimit {A B : C} (a : A ⟶ X) (ha : a ≫ g = 0)
    (b : X ⟶ B) (hb : ∀ j {T} (k : T ⟶ X), k ≫ α j = 0 → k ≫ b = 0) :
    a ≫ b = 0 := by
  let f : (Functor.const J).obj X ⟶ F :=
    { app := α
      naturality := fun _ _ φ ↦ (Category.id_comp _).trans (hn φ).symm }
  let β := colimit.desc (kernel f) (Cocone.mk X (kernel.ι f))
  have hβ (j) : colimit.ι (kernel f) j ≫ β = (kernel.ι f).app j := colimit.ι_desc _ j
  have he := colim.exact_mapShortComplex (ShortComplex.kernelSequence_exact f)
    (colimit.isColimit (kernel f)) (isColimitConstCocone J X) (colimit.isColimit F) β g
    (fun j ↦ (hβ j).trans (Category.comp_id _).symm)
    (fun j ↦ (Category.id_comp g).trans (h j).symm)
  have hz : β ≫ b = 0 := by
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, hβ, comp_zero]
    apply hb j
    exact NatTrans.congr_app (kernel.condition f) j
  exact he.comp_eq_zero ha hz

theorem kernelSubobject_colimit_le_iff {S : Subobject X} :
    kernelSubobject g ≤ S ↔ ∀ j, kernelSubobject (α j) ≤ S := by
  constructor
  · intro hi j
    rw [← h j] at hi
    exact (kernelSubobject_comp_le ..).trans hi
  · intro hi
    have hz : (kernelSubobject g).arrow ≫ cokernel.π S.arrow = 0 := by
      apply comp_eq_zero_of_colimit α hn g h _ (kernelSubobject_arrow_comp g)
      intro j T k hk
      have hf := Subobject.factors_of_le k (hi j) (kernelSubobject_factors _ k hk)
      rw [← S.factorThru_arrow k hf, Category.assoc, cokernel.condition, comp_zero]
    exact Subobject.le_of_comm _ (Abelian.monoLift_comp _ _ hz)

theorem kernelSubobject_colimit [SubobjectComplete C] :
    kernelSubobject g = ⨆ j, kernelSubobject (α j) :=
  eq_of_forall_ge_iff fun _ ↦ (kernelSubobject_colimit_le_iff α hn g h).trans iSup_le_iff.symm

end

namespace Frac

variable [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
variable (p : Option ℕ) (X : C)

attribute [local instance] IsFiltered.isConnected

theorem kernelSubobject_ι_le_iff {S : Subobject X} :
    kernelSubobject (ι p X) ≤ S ↔ ∀ n, kernelSubobject (block p 0 n • 𝟙 X) ≤ S := by
  apply kernelSubobject_colimit_le_iff (F := tower p X)
    (fun n ↦ block p 0 n • 𝟙 X)
  · intro i j φ
    exact ((base p X).naturality φ).symm.trans (Category.id_comp _)
  · intro n
    exact Eq.trans (Preadditive.nsmul_comp ..) (by
      rw [Category.id_comp]
      exact ι_n_zero ..)

theorem kernelSubobject_ι [SubobjectComplete C] :
    kernelSubobject (ι p X) = ⨆ n, kernelSubobject (block p 0 n • 𝟙 X) :=
  eq_of_forall_ge_iff fun _ ↦ (kernelSubobject_ι_le_iff p X).trans iSup_le_iff.symm

variable {p} {X Y Z : C}

omit [HasExactColimitsOfShape ℕ C] in
/-- If the unit is monic then so is every stage insertion. -/
theorem mono_ι_n_of_mono_ι (h : Mono (ι p X)) (n : ℕ) : Mono (ι_n p X n) := by
  let g := block p 0 n • 𝟙 (obj p X)
  have hg : ι_n p X n ≫ g = ι p X := by
    dsimp only [g]; rw [Preadditive.comp_nsmul, Category.comp_id, ι_n_zero]
  exact mono_of_mono_fac hg

/-- Vanishing in a localization, testing locally on stages. -/
theorem zero_of_stage (f : X ⟶ obj p Y)
    (hf : ∀ (n : ℕ) {T} (k : T ⟶ X) (y : T ⟶ Y),
      k ≫ f = y ≫ ι_n p Y n → k ≫ f = 0) : f = 0 := by
  let c := colimit.cocone (tower p Y)
  suffices f ≫ 𝟙 c.pt = 0 by exact (Category.comp_id f).symm.trans this
  apply (colimit.isColimit (tower p Y)).pullback_zero_ext
  intro n
  rw [Category.comp_id]
  exact hf n _ _ pullback.condition.symm

variable {I : Type*} {V : I → C}

theorem joint_mono_zero (f : ∀ i, X ⟶ V i)
    (hf : ∀ {T} (x : T ⟶ X), (∀ i, x ≫ f i = 0) → x = 0)
    (hm : ∀ i, Mono (ι p (V i)))
    (x : Y ⟶ obj p X) (hx : ∀ i, x ≫ (functor p).map (f i) = 0) :
    x = 0 := by
  apply zero_of_stage
  intro n T k y h
  have hy : y = 0 := by
    apply hf
    intro i
    have := mono_ι_n_of_mono_ι (hm i) n
    rw [← cancel_mono (ι_n p (V i) n), zero_comp, Category.assoc, ← ι_n_map,
      ← Category.assoc, ← h, Category.assoc, hx, comp_zero]
  rw [h, hy, zero_comp]

theorem joint_mono (f : ∀ i, X ⟶ V i)
    (hf : ∀ {T} (x y : T ⟶ X), (∀ i, x ≫ f i = y ≫ f i) → x = y)
    (hm : ∀ i, Mono (ι p (V i)))
    (x y : Y ⟶ obj p X)
    (h : ∀ i, x ≫ (functor p).map (f i) = y ≫ (functor p).map (f i)) : x = y := by
  apply sub_eq_zero.mp
  apply joint_mono_zero f _ hm _ (by simp [h])
  intro _ z hz
  exact hf z 0 (by simpa)

theorem mono_piComparison [HasProduct V] [HasProduct fun i ↦ obj p (V i)]
    (hm : ∀ i, Mono (ι p (V i))) : Mono (piComparison (functor p) V) where
  right_cancellation x y h := joint_mono (Pi.π V) Pi.hom_ext hm x y fun i ↦ by
    rw [← piComparison_comp_π, ← Category.assoc, h, Category.assoc]

theorem mono_ι_iff : Mono (ι p X) ↔ ∀ n, Mono (mult p n • 𝟙 X) := by
  refine ⟨fun h n ↦ ?_, mono_ι⟩
  have := isLocal_obj p X n
  have e : (mult p n • 𝟙 X) ≫ ι p X = ι p X ≫ (mult p n • 𝟙 (obj p X)) := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
  exact mono_of_mono_fac e

omit [HasExactColimitsOfShape ℕ C] in
theorem isZero_iff : IsZero (obj p X) ↔ ι p X = 0 := by
  refine ⟨fun h ↦ h.eq_of_tgt _ _, fun h ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext (isLocal_obj p X) (by simpa)

/-- On a section killed by localization, detect equality to zero by
testing where a single block kills it. -/
theorem zero_of_killed_loc (f : X ⟶ Y) (hf : f ≫ ι p Y = 0)
    (g : X ⟶ Z)
    (hg : ∀ n {T} (k : T ⟶ X), block p 0 n • (k ≫ f) = 0 → k ≫ g = 0) :
    g = 0 := by
  refine (Category.id_comp g).symm.trans ?_
  apply comp_eq_zero_of_colimit (F := tower p Y)
    (fun n ↦ f ≫ (block p 0 n • 𝟙 Y)) _ (f ≫ ι p Y) _
  · rw [Category.id_comp]
    exact hf
  · intro n T k hk
    apply hg n k
    rw [← Category.assoc, Preadditive.comp_nsmul, Category.comp_id] at hk
    exact hk
  · intro i j φ
    rw [Category.assoc]
    exact congrArg (f ≫ ·) (((base p Y).naturality φ).symm.trans (Category.id_comp _))
  · intro j
    rw [Category.assoc, Preadditive.nsmul_comp, Category.id_comp]
    exact congrArg (f ≫ ·) (ι_n_zero ..)

end Frac
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

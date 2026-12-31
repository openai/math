module

public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.ParamArchDefs

/-!
# Archimedean weights

Global archimedean weights and the `LAlg` condition, in the
`L`-algebraic normalization (P8 introduction).
-/

@[expose] public section
noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

open Langlands

variable {F : Type} [Field F] [NumberField F]

namespace GaloisReciprocity

/-- Extend a complex embedding of a number field to the completion. -/
def archExtension (σ : F →+* ℂ) : (InfinitePlace.mk σ).Comp →+* ℂ :=
  (InfinitePlace.mk σ).toPlace.extend σ (fun _ => rfl)

lemma archExtension_isometry (σ : F →+* ℂ) : Isometry (archExtension σ) :=
  Place.isometry_extend _ _ _

@[simp] lemma archExtension_algebraMap (σ : F →+* ℂ) (x : F) :
    archExtension σ (algebraMap F _ x) = σ x :=
  Place.extend_algebraMap ..

abbrev InfFamily (F : Type) [Field F] [NumberField F] :=
  ∀ v : InfinitePlace F, Param (LocalWeil v.Comp)

def archWeightsOf (f : InfFamily F) (σ : F →+* ℂ) : Multiset (ℤ × ℂ) :=
  (f (InfinitePlace.mk σ)).weights (archExtension σ)


lemma arch_weights_extension (f : InfFamily F) (σ : F →+* ℂ)
    (v : InfinitePlace F) (τ : v.Comp →+* ℂ) (hτ : Isometry τ)
    (h : ∀ x, τ (algebraMap F _ x) = σ x) :
    archWeightsOf f σ = (f v).weights τ := by
  have hv : InfinitePlace.mk σ = v := by
    ext x
    change ‖σ x‖ = _
    rw [← h, hτ.norm_map_of_map_zero (map_zero _),Place.norm_algebraMap]
    rfl
  subst v
  have he : archExtension σ = τ := by
    ext x
    apply Place.comp_ext _ (archExtension_isometry σ).continuous hτ.continuous
    simp [h]
  rw [archWeightsOf,he]

lemma archWeightsOf_comp (f : InfFamily F) (v : InfinitePlace F)
    (τ : v.Comp →+* ℂ) (hτ : Isometry τ) :
    archWeightsOf f (τ.comp (algebraMap F _)) = (f v).weights τ :=
  arch_weights_extension f _ v τ hτ (fun _ => rfl)

open Classical in
/-- The j trace at real places; set to zero at complex places. -/
def jTraceOf (f : InfFamily F) (v : InfinitePlace F) : ℂ :=
  if v.IsReal then (f v).char (LocalWeil.j v.Comp) else 0

/-- A weight (angular exponent k, norm exponent s) is L-algebraic
if s + k/2 is an integer. -/
def LIntegral (a : ℤ × ℂ) : Prop :=
  ∃ z : ℤ, a.2 + (a.1:ℂ)/2 = z


lemma lIntegral_iff (a : ℤ × ℂ) :
    LIntegral a ↔ ∃ u v : ℤ, a.1 = u - v ∧ a.2 = ((u:ℂ) + v)/2 := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,u-a.1,by omega, by rw [Int.cast_sub, ← hu]; ring⟩
  · rintro ⟨u,v,hk,hs⟩
    exact ⟨u,by rw [hk,hs,Int.cast_sub]; ring⟩

end GaloisReciprocity

namespace Param

open Langlands.GlobalLanglandsGroup Langlands.GaloisReciprocity

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F} (P : Param (ZF K e))

/-- Archimedean weights at the infinite place determined by σ,
oriented using σ to read the angular exponent. -/
def archWeights : (F →+* ℂ) → Multiset (ℤ × ℂ) := archWeightsOf P.locInf

def jTrace : InfinitePlace F → ℂ := jTraceOf P.locInf

/-- L-algebraic global parameter. -/
def LAlg : Prop :=
  ∀ σ, ∀ a ∈ P.archWeights σ, LIntegral a

/-- Pure radial behavior of weight w. -/
def HasRadial (w : ℤ) : Prop :=
  ∀ σ, ∀ a ∈ P.archWeights σ, a.2 = -(w:ℂ)/2

lemma archWeights_comp (v : InfinitePlace F)
    (τ : v.Comp →+* ℂ) (hτ : Isometry τ) :
    P.archWeights (τ.comp (algebraMap F _)) = (P.locInf v).weights τ :=
  archWeightsOf_comp _ _ _ hτ

end Param
end OAI.NumberTheory.Langlands

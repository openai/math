module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# Using a number field inside a level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open NumberField
open scoped Classical
structure Shire where
  L : Level
  K : IntermediateField ℚ Qbar
  le : K ≤ L.toIntermediateField

namespace Shire

instance : CoeSort Shire Type := ⟨fun F ↦ F.K⟩

variable (F : Shire)

instance : NumberField F := by
  have := FiniteDimensional.of_injective (IntermediateField.inclusion F.le).toLinearMap
    (IntermediateField.inclusion F.le).injective
  exact NumberField.of_module_finite ℚ _

abbrev alg : Algebra F F.L := (IntermediateField.inclusion F.le).toAlgebra

attribute [local instance] alg

def sub (v : AbsPlace) : Place F := (v.res F.L).below F


lemma onto : Function.Surjective F.sub := by
  intro w
  obtain ⟨u,rfl⟩ := Place.below_surjective F F.L w
  exact ⟨F.L.above u, by rw [sub,Level.res_above]⟩

lemma below (v : AbsPlace) : (F.sub v).below ℚ = v.base := by
  rw [sub,Place.below_below,AbsPlace.below]

lemma abs (v : AbsPlace) (a : F) :
    v.abs a = ‖algebraMap F (F.sub v).Completion a‖ :=
  (v.abs_coe (algebraMap F F.L a)).trans ((v.res F.L).abs_algebraMap a)

def get (x : Qbar) : F := if h : x ∈ F.K then ⟨x,h⟩ else 0

variable {F} {v : AbsPlace}

lemma coe_get {x : Qbar} (h : x ∈ F.K) : (F.get x : Qbar) = x := by simp [get,h]

lemma nonarch {w} (h : F.sub v = .finite w) : ¬v.IsArch := by
  rw [AbsPlace.IsArch, ← F.below v, h]
  exact nofun

lemma arch {w} (h : F.sub v = .infinite w) : v.IsArch := by
  rw [AbsPlace.IsArch, ← F.below v,h]
  exact congrArg Place.infinite (Subsingleton.elim ..)

lemma finite (F : Shire) (hv : ¬v.IsArch) : ∃ w, F.sub v = .finite w := by
  cases e : F.sub v with
  | infinite => exact (hv (arch e)).elim
  | finite => exact ⟨_,rfl⟩

lemma infinite (F : Shire) (hv : v.IsArch) : ∃ w, F.sub v = .infinite w := by
  cases e : F.sub v with
  | finite => exact (nonarch e hv).elim
  | infinite => exact ⟨_,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Shire

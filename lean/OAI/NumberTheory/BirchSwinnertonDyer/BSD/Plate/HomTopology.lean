module

public import Mathlib.Analysis.Complex.Basic

/-!
# Pointwise ring-hom topology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable {A : Type*} [TopologicalSpace A]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Space of `ℂ`-points of an affine scheme. -/
scoped instance ringHomTopology : TopologicalSpace (R →+* ℂ) :=
  .induced (fun x => (x : R → ℂ)) inferInstance

open Topology

theorem isEmbedding_ringHom : IsEmbedding (fun x : R →+* ℂ => (x : R → ℂ)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

scoped instance : T2Space (R →+* ℂ) := isEmbedding_ringHom.t2Space

theorem continuous_ringHom_iff {f : A → (R →+* ℂ)} :
    Continuous f ↔ ∀ r, Continuous fun x => f x r := by
  rw [isEmbedding_ringHom.continuous_iff, continuous_pi_iff]
  rfl

lemma continuous_eval_ringHom (r : R) : Continuous fun x : R →+* ℂ => x r :=
  continuous_ringHom_iff.mp continuous_id r

/-- Contravariance map on the point space. -/
def webMap (f : R →+* S) : C(S →+* ℂ, R →+* ℂ) :=
  ⟨fun x => x.comp f, continuous_ringHom_iff.mpr fun r => continuous_eval_ringHom (f r)⟩

@[simp] lemma webMap_apply (f : R →+* S) (x : S →+* ℂ) : webMap f x = x.comp f := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

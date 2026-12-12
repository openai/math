module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.TransferMatrix

/-!
# LevelMotion

The level leaf tangent space, and input conditions
from jet arithmetic and the tiny-locus properties.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate Filter _root_.Topology Module

namespace OptimizationInput
variable (q : OptimizationInput)

abbrev key (C : q.Mat) (p : q.Joint) := (act C).comp (q.K p)
abbrev levelDerivative (C : q.Mat) (p : q.Joint) := (act C).comp (q.dt p)

abbrev level (θ : Root q.b) (p : q.Joint) (C : q.Mat) :=
  θ.tan p ⊓ (q.key C p).ker

abbrev field (τ : Root q.b) (p : q.Joint) (v : q.Col) : Submodule ℂ (q.d → ℂ) :=
  (tangent (q.H τ p)).map (launch q.e (column v))

abbrev levelSpan (θ : Root q.b) (p : q.Joint) (C : q.Mat) :=
  (θ.tan p).map (q.key C p).toLinearMap

@[expose] def Steady (θ : Root q.b) (p : q.Joint) (C : q.Mat) : Prop :=
  ∀ᶠ y in 𝓝[θ.hull p] p, finrank ℂ (q.levelSpan θ y C) = finrank ℂ (q.levelSpan θ p C)

@[expose] def Moves (θ : Root q.b) (p : q.Joint) : Prop :=
  ∀ d ∈ θ.tan p, ∃ m, q.right d = lieAction q.e m *ᵥ q.right p

@[expose] def OrbitRank (τ θ : Root q.b) (p : q.Joint) (v : q.Col) (C : q.Mat) : Prop :=
  finrank ℂ (q.field τ p v) ≤ finrank ℂ ((q.level θ p C).map (q.K p).toLinearMap)

section

lemma dt_factor (y) :
    (q.dt y).toLinearMap = (q.P y).val.mulVecLin.comp (q.K y).toLinearMap := rfl

lemma play_inj (y) : Function.Injective (q.P y).val.mulVecLin :=
  Matrix.mulVec_injective_of_isUnit (q.P y).isUnit

lemma rank_dt (y) (S) :
    finrank ℂ (Submodule.map (q.dt y).toLinearMap S) =
      finrank ℂ (Submodule.map (q.K y).toLinearMap S) := by
  rw [q.dt_factor, Submodule.map_comp]
  exact (Submodule.equivMapOfInjective _ (q.play_inj y) _).finrank_eq.symm

namespace TransferData

variable {q} {τ θ : Root q.b} {p v C} (k : q.TransferData τ p v C)
include k

lemma dot_factor (y) :
    (q.levelDerivative C y).toLinearMap = (q.P y).val.mulVecLin.comp (q.key C y).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  change act C ((q.P y).val *ᵥ q.K y z) = (q.P y).val *ᵥ act C (q.K y z)
  rw [q.P_eq]
  exact act_eval k.intertwines _ _

lemma rank_dot (y) :
    finrank ℂ ((θ.tan y).map (q.levelDerivative C y).toLinearMap) =
      finrank ℂ (q.levelSpan θ y C) := by
  rw [k.dot_factor, Submodule.map_comp]
  exact (Submodule.equivMapOfInjective _ (q.play_inj y) _).finrank_eq.symm

lemma mem_level {d} :
    d ∈ q.level θ p C ↔ d ∈ θ.tan p ∧ act C (q.dt p d) = 0 := by
  apply and_congr_right
  intro _
  change (q.key C p).toLinearMap d = 0 ↔ (q.levelDerivative C p).toLinearMap d = 0
  rw [k.dot_factor, LinearMap.comp_apply, map_eq_zero_iff _ (q.play_inj p)]

end TransferData
end
end OptimizationInput
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

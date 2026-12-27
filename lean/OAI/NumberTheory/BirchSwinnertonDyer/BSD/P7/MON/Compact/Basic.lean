module
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Matrix.Normed

/-!
# Compact: basic vocabulary and profile laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev M (n : Type) := Matrix n n ℂ

abbrev G (n : Type) [Fintype n] [DecidableEq n] := (M n)ˣ

/-- The subgroup consists of unitary matrices. -/
def IsU (K : Subgroup (G n)) : Prop :=
  ∀ k ∈ K, (k : M n) ∈ unitary (M n)

/-- The commutant is scalar. -/
def ScalarOnly (K : Subgroup (G n)) : Prop :=
  ∀ a : M n, (∀ k ∈ K, Commute a (k : M n)) → ∃ c : ℂ, a = c • (1 : M n)

variable {K : Subgroup (G n)} {ι : Type*}

/-- Characteristic polynomial (as a polynomial function), together with
the values of a family of characters. -/
def profile (x : ι → K →ₜ* ℂ) (k : K) : (ℂ → ℂ) × (ι → ℂ) :=
  (fun z => Matrix.det (z • 1 - (k.val : M n)), fun i => x i k)

lemma continuous_profile (x : ι → K →ₜ* ℂ) : Continuous (profile x) :=
  Continuous.prodMk
    (continuous_pi fun _ => (continuous_const.sub
      (Units.continuous_val.comp continuous_subtype_val)).matrix_det)
    (continuous_pi fun _ => map_continuous _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact

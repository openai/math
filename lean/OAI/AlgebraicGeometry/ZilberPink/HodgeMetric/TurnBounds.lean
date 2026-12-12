module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CompactPaths
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ProductBound
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnLog
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DiskDescent
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Prices for turns
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

theorem N : BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ (c m).N t := by
  start_ticket; intro m
  have hc := h.rank m
  have ht : WithinBound _ (turn b (V m).toArithmeticSystem).val _ := (h.shift _ _ _).pay m
  rw [← (c m).nilLog_turn]
  apply WithinBound.mat; intro k l
  rw [Groups.nilLog,Matrix.sum_apply]
  apply WithinBound.sum
  · rw [Finset.card_range]; exact hc
  intro i hi
  have n := hc.smaller (Finset.mem_range.mp hi).le
  rw [Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  apply WithinBound.mul ((WithinBound.fixed.pow (n.add WithinBound.fixed)).mul n.castNat.inv)
  apply WithinBound.entry
  apply price_power.pay hc
  swap; · exact n
  apply WithinBound.mat; intro i j
  rw [Matrix.sub_apply,Matrix.one_apply]
  exact (ht.entry i j).sub (.ite _ .fixed .fixed)

theorem chords {s} : BoundExists fun t =>
    ∀ m {b : Scale} {z}, WithinBound ⟨m,b⟩ z s → WithinBound ⟨m,b⟩ (wave (c m).nc z) t := by
  start_ticket
  intro m b z hz
  rw [wave,Grid.exp_of_pow_zero ℚ (Groups.isNilpotent_iff_pow_card.mp ((c m).nil_nc.smul z))]
  apply WithinBound.mat; intro i j
  rw [Matrix.sum_apply]
  have hc := (h.rank m).zthaw b
  apply WithinBound.sum
  · rw [Finset.card_range]; exact hc
  intro k hk
  have n := hc.smaller (Finset.mem_range.mp hk).le
  rw [Matrix.smul_apply, Algebra.smul_def]
  apply WithinBound.mul (BoundedScalars.rat.run (((n.pow n).smaller (Nat.factorial_le_pow _)).castNat.inv))
  apply WithinBound.entry
  apply price_power.pay hc
  swap; · exact n
  exact WithinBound.mat (fun a b' => hz.mul (BoundedScalars.rat.run (((h.N.pay m).zthaw b).entry a b')))

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Semialgebraic
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LinearDisk
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnBounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima

/-!
# Boundedness on the whole disk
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

open FlagGeneration.GrowthBounds
open scoped Real

lemma NearbyMark.radic {s} (b : NearbyMark B) : BoundExists fun t =>
    ∀ {r y}, WithinBound r (bulk B y) s → WithinBound r (b.rad y)⁻¹ t := by
  start_ticket; intro r y h
  rw [b.formula,inv_inv]
  exact h.pow WithinBound.fixed

lemma NearbyMark.canopy {s} (b : NearbyMark B) : BoundExists fun t =>
    ∀ {r y}, WithinBound r (bulk B y) s →
      ∀ z, WithinBound r (b.rim_arg y z, tab B (b.rim y z)) t := by
  obtain ⟨M,k⟩ := isCompact_univ.exists_bound_of_continuousOn angle_cont.continuousOn
  start_ticket; intro r y h z
  have p := b.radic.pay h
  apply WithinBound.pair
  · rw [rim_arg,home,div_eq_mul_inv]
    apply WithinBound.add
    · apply WithinBound.mul
      · rw [← neg_neg (Real.log _), ← Real.log_inv]
        apply WithinBound.ofReal; apply WithinBound.neg
        have a : 1 ≤ (b.rad y)⁻¹ := by
          rw [b.formula,inv_inv]; exact one_le_pow₀ (one_le_two.trans (two_le_bulk _ _))
        exact p.of_le (Real.log_nonneg a) (Real.log_le_self (by linarith))
      · exact .fixed
    · exact WithinBound.fixed.of_norm_le (k z (Set.mem_univ _))
  · rw [tab,xy,rim,b.coord _ _ (b.rim_ok ..),charge]
    apply WithinBound.add
    · exact ((WithinBound.fixed (x := (2:ℝ))).mul h).of_le
        ((by norm_num : (0:ℝ) ≤ 2).trans (two_le_mass _ _))
        (b.small _ _ (b.rim_ok ..)).2
    · change WithinBound _ ‖Puiseux.q _‖⁻¹ _
      rw [b.rim_norm]
      exact p

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

theorem bound {s} {U : Set B.U.Mark} (w : Window U) : BoundExists fun t =>
    ∀ {m d} {x} (_ : x ∈ U), WithinBound ⟨m,d⟩ (tab B x) s →
      WithinBound ⟨m,d⟩ ((V m).P x).val t := by
  obtain ⟨l,g⟩ := w
  choose f k using h.upper
  obtain ⟨u,j⟩ := GrowthTerm.cap (fun p : l => f p)
  start_ticket; intro m d x hx a
  obtain ⟨p,hp,z,rfl⟩ := g x hx
  have e : WithinBound ⟨m,d⟩ ((f p).eval m) u := j ⟨p,hp⟩ m
  exact (a.pow e).zbound (k p m z)

theorem disk {s} {S : Set B.D.Mark} (w : Window S) : BoundExists fun t =>
    ∀ {m d} (y) (_ : y ∈ S), WithinBound ⟨m,d⟩ (bulk B y) s →
      ∀ z, ‖z‖ ≤ b.rad y → WithinBound ⟨m,d⟩ ((c m).untwist y z).val t := by
  start_ticket; intro m d y hy g z hz
  obtain ⟨a,l⟩ := (c m).rim_bound _ _ hz
  have k := b.canopy.pay g a
  exact (WithinBound.matMul ((h.rank m).zthaw d)
    (h.chords.pay m k.fst.neg)
    ((h.bound (w.rims b)).pay ⟨y,hy,a,rfl⟩ k.snd)).znorm.zbound l

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

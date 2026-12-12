module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CompactPaths
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LinearDisk
import Mathlib.Analysis.ODE.Gronwall

/-!
# Comparison on compact sets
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

private def tenor (V : PeriodVariation B n) (x : B.U.Mark) (a : Option ι → ℂ) :=
  (a none / xy B.open x none) • (V.ω none).map (B.loc.pt (B.U.loc x)) +
    ∑ i, a (some i) • (V.ω (some i)).map (B.loc.pt (B.U.loc x))

private lemma propagation (A : ℂ → GL n ℂ) (D : ℂ → Matrix n n ℂ) (K : ℝ)
    (der : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun z => (A z).val) ((A t).val * D t) (t:ℂ))
    (bd : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖D t‖ ≤ K) :
    ‖((A 0)⁻¹ * A 1).val‖ ≤ Real.exp (Fintype.card n * K) := by
  let f (t : ℝ) := ((A 0)⁻¹ * A t).val
  let L := (LinearMap.mul ℂ (Matrix n n ℂ) (A 0)⁻¹.val).toContinuousLinearMap
  have hp t (ht : t ∈ Set.Icc 0 1) : HasDerivAt f (f t * D t) t := by
    rw [show f t = _ from Units.val_mul .., Matrix.mul_assoc]
    have d := L.hasFDerivAt.comp_hasDerivAt _ (der t ht)
    have q := d.scomp t Complex.ofRealCLM.hasDerivAt
    rw [show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one, one_smul] at q
    exact q
  suffices ‖f 1‖ ≤ gronwallBound 1 (Fintype.card n * K) 0 (1 - 0) by
    simpa [f,gronwallBound_ε0] using this
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hp t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    (by simpa [f] using (debit_one (n := n))) ?_ _ (Set.right_mem_Icc.mpr zero_le_one)
  intro t ht
  rw [add_zero, mul_assoc, mul_comm K]
  exact (debit ..).trans (by gcongr; exact bd t ⟨ht.1,ht.2.le⟩)

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

private lemma tenor_paid (K : ℝ) : BoundExists fun t =>
    ∀ m (x : B.U.Mark), tab B x ≤ K → ∀ a, ‖a‖ ≤ 1 →
      WithinBound ⟨m,.two⟩ (tenor (V m) x a) t := by
  start_ticket
  intro m x hx a ha
  unfold tab charge at hx
  let r : ThermalInput := ⟨m,.two⟩
  have mp := two_le_mass B (xy B.open x)
  have mat := (WithinBound.fixed (r := r) (x := K)).of_le ((by norm_num : (0:ℝ) ≤ 2).trans mp)
    (le_trans (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _))) hx)
  unfold xy at mat
  rw [← B.coord_loc] at mat
  have inv := (WithinBound.fixed (r := r) (x := K)).of_norm_le (z := (xy B.open x none)⁻¹) (by
    rw [norm_inv]; linarith)
  have ai (i) := (WithinBound.fixed (r := r) (x := (1:ℝ))).of_norm_le ((norm_le_pi_norm a i).trans ha)
  apply WithinBound.mat
  intro i j
  have ev (k) := (afford_eval B).pay mat (((h.omega m).ap k).entry i j)
  rw [tenor,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply, div_eq_mul_inv]
  apply WithinBound.add (((ai none).mul inv).mul (ev none))
  exact WithinBound.sumAll .fixed (fun k => (ai (some k)).mul (ev (some k)))

theorem on_compact (x) {C} (hc : IsCompact C) :
    BoundExists fun t => ∀ y ∈ C, CompactCost V t x y := by
  refine h.compact_fare ?_ x hc
  intro x
  obtain ⟨K,S,s,g⟩ := span_nhds x
  refine ⟨S,s,?_⟩
  start_ticket
  intro y hy z hz m
  obtain ⟨a,f,ha,fy,fz,w⟩ := g y hy z hz
  rw [← fy, ← fz]
  have hw (t : ℝ) (ht : t ∈ Set.Icc 0 1) := w t
    (mem_ball_zero_iff.mpr (by rw [Complex.norm_of_nonneg ht.1]; linarith [ht.2]))
  apply Exists.intro
  apply And.intro (step_small (h.good m) zero_lt_one (by simp) (fun u hu => (w u (by simpa using hu)).1))
  apply WithinBound.pair (WithinBound.fixed.mul (h.roof.pay m))
  let q := (h.tenor_paid K).bill
  have p : WithinBound ⟨m,.two⟩ ((2:ℝ) ^ q.eval m) q := by
    change |_| ≤ _; rw [abs_of_nonneg (by positivity)]; exact le_rfl
  exact (WithinBound.zexp.pay ((h.rank m).castNat.mul p)).zbound
    (propagation (fun u => (V m).P (f u)) (fun u => tenor (V m) (f u) a) _
      (fun t ht => (h.good m).deriv_slice (hw t ht).1 a (hw t ht).2.2)
      (fun t ht => ((h.tenor_paid K).pay m _ (hw t ht).2.1 a ha).znorm.zup))

theorem point_fare (x y) : BoundExists fun t => CompactCost V t x y :=
  ⟨_,(h.on_compact x isCompact_singleton).pay y rfl⟩

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Losses
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sensor prices and ordinary expectations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L : Type} [Finite L] {X : Roster B N} {p : Nat.Primes}

open _root_.MeasureTheory
open scoped ENNReal

/-- Prices are a.e. real and their real versions integrable, with the
upper mean equal to the expectation. -/
structure Expected {α : Type} [MeasurableSpace α] (ν : Measure α)
    (f : α → EReal) (a : EReal) : Prop where
  real : ∀ᵐ i ∂ν, ((f i).toReal : EReal) = f i
  integrable : Integrable (fun i => (f i).toReal) ν
  mean : a = ∫ i, (f i).toReal ∂ν

theorem expected {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {μ : Mean α} (hμ : μ.Extends ν) {f : α → EReal} (hm : Measurable f)
    (hb : ∃ b : ℝ, ∀ i, f i ≤ b) (h : μ.upper f ≠ ⊥) : Expected ν f (μ.upper f) := by
  let a := (μ.upper f).toReal
  have ha : (a : EReal) = μ.upper f := EReal.coe_toReal (μ.upper_ne_top_iff.mpr hb) h
  obtain ⟨b,hb⟩ := hb
  have hab : a ≤ b := by
    rw [← EReal.coe_le_coe_iff,ha]
    simpa using μ.upper_mono hb
  let g i := ((b : EReal) - f i).toENNReal
  have gm : Measurable g := by unfold g; fun_prop
  have ge i : (g i : EReal) = (b : EReal) - f i := EReal.coe_toENNReal (by
    rw [EReal.le_sub_iff_add_le (.inr (by simp)) (.inr (by simp)),zero_add]
    exact hb i)
  have gap : ∫⁻ i, g i ∂ν ≤ ENNReal.ofReal (b - a) := by
    rw [lintegral_eq_nnreal]
    refine iSup₂_le fun φ hφ => ?_
    have bm : HasBound (fun i => (φ i : ℝ)) := by
      obtain ⟨m,h⟩ := φ.finite_range.bddAbove
      exact HasBound.of_le (fun i => (φ i).coe_nonneg)
        (fun i => NNReal.coe_le_coe.mpr (h (Set.mem_range_self _)))
    have mi : Measurable (fun i => (φ i : ℝ)) := by fun_prop
    have wi : Integrable (fun i => (φ i : ℝ)) ν :=
      (φ.map (fun x : NNReal => (x : ℝ))).integrable_of_isFiniteMeasure
    rw [← SimpleFunc.lintegral_eq_lintegral]
    change ∫⁻ i, (φ i : ℝ≥0∞) ∂ν ≤ _
    rw [lintegral_coe_eq_integral _ wi]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hμ _ bm mi.aemeasurable, le_sub_comm, ← EReal.coe_le_coe_iff,ha]
    have hi (i) : f i ≤ ↑(b - (φ i : ℝ)) := by
      have hh := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hφ i)
      rw [ge,EReal.le_sub_iff_add_le (.inr (by simp)) (.inr (by simp))] at hh
      rw [EReal.coe_sub,EReal.le_sub_iff_add_le (by simp) (by simp), add_comm]
      exact hh
    simpa only [μ.sub,μ.const] using μ.upper_le ((HasBound.const b).sub bm) hi
  have gn := (gap.trans_lt ENNReal.ofReal_lt_top).ne
  have gae := ae_lt_top gm gn
  have gg := integrable_toReal_of_lintegral_ne_top gm.aemeasurable gn
  have hreal : ∀ᵐ i ∂ν, ((f i).toReal : EReal) = f i := by
    filter_upwards [gae] with i hi
    refine EReal.coe_toReal ((hb i).trans_lt (EReal.coe_lt_top _)).ne ?_
    intro bot
    simp [g,bot] at hi
  have he : (fun i => (f i).toReal) =ᵐ[ν] (fun i => b - (g i).toReal) := by
    filter_upwards [hreal] with i hi
    have hh := ge i
    rw [← hi,← EReal.coe_sub] at hh
    have : (g i).toReal = b - (f i).toReal := by
      simpa only [EReal.toReal_coe_ennreal, EReal.toReal_coe] using congrArg EReal.toReal hh
    linarith
  have hi := ((integrable_const _).sub gg).congr he.symm
  refine ⟨hreal,hi,le_antisymm ?_ ?_⟩
  · rw [← ha,EReal.coe_le_coe_iff, integral_congr_ae he, integral_sub (integrable_const _) gg,
      integral_toReal gm.aemeasurable gae]
    have gp := (ENNReal.toReal_le_toReal gn ENNReal.ofReal_ne_top).mpr gap
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at gp
    simpa using le_sub_comm.mp gp
  · rw [← eIntegral_coe hi,eIntegral_congr_ae hreal]
    exact hμ.eIntegral_le hm.aemeasurable

variable {S : Station X}

/-- Average at each prime: ordinary real integral. -/
def integral (S : Station X) (z : S.samples.Pack L) (p : Nat.Primes) : ℝ :=
  ∫ i, (z p i).price.toReal ∂(X.world p).law

abbrev RealAverage (S : Station X) (z : S.samples.Pack L) (p) :=
  Expected (X.world p).law (fun i => (z p i).price) (S.samples.av p z)

private theorem transfer (z : S.samples.Pack L) (E : Finset Nat.Primes)
    (P c : ℝ) (h : E.card * (P : EReal) ≤ (∑ p ∈ E, S.samples.av p z) + c)
    (reg : ∀ p ∈ E, Regular (X := X) (p := p) (L := L) (z p)) :
    (∀ p ∈ E, RealAverage S z p) ∧
    E.card * P ≤ (∑ p ∈ E, integral S z p) + c := by
  have m p (hp : p ∈ E) : RealAverage S z p := by
    refine expected (X.extendsLaw p) (reg p hp).lsc.measurable (reg p hp).bound ?_
    intro bot
    change S.samples.av p z = ⊥ at bot
    rw [← E.add_sum_erase _ hp,bot,EReal.bot_add,EReal.bot_add] at h
    rw [← EReal.coe_natCast,← EReal.coe_mul] at h
    exact (EReal.bot_lt_coe _).not_ge h
  refine ⟨m, ?_⟩
  have cast (s : Finset Nat.Primes) :
      (↑(∑ p ∈ s, integral S z p) : EReal) = ∑ p ∈ s, (integral S z p : EReal) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih => simp [hp,ih]
  rw [← EReal.coe_le_coe_iff,EReal.coe_add, EReal.coe_mul,EReal.coe_natCast,cast]
  exact h.trans (add_le_add (Finset.sum_le_sum fun p hp => (m p hp).mean.le) le_rfl)

open Wide

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable [VerticalSystem] [Nontrivial N] [Mask.API] [TestAPI]
variable {b : Batch N L} {x : Play B N L}

theorem losses (hb : b.Valid) (h : b.Comparison S x) (hP : b.P S x ≠ ⊥) :
    (∀ p, RealAverage S (b.here S x) p) ∧
    Summable (fun p => (b.P S x).toReal - integral S (b.here S x) p) := by
  obtain ⟨c,hc⟩ := h.losses
  have cast := EReal.coe_toReal h.price_lt.ne hP
  have k E := transfer (S := S) (b.here S x) E (b.P S x).toReal c
    (by rw [cast]; exact hc E) (fun _ _ => regular_here S b hb x)
  have m p := (k {p}).1 p (by simp)
  refine ⟨m,summable_of_sum_le (c := c) (fun p => sub_nonneg.mpr ?_) ?_⟩
  · rw [← EReal.coe_le_coe_iff,cast, integral, ← (m p).mean]
    exact S.samples.av_le_price ..
  · intro E
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_le_iff_le_add, add_comm]
    exact (k E).2

theorem pf (hb : b.Valid) (hc : b.Comparison S x) (hP : b.P S x ≠ ⊥)
    {E} (h : Finset.Nonempty E) {d : b.Param} (hd : b.Sub S x d)
    (y : Settlement X (.standard h) L) (v : b.Moves) (e : ℝ) (fee : b.G → ℝ)
    (hr : X.generic.ofTrial (x.paint 0) ≤ y.voucher.shift (e / E.card : ℝ))
    (hv : b.Balanced E v) (hf : b.Pays E v d fee) :
    (∀ p ∈ E, RealAverage S (b.measure S.samples (y.payment S) v) p) ∧
    E.card * (b.P S x).toReal ≤
      (∑ p ∈ E, integral S (b.measure S.samples (y.payment S) v) p) + (e + ∑ g, fee g) := by
  apply transfer
  · rw [EReal.coe_toReal hc.price_lt.ne hP]
    exact hc.pf h d y v e fee hP hd hr hv hf
  · exact fun p hp => regular_measured S b hb y hp v (fun j => (hv j).nonneg _ hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

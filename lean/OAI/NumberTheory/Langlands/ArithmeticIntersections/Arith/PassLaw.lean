module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spoke.FlagsProfit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.MeasureTheory.FiniteMeasure.Product
import OAI.Probability.Langlands.QuantileLimit

/-!
# Slope laws converge (with finite tilts too)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac _root_.Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


open _root_.MeasureTheory _root_.OAI.NumberTheory.Langlands.MeasureTheory

namespace Spoke

open Probability.Langlands

private theorem absMean {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] (D : Degree M) :
    (∫ x, |x| ∂D.hn.law) = 2 * D.profit 0 - D.total := by
  have h : Integrable (fun x => x) D.hn.law := D.hn_l1
  rw [Degree.profit_eq_callPayoff, callPayoff, ← D.mean_hn, Score.mean,
    ← integral_const_mul, ← integral_sub ((integrable_hinge h _).const_mul _) h]
  exact integral_congr_ae (.of_forall fun x => by dsimp; rw [abs_eq_max_neg]; grind)

variable [∀ i, Coherent (R i)] [Coherent S] (a : Spoke p) (fs : a.Flags)

theorem tendsto_law {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (bd : ∀ x, ‖f x‖ ≤ C * (1 + |x|)) :
    Tendsto (fun i => ∫ x, f x ∂(a.tilt fs (some i)).hn.law) U.f
      (𝓝 (∫ x, f x ∂(a.tilt fs none).hn.law)) := by
  have h k : Integrable id (a.tilt fs k).hn.law := Degree.hn_l1 _
  refine tendsto_integral_of_call_growth (fun i => h _) (h _) ?_ (fun t => ?_) hf
    (show Continuous (fun x : ℝ => |x|) from continuous_id.abs) bd (fun i => (h _).abs) (h _).abs ?_
  · simp_rw [Score.law_real_univ]
    exact a.bridge.Cut_top.tendsto_rk
  · simp_rw [← Degree.profit_eq_callPayoff]
    exact a.tendsto_profit fs _

  · simp_rw [absMean]
    exact ((a.tendsto_profit fs _).const_mul _).sub (a.tendsto_total fs)

private def μ (k : Option I) : FiniteMeasure ℝ := ⟨(a.tilt fs k).hn.law,inferInstance⟩

private theorem tendsto_μ :
    Tendsto (fun i => μ a fs (some i)) U.f (𝓝 (μ a fs none)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  exact tendsto_law a fs f.continuous (C := ‖f‖) (fun x => (f.norm_coe_le_norm x).trans
    (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))))

private theorem conv (b c : Spoke p) (gs : b.Flags) (hs : c.Flags)
    (h : ∀ i, (c.tilt hs (some i)).hn.law =
      (a.tilt fs (some i)).hn.law ∗ (b.tilt gs (some i)).hn.law) :
    (c.tilt hs none).hn.law = (a.tilt fs none).hn.law ∗ (b.tilt gs none).hn.law := by
  let m k := ((μ a fs k).prod (μ b gs k)).map (fun t => t.1 + t.2)
  have H : Tendsto (fun i => m (some i)) U.f (𝓝 (m none)) :=
    FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (FiniteMeasure.tendsto_prod (tendsto_μ a fs) (tendsto_μ b gs)) (by fun_prop)
  have e : μ c hs none = m none :=
    tendsto_nhds_unique ((tendsto_μ c hs).congr (fun i => Subtype.ext (h i))) H
  exact congrArg Subtype.val e

end Spoke

private theorem flat [∀ i, Coherent (R i)] [Coherent S] (a : Spoke p) (k : Option I) :
    (a.tilt [] k).hn.law = (a.side k).slope := by
  simp only [Spoke.tilt, Spoke.flags, Step.Stage.send, List.map_nil, Bundle.tilt_nil]

theorem Bridge.tendsto_slope [∀ i, Coherent (R i)] [Coherent S]
    (b : Bridge p A B) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (bd : ∀ x, ‖f x‖ ≤ C * (1 + |x|)) :
    Tendsto (fun i => ∫ x, f x ∂(A i).slope) U.f (𝓝 (∫ x, f x ∂B.slope)) := by
  have h := (Spoke.of b).tendsto_law [] hf bd
  simp only [flat] at h
  exact h

namespace ALim

variable (l : ALim U R s)
include l

theorem compatible [∀ i, Compatible (R i)] : Compatible T := by
  have := l.coherent
  refine Compatible.of_convolution fun B D => ?_
  obtain ⟨A,⟨q⟩⟩ := l.exists_bridge B
  obtain ⟨C,⟨r⟩⟩ := l.exists_bridge D
  let a := Spoke.of q
  let b := Spoke.of r
  change ((a.tensor b).side none).slope = (a.side none).slope ∗ (b.side none).slope
  rw [← flat (a.tensor b), ← flat a, ← flat b]
  refine Spoke.conv _ _ _ _ _ _ fun i => ?_
  rw [flat,flat,flat]
  exact Compatible.convolution (A i) (C i)


theorem ambient [∀ i, Ambient (R i)] [Complete T] : Ambient T := by
  have := l.coherent
  refine Ambient.of_tiltConvolution fun B D fs gs hs h hf hg => ?_
  obtain ⟨A,⟨q⟩⟩ := l.exists_bridge B
  obtain ⟨C,⟨r⟩⟩ := l.exists_bridge D
  let a := Spoke.of q
  let b := Spoke.of r
  obtain ⟨x,y,z,rfl,rfl,rfl,t⟩ := a.tensorList b none a.onto_none b.onto_none h hf hg
  exact Spoke.conv a x b (a.tensor b) y z fun i => Ambient.tiltConvolution (A i) (C i)
    (t (some i)) (a.fin x (some i)) (b.fin y (some i))

end ALim
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

module

public import OAI.NumberTheory.Langlands.BlochKato.World.PoiseLaw
public import OAI.NumberTheory.Langlands.CutMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.TotalMargin
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank

/-! ## Joint continuity of price corrections -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mega _root_.Filter
open scoped _root_.Topology

variable {K₀ : Type} [Group K₀] [TopologicalSpace K₀] [GalCompact K₀]
  {C : Reel K₀} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
  (p : Nat.Primes)

theorem dist_tip_le (z w : W.Visit p)
    {X : Cut W.mega.space} {K : Finset Key} (h : X ≤ Cut.axis K) :
    dist (W.tip p z X) (W.tip p w X) ≤ K.card * dist z w := by
  refine (W.abs_tip_sub p z w h).trans ?_
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  have hh : X.rk ≤ (K.card : ℝ) := (Cut.rk_mono h).trans (Cut.rk_axis _).le
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, by rw [sq]; gcongr⟩

theorem tip_lip {z : W.Visit p} (hb : IsScalarBound 0 z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y, dist (W.tip p z X) (W.tip p z Y) ≤ C * dist X Y := by
  obtain ⟨C,hc,H⟩ := W.mega.totalMargin_lip (fun _ : Unit => W.spec p)
    {.unit} (fun _ => z.pt) (fun _ => hb)
  have pos := (W.locality p).weight_pos
  refine ⟨C / _, div_nonneg hc pos.le, fun X Y => ?_⟩
  rw [Real.dist_eq, div_mul_eq_mul_div]
  apply (le_div_iff₀' pos).mpr
  specialize H X Y
  rw [totalMargin,totalMargin,Finset.sum_singleton,Finset.sum_singleton,
    ← mul_sub,abs_mul,abs_of_pos pos] at H
  exact H

theorem tendsto_tip {ι : Type*} {l : Filter ι} {z : ι → W.Visit p} {z₀ : W.Visit p}
    {X : ι → Cut W.mega.space} {X₀ : Cut W.mega.space}
    (hz : Tendsto z l (𝓝 z₀)) (hx : Tendsto X l (𝓝 X₀))
    {N : ℝ} (size : ∀ᶠ i in l, ∃ K, X i ≤ Cut.axis K ∧ (K.card : ℝ) ≤ N) :
    Tendsto (fun i => W.tip p (z i) (X i)) l (𝓝 (W.tip p z₀ X₀)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d w := dist (W.tip p w X₀) (W.tip p z₀ X₀)
  have hi : Continuous (fun w => N * dist z₀ w + d w) :=
    (continuous_const.mul (continuous_const.dist continuous_id)).add
      ((W.continuous_tip p X₀).dist continuous_const)
  obtain ⟨w,hw,hd⟩ : ∃ w : W.Visit p, IsScalarBound 0 w ∧ N * dist z₀ w + d w < ε := by
    have A := ((hi.tendsto z₀).comp (tendsto_chop 0 z₀)).eventually
      (gt_mem_nhds (b := N * dist z₀ z₀ + d z₀) (a := ε) (by simpa [d]))
    obtain ⟨t,ht⟩ := A.exists
    exact ⟨_, isScalarBound_chop ..,ht⟩
  obtain ⟨C,_,hc⟩ := W.tip_lip p hw
  have lim := ((hz.dist (tendsto_const_nhds (x := w))).const_mul N).add
    (((hx.dist (tendsto_const_nhds (x := X₀))).const_mul C).add_const (d w))
  rw [dist_self, mul_zero, zero_add] at lim
  filter_upwards [size, lim.eventually (gt_mem_nhds hd)] with i hi hi'
  obtain ⟨K,H,hN⟩ := hi
  apply lt_of_le_of_lt _ hi'
  refine (dist_triangle _ (W.tip p w (X i)) _).trans (add_le_add ?_ ?_)
  · exact (W.dist_tip_le p (z i) w H).trans (mul_le_mul_of_nonneg_right hN dist_nonneg)
  · exact (dist_triangle _ (W.tip p w X₀) _).trans (add_le_add (hc _ _) le_rfl)

theorem continuous_tip_axis (K : Finset Key) :
    Continuous (fun t : W.Visit p × {X // X ≤ Cut.axis K} => W.tip p t.1 t.2.1) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    W.tendsto_tip p (N := K.card) continuous_fst.continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt ?_
  exact Eventually.of_forall (fun u => ⟨K,u.2.2,le_rfl⟩)

variable {I : Nat.Primes → Prop} [Fintype (Subtype I)]

theorem tendsto_poise {ι : Type*} {l : Filter ι}
    {z : ι → ∀ p : Subtype I, W.Visit p.1} {z₀ : ∀ p : Subtype I, W.Visit p.1}
    {X : ι → Cut W.mega.space} {X₀ : Cut W.mega.space}
    (hz : Tendsto z l (𝓝 z₀)) (hx : Tendsto X l (𝓝 X₀))
    {N : ℝ} (size : ∀ᶠ i in l, ∃ K, X i ≤ Cut.axis K ∧ (K.card : ℝ) ≤ N) :
    Tendsto (fun i => W.poise (z i) (X i)) l (𝓝 (W.poise z₀ X₀)) :=
  tendsto_finsetSum _ fun j _ => W.tendsto_tip j.1 (tendsto_pi_nhds.mp hz j) hx size

theorem continuous_poise_axis (K : Finset Key) :
    Continuous (fun t : (∀ p : Subtype I, W.Visit p.1) × {X // X ≤ Cut.axis K} =>
      W.poise t.1 t.2.1) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    W.tendsto_poise (N := K.card) continuous_fst.continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt ?_
  exact Eventually.of_forall (fun u => ⟨K,u.2.2,le_rfl⟩)

end OAI.NumberTheory.Langlands.BlochKato.World

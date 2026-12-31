module

public import OAI.Geometry.Langlands.RelativeDisplacement
public import Mathlib.MeasureTheory.Group.Convolution
import OAI.NumberTheory.Langlands.BTMetric
import OAI.Probability.Langlands.Call
import OAI.Probability.Langlands.CallConvolution

/-!
# Passing a displacement convolution identity to limits
-/

public section

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands Probability.Langlands

open _root_.MeasureTheory Filter Set Topology

variable {X Y Z : Type*}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]

theorem displacement_of_scaled_gap {x x' : X} {y y' : Y} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t, gap x' (shift x t) = r * gap y' (shift y t)) :
    displacement x x' = ENNReal.ofReal r • displacement y y' := by
  have : IsFiniteMeasure (ENNReal.ofReal r • displacement y y') :=
    inferInstanceAs (IsFiniteMeasure (r.toNNReal • displacement y y'))
  apply displacement_eq
  · exact (integrable_displacement ..).smul_measure (by simp)
  · intro t
    rw [callPayoff_smul_measure, callPayoff_displacement, h, ENNReal.toReal_ofReal hr]

theorem displacement_of_gap {x x' : X} {y y' : Y}
    (h : ∀ t, gap x' (shift x t) = gap y' (shift y t)) :
    displacement x x' = displacement y y' := by
  simpa using displacement_of_scaled_gap (x := x) (x' := x') (y := y) (y' := y')
    zero_le_one (by simpa)

theorem callPayoff_displacement_sub (x x' y y' : X) (t : ℝ) :
    callPayoff (displacement x x') t - callPayoff (displacement y y') t ≤
      gap y x + gap x' y' := by
  rw [callPayoff_displacement, callPayoff_displacement]
  linarith [gap_triangle x' y' (shift x t), gap_triangle y' (shift y t) (shift x t),
    gap_shift_shift y x t]

theorem abs_callPayoff_displacement_sub (x x' y y' : X) (t : ℝ) :
    |callPayoff (displacement x x') t - callPayoff (displacement y y') t| ≤
      rdist x y + rdist x' y' := by
  obtain ⟨a,b⟩ := And.intro (callPayoff_displacement_sub x x' y y' t)
    (callPayoff_displacement_sub y y' x x' t)
  rw [abs_sub_le_iff, rdist, rdist]
  constructor
  · linarith [gap_nonneg x y, gap_nonneg y' x']
  · linarith [gap_nonneg y x, gap_nonneg x' y']

variable [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y]
  [MetricSpace Z] [BTMetric Z]

open BTMetric
variable {Ω : Type*} [TopologicalSpace Ω] {x x' : Ω → X} {y y' : Ω → Y} {z z' : Ω → Z}

private theorem tendsto_rdist (hx : Continuous x) (p : Ω) :
    Tendsto (fun q => rdist (x q) (x p)) (𝓝 p) (𝓝 0) := by
  rw [← rdist_self (x p)]
  exact (continuous_rdist.comp (hx.prodMk (continuous_const (y := x p)))).tendsto p

theorem continuous_callPayoff_displacement_conv (hx : Continuous x) (hx' : Continuous x')
    (hy : Continuous y) (hy' : Continuous y') (t : ℝ) :
    Continuous fun p => callPayoff
      (displacement (x p) (x' p) ∗ displacement (y p) (y' p)) t := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hl := (((tendsto_rdist hx p).add (tendsto_rdist hx' p)).const_mul (BT.mass Y)).add
    (((tendsto_rdist hy p).add (tendsto_rdist hy' p)).const_mul (BT.mass X))
  simp only [add_zero, mul_zero] at hl
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hl
  intro q
  rw [Real.dist_eq]
  simpa only [displacement_univ] using abs_callPayoff_conv_sub_le
    (integrable_displacement ..) (integrable_displacement ..)
    (integrable_displacement ..) (integrable_displacement ..)
    (abs_callPayoff_displacement_sub (x q) (x' q) (x p) (x' p))
    (abs_callPayoff_displacement_sub (y q) (y' q) (y p) (y' p)) t

theorem isClosed_displacement_conv (hx : Continuous x) (hx' : Continuous x')
    (hy : Continuous y) (hy' : Continuous y') (hz : Continuous z) (hz' : Continuous z') :
    IsClosed {p | displacement (z p) (z' p) =
      displacement (x p) (x' p) ∗ displacement (y p) (y' p)} := by
  have h (p : Ω) :
      displacement (z p) (z' p) = displacement (x p) (x' p) ∗ displacement (y p) (y' p) ↔
      ∀ t, callPayoff (displacement (x p) (x' p) ∗ displacement (y p) (y' p)) t =
        gap (z' p) (shift (z p) t) :=
    ⟨fun h t => by rw [← h, callPayoff_displacement], displacement_eq _ _ (integrable_id_conv
      (integrable_displacement ..) (integrable_displacement ..))⟩
  simp_rw [h, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_eq
    (continuous_callPayoff_displacement_conv hx hx' hy hy' t)
    (continuous_gap.comp (hz'.prodMk ((isometry_shift t).continuous.comp hz)))

/-- Convolution identity at tensor-paired inputs extends from dense sets. -/
theorem displacement_mul_of_dense {A B : Type*} {f : A → X} {g : B → Y}
    {m : X → Y → Z} (hm : Continuous (Function.uncurry m))
    (hf : DenseRange f) (hg : DenseRange g)
    (h : ∀ a a' b b', displacement (m (f a) (g b)) (m (f a') (g b')) =
       displacement (f a) (f a') ∗ displacement (g b) (g b'))
    (u u' : X) (v v' : Y) :
    displacement (m u v) (m u' v') = displacement u u' ∗ displacement v v' := by
  suffices ∀ p q : X × Y, displacement (m p.1 p.2) (m q.1 q.2) =
      displacement p.1 q.1 ∗ displacement p.2 q.2 from this (u,v) (u',v')
  exact (hf.prodMap hg).induction_on₂ (isClosed_displacement_conv
    continuous_fst.fst continuous_snd.fst continuous_fst.snd continuous_snd.snd
    (hm.comp continuous_fst) (hm.comp continuous_snd)) fun a b => h a.1 b.1 a.2 b.2

end OAI.Geometry.Langlands

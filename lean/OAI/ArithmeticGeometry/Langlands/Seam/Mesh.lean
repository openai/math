module

public import OAI.ArithmeticGeometry.Langlands.Seam.Kernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The second-order upper bound from a rectangular mesh

P1 realization:Q:recover. Here a one-dimensional mesh telescopes the mixed
increment along two half-paths. We need only monotonicity, no smoothness.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Seam
open Real Set Topology MeasureTheory
open Filter hiding join

/-- A discrete derivative comparison. -/
private theorem mesh (M g : ℝ → ℝ) (anti : Antitone g)
    (hi : IntegrableOn g (Ici 0))
    (tm : Tendsto M atTop (𝓝 0))
    (step : ∀ t, ∀ h, 0 < h → M t - M (t + h) ≤ h * g t) :
    M 0 ≤ ∫ t in Ici 0, g t := by
  have i (a b : ℝ) : IntervalIntegrable g volume a b := anti.intervalIntegrable
  suffices ∀ h, 0 < h → M 0 ≤ h * g 0 + ∫ t in Ici 0, g t by
    have hm : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ge_of_tendsto ((hm.mul_const _).add_const _)
      (eventually_nhdsWithin_of_forall this)
  intro h hpos
  have th : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hpos
  rw [integral_Ici_eq_integral_Ioi, ← sub_zero (M 0)]
  apply le_of_tendsto_of_tendsto
    ((tm.comp (tendsto_atTop_add_const_right _ h th)).const_sub _)
    ((intervalIntegral_tendsto_integral_Ioi _ (hi.mono_set Ioi_subset_Ici_self) th).const_add _)
  refine Eventually.of_forall ?_
  intro n
  simp only [Function.comp_apply]
  induction n with
  | zero => simpa using step 0 h hpos
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    set x := (n : ℝ) * h
    rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 x) (i x _)]
    have l : h * g (x + h) ≤ ∫ t in x..x + h, g t := by
      have h1 := intervalIntegral.integral_mono_on
        (show x ≤ x + h from le_add_of_nonneg_right hpos.le)
        intervalIntegrable_const (i _ _) (fun _ h => anti h.2)
      simpa using h1
    linarith only [ih, l, step (x + h) h hpos]

namespace Kernel
open Side

variable {X Y : Type*} [Side X] [Side Y] (K : Kernel X Y)

/-- Increment on the left path compared against a point on the right path. -/
def inc (a x : X) (b y : Y) (J : ℝ) (t : ℝ) :=
  K.p J (arc a x t) (arc b y t) - K.p J a (arc b y t)

/-- Mixed increment, magnified a further time by J. -/
def mix (a x : X) (b y : Y) (J : ℝ) (t : ℝ) :=
  J * (K.inc a x b y J t - (K.p J (arc a x t) b - K.p J a b))

variable {J : ℝ}

theorem inc_nonneg (a x b y) (hJ : 0 < J) (t) : 0 ≤ K.inc a x b y J t :=
  sub_nonneg.mpr (K.p_mono hJ (le_arc ..) le_rfl)

theorem inc_anti (a x b y) (hJ : 0 < J) : Antitone (K.inc a x b y J) :=
  fun _ _ h => (K.p_diff_mono hJ (le_arc ..) (arc_anti _ _ h)).trans
    (sub_le_sub (K.p_mono hJ (arc_anti _ _ h) le_rfl) le_rfl)

theorem mix_nonneg (a x b y) (hJ : 0 < J) (t) : 0 ≤ K.mix a x b y J t :=
  mul_nonneg hJ.le (sub_nonneg.mpr <| K.p_diff_mono hJ (le_arc ..) (le_arc ..))

/-- How much the horizontal increment can shrink against an input
that shrinks by at most a shift. -/
private theorem shrink {a x : X} (l : a ≤ x) (hJ : 0 < J)
    {b b' : Y} {h : ℝ} (s : b ≤ sh b' h) :
    J * ((K.p J x b - K.p J a b) - (K.p J x b' - K.p J a b')) ≤
      h * (K.p J x b - K.p J a b) := by
  have r := K.p_diff_mono hJ l s
  rw [p_diff_sh _ hJ] at r
  set f := K.p J x b - K.p J a b
  have r' := mul_le_mul_of_nonneg_left r (exp_pos (-(h / J))).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at r'
  have fn : 0 ≤ f := sub_nonneg.mpr (K.p_mono hJ l le_rfl)
  have l := (mul_le_mul_of_nonneg_right (add_one_le_exp (-(h / J))) fn).trans r'
  apply (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl l) hJ.le).trans_eq
  field_simp
  ring

private theorem mix_step (a x b y) (hJ : 0 < J) (t h : ℝ) (h0 : 0 < h) :
    K.mix a x b y J t - K.mix a x b y J (t + h) ≤
      h * (K.inc a x b y J t + K.op.inc b y a x J t) := by
  have h₁ := K.shrink (le_arc a x t) hJ (arc_sh b y t h0.le)
  have h₂ := K.op.shrink (le_arc b y t) hJ (arc_sh a x t h0.le)
  have l : t ≤ t + h := le_add_of_nonneg_right h0.le
  have h₃ := K.p_diff_mono hJ (arc_anti a x l) (arc_anti b y l)
  simp only [mix, inc, op_p] at h₂ ⊢
  linear_combination h₁ + h₂ + J * h₃

variable {a x : X} {b y : Y}

/-- From now on we use paths oriented in opposite directions. -/
private theorem inc_bound (ab : K.Pair a b) (xy : K.Pair x y)
    (hJ : 2 ≤ J) (t : ℝ) (ht : 0 ≤ t) :
    K.inc a x y b J t ≤ exp (-t / 2) * (2 * (1 + K.Q 1 x b + K.Q 1 a y)) := by
  apply (K.p_arc ab x (arc y b t) ht hJ).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h (z : X) : K.Q 1 z (arc y b t) ≤ K.Q 1 z y + K.Q 1 z b := by
    apply (K.op.Q_arc zero_lt_one y b z t).trans
    simp only [op_Q, div_one]
    exact add_le_add le_rfl (mul_le_of_le_one_left (K.nonneg zero_lt_one ..)
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
  linarith only [h x, h a, xy zero_lt_one, ab zero_lt_one, K.nonneg zero_lt_one a y]

private theorem exp_integrable :
    IntegrableOn (fun t : ℝ => exp (-t / 2)) (Ici 0) := by
  simp_rw [show ∀ t : ℝ, -t / 2 = (-(1 / 2)) * t by intro; ring]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by norm_num) 0)

private theorem inc_bound_ae (ab : K.Pair a b) (xy : K.Pair x y)
    (hJ : 2 ≤ J) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ‖K.inc a x y b J t‖ ≤ exp (-t / 2) * (2 * (1 + K.Q 1 x b + K.Q 1 a y)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (K.inc_nonneg _ _ _ _ (zero_lt_two.trans_le hJ) t)]
  exact K.inc_bound ab xy hJ t ht

private theorem inc_integrable (ab : K.Pair a b) (xy : K.Pair x y) (hJ : 2 ≤ J) :
    IntegrableOn (K.inc a x y b J) (Ici 0) :=
  (exp_integrable.integrable.mul_const _).mono'
    (K.inc_anti _ _ _ _ (zero_lt_two.trans_le hJ)).measurable.aestronglyMeasurable
      (K.inc_bound_ae ab xy hJ)

/-- Mesh integral of first-order increments. -/
def pay (a x : X) (b y : Y) (J : ℝ) := ∫ t in Ici 0, K.inc a x b y J t

theorem pay_bound (ab : K.Pair a b) (xy : K.Pair x y) (hJ : 2 ≤ J) :
    K.pay a x y b J ≤ 4 * (1 + K.Q 1 x b + K.Q 1 a y) := by
  let c := 2 * (1 + K.Q 1 x b + K.Q 1 a y)
  have h : K.pay a x y b J ≤ ∫ t in Ici 0, exp (-t / 2) * c := by
    refine integral_mono_ae (K.inc_integrable ab xy hJ)
      (exp_integrable.integrable.mul_const c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact K.inc_bound ab xy hJ t ht
  refine h.trans_eq ?_
  simp_rw [show ∀ t : ℝ, -t / 2 = (-(1 / 2)) * t by intro; ring]
  rw [integral_mul_const, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by norm_num),
    mul_zero, exp_zero]
  unfold c
  ring

theorem pay_limit (ab : K.Pair a b) (xy : K.Pair x y)
    {o} (ho : K.op.Anch o) :
    Tendsto (K.pay a x y b) atTop (𝓝 (∫ t in Ici 0, K.v (arc a x t) o - K.v a o)) := by
  apply tendsto_integral_filter_of_dominated_convergence _
    ((eventually_ge_atTop _).mono fun _ h =>
      (K.inc_integrable ab xy h).integrable.aestronglyMeasurable)
    ((eventually_ge_atTop _).mono fun _ h => K.inc_bound_ae ab xy h)
    (exp_integrable.integrable.mul_const _)
  apply Eventually.of_forall
  intro t
  have ha := ab.root.anch
  have hs := ha.up (le_arc a x t)
  have ht := xy.rev.root.anch.up (le_arc y b t)
  rw [show K.v (arc a x t) o - K.v a o =
        K.v (arc a x t) (arc y b t) - K.v a (arc y b t) by
    linarith only [K.split ha hs ho ht]]
  exact (K.tendsto_p hs ht).sub (K.tendsto_p ha ht)

/-- Mesh bound on the magnified mixed increment. -/
private theorem mix_le (ab : K.Pair a b) (xy : K.Pair x y) (hJ : 2 ≤ J) :
    K.mix a x y b J 0 ≤ K.pay a x y b J + K.op.pay y b a x J := by
  have h := zero_lt_two.trans_le hJ
  have i := K.inc_integrable ab xy hJ
  have i' := K.op.inc_integrable xy.rev ab.rev hJ
  unfold pay
  rw [← integral_add i i']
  apply mesh _ _ ((K.inc_anti _ _ _ _ h).add (K.op.inc_anti _ _ _ _ h))
    (i.integrable.add i'.integrable) _ (K.mix_step _ _ _ _ h)
  have ht (c : ℝ) : Tendsto (fun t => J * (exp (-t / 2) * c)) atTop (𝓝 0) := by
    simpa using (((tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const zero_lt_two)).mul_const c).const_mul J)
  refine squeeze_zero' (Eventually.of_forall <| K.mix_nonneg _ _ _ _ h) ?_
    (ht (2 * (1 + K.Q 1 x b + K.Q 1 a y)))
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine mul_le_mul_of_nonneg_left ?_ h.le
  exact (sub_le_self _ (sub_nonneg.mpr <| K.p_mono h (le_arc ..) le_rfl)).trans
    (K.inc_bound ab xy hJ t ht)

private theorem arc_comm (hJ : 0 < J) (a x b) :
    K.p J (arc a x 0) b = K.p J (arc x a 0) b :=
  le_antisymm
    (K.p_mono hJ (arc_zero_le _ _ (le_arc_zero ..) (le_arc ..)) le_rfl)
    (K.p_mono hJ (arc_zero_le _ _ (le_arc_zero ..) (le_arc ..)) le_rfl)

/-- Pair bound. Each term on the right converges to a first-order gap integral
(`pay_limit`); paired terms assemble into half the squared distances. -/
theorem pair_bound (ab : K.Pair a b) (xy : K.Pair x y) (hJ : 2 ≤ J) :
    J * (K.p J a y + K.p J x b) ≤
      (K.pay a x y b J + K.pay x a b y J) + (K.op.pay y b a x J + K.op.pay b y x a J) := by
  rw [add_add_add_comm]
  refine le_trans ?_ (add_le_add (K.mix_le ab xy hJ) (K.mix_le xy ab hJ))
  have h := zero_lt_two.trans_le hJ
  have h₁ := K.mix_nonneg a x b y h 0
  have h₂ := K.mix_nonneg x a y b h 0
  have l (z : X) : K.p J z (arc y b 0) = K.p J z (arc b y 0) := K.op.arc_comm h y b z
  simp only [mix, inc, K.arc_comm h x a, l, ab.p_eq h, xy.p_eq h] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

/-- Uniform bound. -/
theorem uniform (ab : K.Pair a b) (xy : K.Pair x y) (hJ : 2 ≤ J) :
    J * (K.p J a y + K.p J x b) ≤ 16 * (1 + K.Q 1 a y + K.Q 1 x b) := by
  apply (K.pair_bound ab xy hJ).trans
  apply (add_le_add
    (add_le_add (K.pay_bound ab xy hJ) (K.pay_bound xy ab hJ))
    (add_le_add (K.op.pay_bound xy.rev ab.rev hJ) (K.op.pay_bound ab.rev xy.rev hJ))).trans_eq
  simp only [op_Q]
  ring

end Kernel
end OAI.ArithmeticGeometry.Langlands.Seam

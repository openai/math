module

public import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
public import OAI.Analysis.Calculus.JetBounds.Holder
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.VectorCalculus.PartialDerivatives
import OAI.Analysis.VectorCalculus.Volume
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Order one potential estimates for compact sources (3D)

* `ball_norm`: operator norm at cost of support radius.
* `ball_cz`: derivative on scaled Hölder jets at logarithmic cost.
* `ball_decay`: jets at radial scale, inverse square decay.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

noncomputable section

namespace BiotSavart
open Set Filter Function Metric _root_.MeasureTheory
open scoped ContDiff FastNormed FastVector

variable {C : ℝ}

/-- Kernel constants with some leeway. -/
public def kernelCost (C : ℝ) : ℝ := max 1 (max (128 * singularC 3 C) (128 * C ^ 2))

public theorem one_le_kernelCost : 1 ≤ kernelCost C := le_max_left ..

public theorem kernelCost_pos : 0 < kernelCost C := one_pos.trans_le one_le_kernelCost

public theorem singularC_nonneg [RieszTheory] (C : ℝ) : 0 ≤ singularC 3 C := by
  have := shellC_pos (d := 3)
  unfold singularC
  positivity

private theorem cost_spec [RieszTheory] (h : 1 ≤ C) :
    128 * singularC 3 C ≤ kernelCost C ∧
      128 * shellC 3 * C ^ 2 ≤ kernelCost C ∧ 128 * C ^ 2 ≤ kernelCost C := by
  have hb : 128 * singularC 3 C ≤ kernelCost C := le_max_of_le_right (le_max_left ..)
  refine ⟨hb, le_trans ?_ hb, le_max_of_le_right (le_max_right ..)⟩
  unfold singularC
  pay [shellC_pos (d := 3), h]

variable {k : ℕ} {A D r : ℝ}

/-- Bound derivative jets using the three partial derivatives. -/
public theorem HolderJetOn.d_of_partialDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 3 → F} {α : ℝ} (h : ∀ i, HolderJetOn k α r (partialDeriv i f) univ A) :
    HolderJetOn k α r (_root_.fderiv ℝ f) univ (3 * A) := by
  rw [fderiv_eq_sum_colEmbed]
  have hh i : HolderJetOn k α r (fun x => colEmbed ℝ i (partialDeriv i f x)) univ A :=
    ((h i).map _).weaken (mul_le_of_le_one_left
      ((h i).nonneg univ_nonempty) (norm_colEmbed_le_one i))
  simpa using HolderJetOn.sum (s := Finset.univ) (fun i _ => hh i)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : ℝ → V 3 → E →L[ℝ] F}
  {x : V 3} {f : V 3 → E}

omit [NormedSpace ℝ E] in
private theorem ball_compact (hs : support f ⊆ closedBall 0 D) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hs

omit [NormedSpace ℝ E] in
private theorem ball_sees (hs : support f ⊆ closedBall 0 D) (hx : ‖x‖ ≤ 2 * D) :
    SeesAtMost 0 (3 * D) f x := by
  right
  intro y hy
  rw [mem_closedBall]
  linarith only [dist_le_norm_add_norm y x, hx, mem_closedBall_zero_iff.mp (hs hy)]

variable [RieszTheory] (b : RieszBound 1 C K)
include b

/-- Far zone: take all derivatives on the kernel. -/
public theorem RieszBound.ball_far (hf : Continuous f) (hs : support f ⊆ closedBall 0 D)
    (hD : 0 < D) (ha : ∀ y, ‖f y‖ ≤ A)
    {d : ℝ} (hd : 0 < d) (hx : D + d ≤ ‖x‖) (k : ℕ) :
    JetBoundAt k 2 (d / C) (kconv (K 0) f) x
      (C * d ^ ((1 : ℝ) - 3) * (A * (D ^ 3 * 6))) := by
  refine (b.jetNorm_conv_far (by norm_num) hf hs hd hx 0 k).weaken ?_
  rw [Nat.cast_ofNat]
  have hp := b.pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 D)]
  · exact (Real.le_norm_self _).trans (norm_integral_closedBall_le hD.le
      fun y _ => by simpa using ha y)
  · intro y hy
    have : f y = 0 := not_ne_iff.mp fun h => hy (hs h)
    simp [this]

public theorem RieszBound.ball_norm (hf : Continuous f) (hs : support f ⊆ closedBall 0 D)
    (hD : 0 < D) (ha : ∀ y, ‖f y‖ ≤ A) (x) :
    ‖kconv (K 0) f x‖ ≤ kernelCost C * D * A := by
  rcases le_total ‖x‖ (2 * D) with hx | hx
  · refine (b.norm_conv_le one_pos (by positivity) (ball_sees hs hx) (fun y _ => ha y)).trans ?_
    pay [hD, ha x, b.one_le, (cost_spec b.one_le).2.1, shellC_pos (d := 3)]
  · rw [two_mul] at hx
    refine (b.ball_far hf hs hD ha hD hx 0).norm_le.trans ?_
    pay [hD, ha x, b.one_le, (cost_spec b.one_le).2.2]

/-- Decaying jets when the source is compact. -/
public theorem RieszBound.ball_decay {σ : ℝ} (hs : support f ⊆ closedBall 0 D)
    (hD : 1 ≤ D) (hf : JetBoundOn k σ 1 f univ A) (x) :
    JetBoundAt k σ (1 + ‖x‖) (kconv (K 0) f) x
      (kernelCost C * (4 * C * (k + 1) * D) ^ k * D ^ 3 * A / (1 + ‖x‖) ^ 2) := by
  have hp := hf.nonneg univ_nonempty
  have hD' : 0 < D := one_pos.trans_le hD
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hv : 1 ≤ 4 * C * (k + 1) * D := by pay [b.one_le, hD, hk]
  have hw := one_le_pow₀ hv (n := k)
  rcases le_total ‖x‖ (2 * D) with hx | hx
  · have j := b.jetNorm_conv one_pos hf.contDiff (by positivity) (ball_sees hs hx)
      (hf.subset (subset_univ _))
    have hx' : 1 + ‖x‖ ≤ 3 * D := by linarith only [hx, hD]
    refine ((j.scale hv).shrink (by pay [b.one_le, hk, hD, hx'])).weaken ?_
    pay [hp, hw, hD, hx', b.one_le, shellC_pos (d := 3), (cost_spec b.one_le).2.1]
  · have j := b.ball_far (x := x) hf.contDiff.continuous hs hD' (fun y => (hf.everywhere y).norm_le)
      (show 0 < (1 + ‖x‖) / 4 by positivity) (by linarith only [hx, hD]) k
    refine (((j.lower σ).scale hv).shrink (by pay [b.one_le, hk, hD])).weaken ?_
    pay [hp, hw, hD, b.one_le, (cost_spec b.one_le).2.2]

-- At order zero combine Schauder for the seminorm with a log
-- estimate (near) and the decay kernel (far) for the norm.
private theorem ball_cz_zero (hf : HolderJetOn 0 (1 / 2) r f univ A)
    (hs : support f ⊆ closedBall 0 D) (hr : 0 < r) (hD : r ≤ D) :
    HolderJetOn 0 (1 / 2) r (fderiv ℝ (kconv (K 0) f)) univ
      (kernelCost C * (1 + Real.log (D / r)) * A) := by
  have ha := hf.nonneg univ_nonempty
  have hd (x y) : dist (f x) (f y) ≤ (A / r ^ (1 / 2 : ℝ)) * dist x y ^ (1 / 2 : ℝ) := by
    pay [ha, hr, hf.dist_le hr (mem_univ x) (mem_univ y)]
  have ht : (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := b.schauder_fixed_point (L := 0) (.inr (ball_compact hs)) ht hd
  have hp := hr.trans_le hD
  have hc := hf.1.contDiff.continuous
  have hu (y) := hf.norm_le (mem_univ y)
  have c := cost_spec b.one_le
  have s := singularC_nonneg C
  have hl := Real.log_nonneg ((one_le_div hr).mpr hD)
  refine .orderZero (fun _ _ => (h.1.fderiv_right (by decide)).contDiffAt) ?_ ?_
  · intro x _
    rcases le_total ‖x‖ (2 * D) with hx | hx
    · refine (b.log_bound hc (ball_sees hs hx) hr (by pay [hr, hD])
        (fun y _ => hu y) ht.1 (fun y _ => hd x y)).2.trans ?_
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      pay [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3), Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3),
        hr, ha, hl, c.1, s]
    · rw [two_mul] at hx
      refine ((b.ball_far hc hs hp hu hp hx 1).fderiv_le (div_pos hp b.pos) le_rfl).trans ?_
      pay [hp, ha, hl, c.2.2, b.one_le]
  · intro x _ y _
    refine (h.2 x y).trans ?_
    pay [hr, ha, hl, c.1, s, show 1 - (1 / 2 : ℝ) = (1 / 2) by norm_num]

/-- Derivative on Hölder jets, at explicit cost. The norm includes all
lower derivatives and Hölder differences, scaled at length `r`. -/
public theorem RieszBound.ball_cz (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ closedBall 0 D)
    (hr : 0 < r) (hD : r ≤ D) {Q : ℝ} (hQ : 128 * ((k : ℝ) + 1) ≤ Q)
    (hj : HolderJetOn k (1 / 2) r f univ A) :
    HolderJetOn k (1 / 2) r (_root_.fderiv ℝ (kconv (K 0) f)) univ
      (kernelCost C * Q ^ k * (1 + Real.log (D / r)) * A) := by
  -- Bootstrap from order zero by commuting partial derivatives.
  induction k generalizing f A with
  | zero => simpa using ball_cz_zero b hj hs hr hD
  | succ k ih =>
    push_cast at hQ
    have hs' i : support (partialDeriv i f) ⊆ closedBall 0 D :=
      (subset_tsupport _).trans ((tsupport_partialDeriv_subset ..).trans
        (closure_minimal hs isClosed_closedBall))
    have hj' i : HolderJetOn k (1 / 2) r (partialDeriv i f) univ (((k : ℝ) + 1) / r * A) := by
      unfold partialDeriv
      simpa using hj.dir hr (unitVec i)
    have hg := b.contDiff_conv one_pos hf (L := 0) (.inr (ball_compact hs))
    have eq i : partialDeriv i (_root_.fderiv ℝ (kconv (K 0) f)) =
        _root_.fderiv ℝ (kconv (K 0) (partialDeriv i f)) := by
      rw [← b.partialDeriv_conv one_pos (hf.of_le (by decide)) (.inr (ball_compact hs))]
      exact partialDeriv_fderiv i (hg.of_le (by decide))
    have hm i := (eq i).symm ▸
      ih (contDiff_partialDeriv hf i (by simp)) (hs' i) (by linarith only [hQ]) (hj' i)
    have hz := ball_cz_zero b (hj.order (Nat.zero_le _)) hs hr hD
    refine (hz.of_fderiv (HolderJetOn.d_of_partialDeriv hm) (fun _ _ =>
      (hg.fderiv_right (by norm_cast; exact le_top)).contDiffAt) hr).weaken ?_
    rw [pow_succ]
    pay [hj.nonneg univ_nonempty, hr, hQ, Real.log_nonneg ((one_le_div hr).mpr hD),
      kernelCost_pos (C := C), Nat.cast_nonneg (α := ℝ) k,
      one_le_pow₀ (n := k) (by linarith : 1 ≤ Q)]

end BiotSavart

end

end OAI.Analysis.PotentialTheory

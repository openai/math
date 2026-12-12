module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Extraction

/-!
# Propagating a read to a tap

Propagation step in Frobenius read extraction (`r:frobread`).
-/

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Analytic lemma. `g n` accounts for powers through the `n`th,
e.g. the max of zero and the corresponding dilates of `f`. -/
private lemma FrobCover.tendsto_deficit {q : ℕ} {f : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hq : 0 < q) (hA : 0 ≤ A)
    (a : Pair) (ha : ∀ P, a P = ⟪v, P⟫_ℝ - A)
    {μ : Measure Plane} (hi : Integrable (fun P => (a P)⁺) μ)
    (g : ℕ → PL)
    (hg0 : ∀ n P, 0 ≤ g n P)
    (hg : ∀ n i : ℕ, i ≤ n → ∀ P, (q : ℝ) ^ i * f (((q : ℝ) ^ i)⁻¹ • P) ≤ g n P) :
    Tendsto (fun n => ∫ P, (a P - g n P)⁺ ∂μ) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero Plane ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · exact fun n => ((a.pl.continuous.sub
      (g n).continuous).max continuous_const).aestronglyMeasurable
  · refine fun n => Eventually.of_forall fun P => ?_
    rw [Real.norm_of_nonneg (posPart_nonneg _)]
    exact max_le_max_right _ (sub_le_self _ (hg0 n P))
  · refine Eventually.of_forall fun P => tendsto_const_nhds.congr' ?_
    simp only [ha]
    rcases le_or_gt ⟪v, P⟫_ℝ A with hP | hP
    · exact Eventually.of_forall fun n =>
        (posPart_eq_zero.mpr (sub_nonpos.mpr ((sub_nonpos.mpr hP).trans (hg0 n P)))).symm
    obtain ⟨i, hip⟩ := h P hP
    rw [real_inner_smul_right, inv_mul_le_iff₀ (by positivity)] at hip
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr
      ((sub_le_self _ hA).trans (hip.trans (hg n i hn P))))).symm

private lemma of_deficits {x y : EReal} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, x ≤ y + d n) : x ≤ y := by
  have ht : Tendsto (fun n => y + d n) atTop (𝓝 (y + (0 : ℝ))) :=
    (EReal.continuousAt_add (p := (y, (0 : ℝ))) (by simp) (by simp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr hd))
  simpa using ge_of_tendsto' ht h

namespace Bose

variable [Mask.Law] {q : ℕ} [Fact q.Prime] {K L X : Type}
    [Field K] [Finite L] [Finite X]

/-- Frobenius read extraction (`r:frobread`). For a genuine prime-field
signal with a read satisfying a coverage condition, an exact label copy
can be produced with pressure loss bounded by `A * q / t`. -/
public theorem press_frob (T : Bose (ZMod q) L X) (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    {z : L → ZMod q} {f : PL} (hz : T.Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    (T.setLabel (T.label ⊔ View.copy v z)).press P t w ≤
      T.press P t w + (A * q / t : ℝ) := by
  have hcopy := T.press_copy_le_tap P ht w z v hA.le
  rw [Nat.card_eq_fintype_card, ZMod.card] at hcopy
  refine hcopy.trans (add_le_add_left ?_ _)
  -- Dilation by q^i using Frobenius. At fixed scale the max through n
  -- is available for all n.
  let G (i : ℕ) := f.rescale (((q : ℝ) ^ i)⁻¹)
  let g (n : ℕ) := 0 ⊔ finSup (fun i : Fin (n + 1) => G i)
  have h0 (n P') : 0 ≤ g n P' := le_max_left ..
  have hr (n) : T.Read (Signal.C z) (g n) := by
    refine .sup ?_ (.finSup fun i => ?_)
    · simpa only [Pair.pl_zero] using Read.tap (Taps.center (T := T) z)
    · have hzpow : z ^ q ^ (i : ℕ) = z := funext fun l => ZMod.pow_card_pow (z l)
      have hz' := hz.frob q i
      rwa [← map_pow, hzpow] at hz'
  -- Bounding the uncovered deficit by the positive part of the tap,
  -- integrable by the Bose measure calculation.
  let a : Pair := ⟨v, -A⟩
  have ha : a.b < 0 := neg_neg_of_pos hA
  refine of_deficits
    (h.tendsto_deficit (μ := bose t) (Fact.out : q.Prime).pos hA.le
      a (by intro X'; simp only [a, Pair.apply_def, sub_eq_add_neg])
      (integrable_pair_bose t ha) g h0 ?_)
    (fun n => Mask.Law.tap T P ht w a (hr n) (ha.trans_le (h0 n 0)))
  intro n i hi X'
  have hle : G i ≤ g n :=
    le_sup_of_le_right (le_finSup (fun j : Fin (n + 1) => G j) ⟨i, Nat.lt_succ_of_le hi⟩)
  simpa only [G, PL.rescale_apply, div_eq_inv_mul, inv_inv] using hle X'

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis

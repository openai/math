module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.CommonVocabularyForEstimates
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
import OAI.Analysis.Calculus.JetBounds.Mollify

/-!
# Kernel directional estimate, approximate assignments

Paper I; pricing the velocity induced via the truncated Biot–Savart
kernel `biotSavart` by the curl of an impulse. Used for example to control
velocity gradients along distinguished directions (e.g. images of
axes under anisotropic stretching), using a small impulse bound
even if the vorticity itself has much bigger size.

Basic input: `biotSavart_curl_direction` (commute a direction field
through the kernel; Cartan form). In particular exploiting
near-alignment of vorticity to a slowly varying direction field.
Here we even allow `Steer`: discontinuous unrelated assignments of
such directions, as long as all together are Lipschitz up to some
tolerance. We smooth out a Lipschitz approximate extension.

The estimates are uniform for BS truncation lengths up to the
period. Prices here absorb logarithmic costs down to a very small
length; below that, integration gains offset even extremely crude
derivative bounds.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys

open Set Metric Filter
open scoped ContDiff FastVector

variable {K : Type} [RCLike K]

/-- At x assign the probing direction v; at each significant
source (in one tile) assign a proxy for v with small cross product
with the vorticity there. `P, η` control coherence (`R y a`:
a is an assigned direction at y); `N` is both the negligibility
threshold and the allowed defect. -/
def Steer (x v : R3) (w : R3 → V 3 K) (L P η N : ℝ) : Prop :=
  ∃ R : R3 → R3 → Prop, R x v ∧
    (∀ y z a b, R y a → R z b → dist a b ≤ P * (η + dist y z)) ∧
    ‖v‖ ≤ P ∧
    ∀ y ∈ perBox L, ‖w y‖ ≤ N ∨
      (‖y‖ ≤ L / 4 ∧ ∃ a, R y a ∧ ‖cross (w y) (ofRealVec K a)‖ ≤ N)

/-- Cost regime. `L`: period; `m`: impulse; `w`: vorticity. -/
structure Sonar (p : TierBudgets) (L : ℝ) (m w : R3 → V 3 K) (M : ℝ) : Prop where
  period : L ∈ Icc 10 (p.tierBudget 298000)
  reg : SpatiallyPeriodic 2 L m
  vort : curl m = w
  crude : bcNorm 1 w ≤ p.tierBudget 298000
  size (x : R3) : ‖m x‖ ≤ M
  floor : (p.tierBudget 299000)⁻¹ ≤ M

/-- Estimates for a fixed BS length r; M: impulse bound.
Velocity from impulse; gradient from vorticity; also upgrades:
`far` (use local vorticity bound only) and `steer`
(the critical direction-dependent estimate). -/
structure SonarAt (p : TierBudgets) (L : ℝ) (w : R3 → V 3 K) (M r : ℝ) : Prop where
  sup (x : R3) : ‖biotSavart r w x‖ ≤ p.tierBudget 1 * M
  grad {W} (hfloor : (p.tierBudget 299000)⁻¹ ≤ W)
      (hw : ∀ x, ‖w x‖ ≤ W) (x : R3) :
    ‖fderiv ℝ (biotSavart r w) x‖ ≤ p.tierBudget 1 * W
  far {x : R3} {d W}
      (hd : d ∈ Ioc 0 1)
      (hw : ∀ y ∈ closedBall x d, ‖w y‖ ≤ W) :
    ‖fderiv ℝ (biotSavart r w) x‖ ≤ p.tierBudget 1 * (M / d + W)
  steer {x v : R3} (hx : x ∈ perBox L)
      {W P η N} (hP : 1 ≤ P) (hη : 0 ≤ η) (hN : 0 ≤ N)
      (hw : ∀ y, ‖w y‖ ≤ W)
      (h : Steer x v w L P η N) :
    ‖fderiv ℝ (biotSavart r w) x v‖ ≤ p.tierBudget 1 * P * (M + N + η * W)

/-- Holds eventually in `funded`: see `SonarLaw.eventually`. -/
class SonarLaw (p : TierBudgets) (K : Type) [RCLike K] : Prop where
  read {L : ℝ} {m w : R3 → V 3 K} {M : ℝ} :
    Sonar p L m w M → ∀ r ∈ Ioc 0 L, SonarAt p L w M r

/-! ## Smoothing the assignments -/

open _root_.MeasureTheory
variable {P η : ℝ} {R : R3 → R3 → Prop} {x v : R3}

/-- Extend approximate assignments by inf envelopes. -/
private lemma extend (hp : 0 ≤ P) (hη : 0 ≤ η)
    (hd : ∀ y z a b, R y a → R z b → dist a b ≤ P * (η + dist y z))
    (hx : R x v) :
    ∃ Y : R3 → R3, (∀ y z, dist (Y y) (Y z) ≤ 3 * P * dist y z) ∧
      ∀ y a, R y a → dist (Y y) a ≤ 3 * P * η := by
  let A := {q : R3 × R3 // R q.1 q.2}
  have : Nonempty A := ⟨⟨(x, v), hx⟩⟩
  let f (y : R3) i (q : A) := q.1.2 i + P * dist y q.1.1
  let Y (y : R3) : R3 := WithLp.toLp 2 fun i => ⨅ q, f y i q
  have mono y z i q : f y i q ≤ f z i q + P * dist y z := by
    dsimp [f]; linarith only [mul_le_mul_of_nonneg_left (dist_triangle y z q.1.1) hp]
  have low y a (h : R y a) i q : a i - P * η ≤ f y i q := by
    dsimp [f]
    have hh := hd _ _ _ _ h q.2
    rw [dist_eq_norm] at hh
    have hl := le_trans (le_abs_self _) ((PiLp.norm_apply_le _ i).trans hh)
    change a i - q.1.2 i ≤ _ at hl
    linarith only [hl]
  have up y i q : Y y i ≤ f y i q := by
    refine ciInf_le ⟨v i - P * η - P * dist x y, ?_⟩ q
    rintro _ ⟨q, rfl⟩
    exact sub_le_iff_le_add.mpr ((low _ _ hx i q).trans (mono _ _ _ _))
  have gap y z i : Y y i - P * dist y z ≤ Y z i :=
    le_ciInf fun q => sub_le_iff_le_add.mpr ((up y i q).trans (mono _ _ _ _))
  refine ⟨Y, fun y z => ?_, fun y a h => ?_⟩
  · rw [dist_eq_norm, mul_assoc]
    refine norm_le_three_mul _ fun i => ?_
    have t := gap z y i
    rw [dist_comm] at t
    exact abs_sub_le_iff.mpr ⟨sub_le_comm.mp (gap y z i), sub_le_comm.mp t⟩
  · rw [dist_eq_norm, mul_assoc]
    refine norm_le_three_mul _ fun i => ?_
    have lo : a i - P * η ≤ Y y i := le_ciInf (low y a h i)
    have hi := up y i ⟨(y, a), h⟩
    simp [f] at hi
    exact abs_sub_le_iff.mpr
      ⟨(sub_nonpos.mpr hi).trans (mul_nonneg hp hη), sub_le_comm.mp lo⟩

/-- Smooth Lipschitz approximate extension, exact at the probe point. -/
private lemma extendSmooth (hp : 0 ≤ P) (hη : 0 ≤ η)
    (hd : ∀ y z a b, R y a → R z b → dist a b ≤ P * (η + dist y z))
    (hx : R x v) {ε} (he : 0 < ε) :
    ∃ Y : R3 → R3, ContDiff ℝ 1 Y ∧ Y x = v ∧
      (∀ y, ‖fderiv ℝ Y y‖ ≤ 3 * P) ∧
      ∀ y a, R y a → dist (Y y) a ≤ 6 * P * (η + ε) := by
  obtain ⟨f, hf, ha⟩ := extend hp hη hd hx
  let C : NNReal := ⟨3 * P, by positivity⟩
  have hc := (LipschitzWith.of_dist_le_mul (K := C) hf).continuous
  let g := mollify ε f
  have near y a (h : R y a) : dist (g y) a ≤ 3 * P * (η + ε) := by
    rw [dist_eq_norm]
    refine norm_mollify_sub_const he hc.locallyIntegrable fun z hz => ?_
    rw [← dist_eq_norm, add_comm η, mul_add]
    exact (dist_triangle _ (f y) _).trans (add_le_add
      ((hf z y).trans (mul_le_mul_of_nonneg_left hz (by positivity))) (ha _ _ h))
  refine ⟨fun y => g y + (v - g x), ((contDiff_mollify he hc.locallyIntegrable).of_le
    (by simp)).add contDiff_const, by simp, fun y => ?_, fun y a h => ?_⟩
  · refine norm_fderiv_le_of_lipschitz ℝ (C := C) ?_
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_add_right]
    exact dist_mollify_lip he C.2 hf y z
  · apply (dist_triangle _ (g y) _).trans
    simpa [← dist_eq_norm] using show
      dist v (g x) + dist (g y) a ≤ 6 * P * (η + ε) from by
        rw [dist_comm v]; linarith only [near _ _ hx, near _ _ h]

/-! ## Directional BS estimates -/

namespace Sonar
variable {p : TierBudgets} {L M r : ℝ} {m w : R3 → V 3 K}
  (s : Sonar p L m w M)
include s

private lemma regW : SpatiallyPeriodic 1 L w := by
  rw [← s.vort]
  exact ⟨contDiff_curl s.reg.smooth le_rfl, s.reg.per.curl⟩

private lemma jet (y) : JetBoundAt 1 1 1 w y (p.tierBudget 298000) :=
  ((SpatiallyPeriodic.bc (k := 1) s.regW (by linarith only [s.period.1])).everywhere y).weaken s.crude

-- Near-field length and defect.
private abbrev ε (p : TierBudgets) := (p.tierBudget 299999)⁻¹
private abbrev δ (p : TierBudgets) := (p.tierBudget 299000)⁻¹

private lemma eps : ε p ≤ L := by payfund [s.period.1]

private lemma sees (hr : r ∈ Ioc 0 L) : SeesAtMost r L m x :=
  Or.inl ⟨hr.1, by linarith only [hr.2, s.period.1]⟩

private lemma log : Real.log (L / ε p) ∈ Icc 0 (p.tierBudget 0) :=
  log_cost _ _ (by payfund [s.period.1]) (by payfund [s.period.2])

variable [ImpulseTheory] (hc : directionC ≤ p.tierBudget 0)
  (hr : r ∈ Ioc 0 L)
include hc hr

private lemma sup (x) : ‖biotSavart r w x‖ ≤ p.tierBudget 1 * M := by
  rw [← s.vort]
  apply (biotSavart_curl_value (s.reg.smooth.of_le (by decide)) (s.sees hr)
    (by payfund []) s.eps (fun y _ => s.size y)
    (fun y _ => s.vort.symm ▸ (s.jet y).norm_le)).trans
  payfund [hc, s.floor, s.log.1, s.log.2]

omit s hc hr [ImpulseTheory] in
private lemma lip {Y : R3 → R3} {A} (hY : ContDiff ℝ 1 Y)
    (h : ∀ y, ‖fderiv ℝ Y y‖ ≤ A) (x y : R3) :
    ‖Y x - Y y‖ ≤ A * dist x y := by
  rw [dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hY.differentiable one_ne_zero x) (fun x _ => h x) trivial trivial

/-- If the direction field has slope A, then to apply the kernel
estimate one pays `AM` for gradients falling on it (including when
estimating the Cartan term), plus the bound N on the alignment defect.
The near-field remainder reduces to tiny defect × direction size. -/
private lemma direction {A N} {Y : R3 → R3}
    (hY : ContDiff ℝ 1 Y) (hx : Y x = v)
    (hA : ∀ y, ‖fderiv ℝ Y y‖ ≤ A)
    (hN : ∀ y, ‖cross (w y) (ofRealVec K (Y y))‖ ≤ N) :
    ‖fderiv ℝ (biotSavart r w) x v‖ ≤
      p.tierBudget 0 ^ 3 * (A * M + N + δ p * ‖v‖) := by
  have h0 := (norm_nonneg _).trans (hA x)
  have h1 := (norm_nonneg _).trans (hN x)
  have hM : 0 < M := by payfund [s.floor]
  rw [← s.vort]
  refine (biotSavart_curl_direction
    (s.reg.smooth.of_le (by decide)) (by rw [s.vort]; exact s.regW.smooth)
    hY (s.sees hr)
    (by payfund []) s.eps (fun y _ => s.size y)
    (W := p.tierBudget 298000 * ‖v‖) ?_
    (A := 3 * A) (N := N + 3 * (M * A)) (by pay [h0]) (by pay [h0, h1, hM])
    (fun y _ => ⟨?_, ?_⟩) (.inr fun y _ => ?_)).trans ?_
  · rw [s.vort]
    intro y _
    have hh := (s.jet y).fderiv_le one_pos le_rfl
    rw [div_one] at hh
    exact (fderiv ℝ w y).le_of_opNorm_le hh _
  · rw [← hx]
    exact (lip hY hA x y).trans (by pay [h0])
  · simpa [coordDivergence] using (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ =>
      (PiLp.norm_apply_le (partialDeriv i Y y) i).trans ((norm_partialDeriv_le i).trans (hA y)))
  · rw [cartanTerm, s.vort]
    refine (norm_sub_le ..).trans (add_le_add (hN y) (norm_le_three_mul _ fun i => ?_))
    apply (norm_dot_le ..).trans
    rw [norm_ofRealVec]
    exact mul_le_mul (s.size _) ((norm_partialDeriv_le i).trans (hA y)) (norm_nonneg _) hM.le
  · payfund [hc, hM, h0, h1, s.log.1, s.log.2]

/-- Local form: cut Y off on radius d. Now we only need alignment
in a ball; we also pay a term at the expected scale M/d. -/
private lemma localDir {A N d} (hd : 0 < d) {Y : R3 → R3}
    (hY : ContDiff ℝ 1 Y) (hx : Y x = v)
    (hA : ∀ y, ‖fderiv ℝ Y y‖ ≤ A)
    (hN : ∀ y ∈ closedBall x d, ‖cross (w y) (ofRealVec K (Y y))‖ ≤ N) :
    ‖fderiv ℝ (biotSavart r w) x v‖ ≤
      p.tierBudget 0 ^ 4 * ((A + ‖v‖ / d) * M + N + δ p * ‖v‖) := by
  have h0 := (norm_nonneg _).trans (hA x)
  have h1 := (norm_nonneg _).trans (hN x (mem_closedBall_self hd.le))
  let c := cutBall x 0 d
  have h : ContDiff ℝ 1 c := contDiff_cutBall.of_le (by simp)
  have hb y : ‖c y‖ ≤ 1 := by
    simp only [c, Real.norm_of_nonneg cutBall_nonneg]; exact cutBall_le_one
  have off (z) (hz : d < dist z x) : (c • Y) z = 0 := by
    unfold c; rw [Pi.smul_apply', cutBall_zero le_rfl hd hz.le, zero_smul]
  refine (s.direction hc hr (A := 1e8 * (A + ‖v‖ / d)) (N := N) (h.smul hY)
    ?_ ?_ ?_).trans ?_
  · unfold c; rw [Pi.smul_apply', cutBall_one hd (mem_closedBall_self le_rfl), one_smul, hx]
  · intro y
    by_cases hy : dist y x ≤ d
    · have hLip := lip hY hA y x
      rw [hx] at hLip
      have jet : JetBoundAt 1 2 ((d - 0) / 8192) c y 36 := jetAt_cutBall le_rfl hd
      rw [sub_zero] at jet
      rw [fderiv_smul (h.differentiable one_ne_zero y) (hY.differentiable one_ne_zero y)]
      apply (norm_add_le ..).trans
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      pay [h0, hd, hLip, hy, norm_le_norm_sub_add (Y y) v,
        jet.fderiv_le (by positivity) le_rfl, hb y, hA y]
    · have t : c • Y =ᶠ[nhds y] 0 :=
        ((continuous_id'.dist continuous_const).continuousAt.eventually
          (lt_mem_nhds (lt_of_not_ge hy))).mono off
      rw [t.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      pay [h0, hd]
  · intro y
    by_cases hy : dist y x ≤ d
    · rw [Pi.smul_apply', map_smul, ← algebraMap_smul K, cross_smul_right,
        algebraMap_smul, norm_smul]
      pay [hN y hy, hb y]
    · rw [off _ (lt_of_not_ge hy), map_zero, cross_zero_right, norm_zero]; exact h1
  · payfund [s.floor, h0, h1, hd]

omit hr hc [ImpulseTheory] in
/-- Near a point of the central tile we don't need other tiles to
comply (`D` needn't be periodic). -/
private lemma near (hx : x ∈ perBox L) {N} {D : R3 → Prop}
    (ha : ∀ y ∈ perBox L, ‖w y‖ ≤ N ∨ (‖y‖ ≤ L / 4 ∧ D y))
    {y} (hy : dist y x ≤ 1) : ‖w y‖ ≤ N ∨ D y := by
  have hL : 0 < L := by linarith only [s.period.1]
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL y
  rw [← s.regW.per.perShift y k]
  rcases ha _ hk with h | ⟨hlo, hD⟩
  · exact Or.inl h
  have h : k = 0 := by
    refine (existsUnique_shift_mem_perBox hL x).unique ?_ (by simpa)
    apply ball_subset_perBox
    rw [mem_ball, dist_zero_right]
    apply (norm_le_norm_sub_add _ (y + perShift L k)).trans_lt
    rw [← dist_eq_norm, dist_add_right, dist_comm]; linarith only [hy, hlo, s.period.1]
  exact Or.inr (by simpa [h] using hD)

private lemma steer (hx : x ∈ perBox L)
    {W N} (hP : 1 ≤ P) (hη : 0 ≤ η) (hN : 0 ≤ N)
    (hw : ∀ y, ‖w y‖ ≤ W)
    (h : Steer x v w L P η N) :
    ‖fderiv ℝ (biotSavart r w) x v‖ ≤ p.tierBudget 1 * P * (M + N + η * W) := by
  obtain ⟨R, hxv, hR, bv, ha⟩ := h
  obtain ⟨Y, hY, hv, hA, hnear⟩ :=
    extendSmooth (zero_le_one.trans hP) hη hR hxv (show 0 < ε p by payfund [])
  have hW := (norm_nonneg _).trans (hw x)
  -- Only need smoothed direction on a unit ball around the probe.
  -- Alignment defect: tolerance × vorticity size plus assignment
  -- defect, and the smoothing error payable even with crude jet.
  refine (s.localDir hc hr one_pos hY hv hA
    (N := 1024 * P * (M + N + η * W)) (fun y hy => ?_)).trans ?_
  · change dist y x ≤ 1 at hy
    rcases s.near hx ha hy with h | ⟨a, hya, hN'⟩
    · apply (norm_cross_le ..).trans
      rw [norm_ofRealVec]
      payfund [lip hY hA y x, norm_le_norm_sub_add (Y y) (Y x), congrArg norm hv,
        h, hy, hP, bv, s.floor, hη, hW]
    · apply (norm_le_norm_sub_add _ (cross (w y) (ofRealVec K a))).trans
      rw [← cross_sub_right, ← map_sub]
      have q := norm_cross_le (w y) (ofRealVec K (Y y - a))
      rw [norm_ofRealVec, ← dist_eq_norm] at q
      payfund [hnear _ _ hya, hN', q, s.floor, hP, hη, hw y, (s.jet y).norm_le]
  · payfund [s.floor, hη, hN, hP, bv, hW]

private lemma read : SonarAt p L w M r where
  sup := s.sup hc hr
  steer hx := s.steer hc hr hx
  grad {W} hW hw x := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by payfund [hW]) fun v => ?_
    refine (s.direction hc hr (A := 0) contDiff_const rfl (by simp)
      (N := W * ‖v‖) (fun y => ?_)).trans ?_
    · apply (norm_cross_le ..).trans
      rw [norm_ofRealVec]
      pay [hw y]
    · rw [zero_mul]
      payfund [hW]
  far {x d W} hd hw := by
    have he : 0 < d := hd.1
    have hW := (norm_nonneg _).trans (hw x (mem_closedBall_self he.le))
    refine ContinuousLinearMap.opNorm_le_bound _ (by payfund [s.floor, he, hW]) fun v => ?_
    refine (s.localDir hc hr he (A := 0) contDiff_const rfl (by simp)
      (N := W * ‖v‖) (fun y hy => ?_)).trans ?_
    · apply (norm_cross_le ..).trans
      rw [norm_ofRealVec]; pay [hw y hy]
    · payfund [s.floor, he, hd.2, hW]

end Sonar

theorem SonarLaw.eventually [ImpulseTheory] (K : Type) [RCLike K] :
    ∀ᶠ p in funded, SonarLaw p K :=
  (pennies directionC).mono fun _ hc => ⟨fun s _ hr => s.read hc hr⟩

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes

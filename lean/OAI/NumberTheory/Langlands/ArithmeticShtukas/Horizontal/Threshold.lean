module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Annulus
public import OAI.NumberTheory.Langlands.ScoreComplete

/-! Uniform continuity at thresholds ≠ 0, for centered Gaussian flags of any variance. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal

open MeasureTheory ProbabilityTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {F G : Score2 L} {v w : NNReal} {a d : ℝ}

theorem width (hF : F.law = gaussianReal 0 v)
    (ha : a ≠ 0) (hd : 0 ≤ d) :
    gap (F.ge a) (F.ge (a+d)) ≤ 4 * d / |a| := by
  have h : a ≤ a + d := le_add_of_nonneg_right hd
  rw [gap, inf_eq_right.mpr (F.ge_antitone h), ← Score.law_real_Ici, ← Score.law_real_Ici,
    ← measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici, hF, Ici_sdiff_Ici]
  apply le_trans _ (annulus v ha hd)
  exact measureReal_mono fun x hx => ⟨le_trans (sub_le_self _ hd) hx.1, hx.2.le⟩

def stepBound (a ε : ℝ) : ℝ := ε/4 * (ε/16 * |a|)

theorem stepBound_pos (ha : a ≠ 0) {ε : ℝ} (he : 0 < ε) : 0 < stepBound a ε := by
  unfold stepBound
  positivity

theorem gap_threshold (hF : F.law = gaussianReal 0 v)
    (ha : a ≠ 0) {ε : ℝ} (he : 0 < ε)
    (h : dist F G ≤ stepBound a ε) :
    gap (F.ge a) (G.ge a) ≤ ε/2 := by
  have hr : rk (⊤ : L) = 1 := by
    rw [← F.toScore.law_real_univ, hF]
    simp
  let d := ε/16 * |a|
  have hd : 0 < d := by unfold d; positivity
  have h1 : gap (F.ge (a+d)) (G.ge a) ≤ ε/4 := by
    have h' := F.gap_ge_mul_le G (le_add_of_nonneg_right (a := a) hd.le)
    rw [hr, Real.sqrt_one, one_mul, add_sub_cancel_left] at h'
    exact le_of_mul_le_mul_right (h'.trans h) hd
  have h2 := width hF ha hd.le
  rw [show 4 * d / |a| = ε/4 from (div_eq_iff (abs_ne_zero.mpr ha)).mpr (by unfold d; ring)] at h2
  exact (gap_triangle _ _ _).trans ((add_le_add h2 h1).trans (by linarith))

theorem threshold (hF : F.law = gaussianReal 0 v) (hG : G.law = gaussianReal 0 w)
    (ha : a ≠ 0) {ε : ℝ} (he : 0 < ε)
    (h : dist F G ≤ stepBound a ε) :
    rdist (F.ge a) (G.ge a) ≤ ε :=
  (add_le_add (gap_threshold hF ha he h)
    (gap_threshold hG ha he ((dist_comm G F).trans_le h))).trans_eq (add_halves _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.PortableDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RankedMoments

/-! # Loss computation and lower bounds via slope tail comparison -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory Set
open scoped Ac

theorem reflect_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    (μ.map Neg.neg).real (Ioi s) = μ.real univ - μ.real (Ici (-s)) := by
  rw [← measureReal_compl measurableSet_Ici]
  unfold Measure.real
  rw [Measure.map_apply measurable_neg measurableSet_Ioi]
  congr 2
  ext; simp

private lemma tail_cmp {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hm : μ.real univ = ν.real univ)
    (h : ∀ x, μ.real (Ici x) ≤ ν.real (Ici x)) :
    (∫ x, x ∂μ) ≤ ∫ x, x ∂ν ∧
    ((∫ x, x ∂μ) = (∫ x, x ∂ν) → μ = ν) := by
  refine ⟨integral_id_le_of_real_Ici_le hμ hν hm h,
    fun he ↦ measure_ext_of_callPayoff hμ hν fun t ↦ ?_⟩
  have f := callPayoff_le_of_real_Ioi_le hμ hν (forall_real_Ici_le_iff_Ioi.mp h) t
  have g := callPayoff_le_of_real_Ioi_le (integrable_id_map_neg hν) (integrable_id_map_neg hμ)
    (fun s ↦ by rw [reflect_Ioi, reflect_Ioi, hm]; gcongr; exact h _) (-t)
  have i := callPayoff_sub_reflect hμ t
  rw [hm, he] at i
  linarith only [f, g, i, callPayoff_sub_reflect hν t]

variable {R : Arith}

section

variable [Coherent R] {Q L P U : R.Bundle} {c : ℝ}

theorem mass (Q : R.Bundle) : Q.hn.law.real univ = Q.rank :=
  (Score.law_real_univ _).trans (Sb.rk_top _)

theorem mean (Q : R.Bundle) : Q.hn.mean = Q.deg := by
  refine Q.degree.mean_hn.trans ?_
  simp [Degree.total]

theorem Semistable.hn (hp : Semistable P c) : P.hn = .constant c := by
  unfold Bundle.hn
  apply le_antisymm
  · exact (P.degree.hn_le_constant_iff _).mpr hp.bound
  · rw [P.degree.constant_le_hn_iff]
    intro x
    rw [← Degree.mean_hn, show P.degree.hn.mean = _ from (mean P).trans hp.total,
      show rk (⊤ : P.Cut) = P.rank from Sb.rk_top _, mul_sub, sub_sub_cancel]
    exact hp.bound x

omit [Coherent R] in
theorem Semistable.neutral {P : R.Bundle} (hp : Semistable P 0) : P.Neutral := by
  exact ⟨hp.total.trans (zero_mul _), fun x ↦ by simpa using hp.bound x⟩

private theorem tail_mono {f : Mor L.obj Q.obj} (hf : (L.map Q f).IsIso) (t : ℝ) :
    rk (L.hn.ge t) ≤ rk (Q.hn.ge t) :=
  le_trans (show rk (L.hn.ge t) = rk ((L.map Q f).push (L.hn.ge t)) from
    ((len R.G).sb_push_monic hf.monic _).symm).le (rk_mono (L.map_hn Q f t))


omit [Coherent R] in
private theorem rank_eq {f : Mor L.obj Q.obj} (hf : (L.map Q f).IsIso) :
    L.rank = Q.rank :=
  R.rank_iso hf.iso

theorem compare_lower (hp : Semistable P c) {f : Mor L.obj Q.obj} {g : Mor L.obj P.obj}
    (hf : (L.map Q f).IsIso) (hg : (L.map P g).IsIso) :
    callPayoff Q.slope c ≤ Q.deg - L.deg ∧
    (Q.deg - L.deg ≤ callPayoff Q.slope c → L.slope = Q.slope.map (fun s ↦ min s c)) := by
  have hi := Q.degree.hn_l1
  change Q.hn.L1 at hi
  obtain ⟨h,e⟩ := tail_cmp (μ := L.hn.law) L.degree.hn_l1
    (hi.inf (Score.bounded_constant c).l2.l1)
    (by rw [mass, Score.law_real_univ, rank_eq hf, Sb.rk_top]; rfl)
    (fun t ↦ by
      rw [Score.law_real_Ici, Score.law_real_Ici, Score.ge_inf, Score.ge_constant]
      split
      · rw [inf_top_eq]; exact tail_mono hf t
      · rename_i ht
        simpa [hp.hn, ht] using tail_mono hg t)
  have hc := Score.callPayoff_add_inf hi c
  rw [mean] at hc
  change L.hn.mean ≤ (Q.hn ⊓ .constant c).mean at h
  rw [mean] at h
  unfold Bundle.slope
  refine ⟨by linarith, fun he ↦ ?_⟩
  rw [e (by
    change L.hn.mean = (Q.hn ⊓ .constant c).mean
    rw [mean]; linarith),
    (Q.hn.realizes.inf (Q.hn.grid.realizes_constant c)).law, Score.law_grid]

theorem compare_upper (hp : Semistable P c) {i : Mor Q.obj U.obj} {j : Mor P.obj U.obj}
    (fi : (Q.map U i).IsIso) (fj : (P.map U j).IsIso)
    (hu : U.deg ≤ P.deg + callPayoff Q.slope c) :
    U.slope = Q.slope.map (fun s ↦ max s c) := by
  have r : rk (⊤ : P.Cut) = rk (⊤ : Q.Cut) := by
    simp only [Sb.rk_top]
    exact (rank_eq fj).trans (rank_eq fi).symm
  have hi : Q.hn.L1 := Q.degree.hn_l1
  obtain ⟨h,e⟩ := tail_cmp (hi.sup (Score.bounded_constant c).l2.l1)
    (ν := U.hn.law) U.degree.hn_l1
    (by rw [mass, Score.law_real_univ, ← rank_eq fi, Sb.rk_top]; rfl)
    (fun t ↦ by
      rw [Score.law_real_Ici, Score.law_real_Ici, Score.ge_sup, Score.ge_constant]
      split
      · rename_i ht
        rw [sup_top_eq, ← r]
        simpa [hp.hn, ht] using tail_mono fj t
      · rw [sup_bot_eq]; exact tail_mono fi t)
  unfold Bundle.slope at *
  rw [hp.total, Score.callPayoff_eq hi, ← r, show rk (⊤ : P.Cut) = P.rank from Sb.rk_top _,
    ← mean] at hu
  change (Q.hn ⊔ .constant c).mean ≤ U.hn.mean at h
  rw [← e (by change (Q.hn ⊔ .constant c).mean = U.hn.mean; linarith),
    (Q.hn.realizes.sup (Q.hn.grid.realizes_constant c)).law, Score.law_grid]

theorem put_eq (hp : Semistable P c) {f : Mor L.obj Q.obj} {g : Mor L.obj P.obj}
    (hf : (L.map Q f).IsIso) (hg : (L.map P g).IsIso) :
    (∫ s, max (c - s) 0 ∂Q.slope) = callPayoff Q.slope c + (P.deg - Q.deg) := by
  have e := callPayoff_sub_reflect (μ := Q.hn.law) Q.degree.hn_l1 c
  rw [callPayoff_map measurable_neg.aemeasurable,
    show (∫ s, s ∂Q.hn.law) = Q.deg from mean Q, mass] at e
  simp_rw [neg_sub_neg] at e
  rw [hp.total, ← rank_eq hg, rank_eq hf]
  unfold Bundle.slope
  linarith only [e]

theorem has_correction_of_loss
    (hp : Semistable P c) {V : Set R.Place}
    {f : Mor L.obj Q.obj} {g : Mor L.obj P.obj} {i : Mor Q.obj U.obj} {j : Mor P.obj U.obj}
    (hf : Isogeny V L Q f) (hg : Isogeny V L P g)
    (hi : Isogeny V Q U i) (hj : Isogeny V P U j)
    (h : ShortExactA (bip.lift f (-g)) (bip.desc i j))
    (hQ : Q.deg - L.deg ≤ callPayoff Q.slope c) :
    Nonempty (Correction Q Q.slope V c) := by
  obtain ⟨lb,e⟩ := compare_lower hp hf.generic hg.generic
  refine ⟨P,hp,L,U,f,g,i,j,hf,hg,hi,hj,h,hQ.antisymm lb, ?_, e hQ,
    compare_upper hp hi.generic hj.generic ?_⟩
  · rw [put_eq hp hf.generic hg.generic]; linarith
  · have d := R.deg_exact h
    rw [R.deg_bip] at d
    unfold Bundle.deg at *
    linarith

end

theorem amplified_slope [Compatible R] (A Z : R.Bundle) (hz : Z.Neutral) (h1 : Z.rank = 1) :
    (A.tensor Z).slope = A.slope := by
  rw [Bundle.slope_tensor_right_neutral A Z hz, h1, Real.toNNReal_one, one_smul]

/-- The two losses in a `Correction` are minimal.
The inequalities apply to **any** common lower bundle candidate,
even in another environment with the same input law.
For `Q` any amplification as in `Correctable`, use `amplified_slope`
to rewrite its law. -/
theorem lower_bounds [Coherent R] (Q L P : R.Bundle) (c : ℝ) (hp : Semistable P c)
    (f : Mor L.obj Q.obj) (g : Mor L.obj P.obj)
    (hf : (L.map Q f).IsIso) (hg : (L.map P g).IsIso) :
    (∫ s, max (s - c) 0 ∂Q.slope) ≤ Q.deg - L.deg ∧
    (∫ s, max (c - s) 0 ∂Q.slope) ≤ P.deg - L.deg := by
  have h := (compare_lower hp hf hg).1
  refine ⟨h, ?_⟩
  rw [put_eq hp hf hg]
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

module

public import OAI.NumberTheory.Langlands.GridAPI
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Synchronized sampling of scores

Choose a finite descending pitch sequence. Each score gives a sampled FlagChain
and corresponding flag point; this can approximate the original score, using
any set of allowable thresholds of full measure.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Boiler

open Filter MeasureTheory Topology

@[expose] section

structure Tape (safe : ℝ → Prop) where
  n : ℕ
  pitch : Fin (n+1) → ℝ
  anti : Antitone pitch
  guard (i) : safe (pitch i)

namespace Tape

variable {safe : ℝ → Prop} (T : Tape safe)
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- A chain of thresholds. -/
def steps (X : Score2 L) : FlagChain L (T.n+1) where
  cut := Fin.cases ⊥ (Fin.lastCases ⊤ fun i => X.ge (T.pitch i.castSucc))
  cut_zero := by simp
  cut_last := by simp only [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  mono := by
    intro i j
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cases_succ, Fin.succ_le_succ_iff]
        cases j using Fin.lastCases with
        | last => simp
        | cast k =>
          cases i using Fin.lastCases with
          | last => exact fun h => (not_lt.mpr h k.isLt).elim
          | cast k' =>
            simp only [Fin.lastCases_castSucc]
            exact fun h => X.ge_antitone (T.anti h)

def sample (X : Score2 L) := (T.steps X).point T.pitch


omit [CutOK L] in
theorem cut (i) (X : Score2 L) :
    (T.steps X).cut (Fin.castSucc i).succ = X.ge (T.pitch i.castSucc) := by simp [steps]

omit [CutOK L] in
theorem samples (X : Score2 L) : (T.steps X).Samples X := by
  intro k
  cases k using Fin.cases with
  | zero => exact .inl (FlagChain.cut_zero _)
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact .inr (.inl (FlagChain.cut_last _))
    | cast k => exact .inr (.inr (.inl ⟨_, (T.cut _ _).symm⟩))

end Tape

end

namespace Tape

variable {safe : ℝ → Prop} (T : Tape safe)
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Output thresholds stay within one step of the original after clipping. -/
private theorem sandwich (X : Score2 L)
    {ε : ℝ} (he : 0 ≤ ε)
    (gap : ∀ i : Fin T.n, T.pitch i.castSucc ≤ T.pitch i.succ + ε) (t : ℝ) :
    (X.clip (T.pitch (.last _)) (T.pitch 0)).ge (t+ε) ≤ (T.sample X).ge t ∧
    (T.sample X).ge t ≤ (X.clip (T.pitch (.last _)) (T.pitch 0)).ge t := by
  simp only [Score2.clip, Score2.toScore_sup, Score2.toScore_inf,
    Score2.toScore_constant, Score.ge_sup, Score.ge_inf, Score.ge_constant]

  rw [sample, FlagChain.ge_point]
  generalize hk : FlagChain.index _ = k
  have key (i) : (Fin.succ i ≤ k) ↔ t ≤ T.pitch i := by
    rw [← hk]
    exact FlagChain.succ_le_index_iff (fun a b h x => x.trans (T.anti h)) i
  cases k using Fin.cases with
  | zero =>
      have hf (i) : ¬ t+ε ≤ T.pitch i := fun h =>
        Fin.succ_ne_zero i (le_antisymm ((key i).mpr ((le_add_of_nonneg_right he).trans h))
          (Fin.zero_le _))
      simp [hf]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [((key _).mp le_rfl)]
    | cast i =>
      have h : t ≤ T.pitch i.castSucc := (key _).mp le_rfl
      have h' : T.pitch i.succ < t := lt_of_not_ge fun z =>
        (not_lt_of_ge ((key _).mpr z)) (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ)
      have hf : ¬ t+ε ≤ T.pitch (Fin.last T.n) :=
        not_le.mpr (lt_of_le_of_lt (T.anti (Fin.le_last _))
          (h'.trans_le (le_add_of_nonneg_right he)))
      rw [cut, ite_eq_right hf, sup_bot_eq, ite_eq_left (h.trans (T.anti (Fin.zero_le _))), inf_top_eq]
      exact ⟨inf_le_of_left_le (X.ge_antitone ((gap i).trans (by gcongr))),
        le_sup_of_le_left (X.ge_antitone h)⟩


private theorem dist_aux (X Y : Score2 L) {ε : ℝ}
    (h : ∀ t, Y.ge (t+ε) ≤ X.ge t ∧ X.ge t ≤ Y.ge t) :
    dist X Y ≤ √(rk (⊤ : L) * ε^2) := by
  have rx := X.toScore.realizes_fst Y
  have ry := X.toScore.realizes_snd Y
  rw [Score2.dist_eq, rx.d2 ry]
  refine Real.sqrt_le_sqrt ?_
  have lo := (rx.le_iff ry).mp (fun t => (h t).2)
  have hi := ((ry.addConst (-ε)).le_iff rx).mp
    (fun t => by rw [Score.ge_addConst, sub_neg_eq_add]; exact (h t).1)
  rw [← X.toScore.pairLaw_real_univ Y, ← smul_eq_mul, ← integral_const, ← Score.law_pairGrid]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [lo,hi] with z l u
  exact sq_le_sq' (by linarith) (by linarith)

/-- Increasingly accurate safe tapes. -/
theorem exists_tendsto (h : ∀ᵐ z, safe z) :
    ∃ t : ℕ → Tape safe, ∀ X : Score2 L,
      Tendsto (fun n => (t n).sample X) atTop (𝓝 X) := by
  let a : ℕ → ℝ := fun n => n + 1
  have ha (n) : 0 < a n := by dsimp [a]; positivity
  have ht : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have shift (n : ℕ) : ∃ z ∈ Set.Ioo 0 (1:ℝ), ∀ i : ℕ,
      safe (z + (a n - i / a n)) := by

    have m : ∃ᶠ z in ae volume, z ∈ Set.Ioo 0 (1:ℝ) := by
      rw [frequently_ae_iff]
      change volume (Set.Ioo 0 (1:ℝ)) ≠ 0
      simp
    exact (m.and_eventually (ae_all_iff.mpr fun i =>
      (measurePreserving_add_right volume _).quasiMeasurePreserving.ae h)).exists
  choose z hz hsafe using shift
  let t (n) : Tape safe :=
    { n := 2 * (n+1)^2
      pitch := fun i => z n + (a n - i.val / a n)
      anti := fun i j hij => by
        change z n + (a n - j.val / a n) ≤ z n + (a n - i.val / a n)
        have := ha n; gcongr; exact hij
      guard := fun _ => hsafe n _ }
  have gap (n) (i : Fin (t n).n) :
      (t n).pitch i.castSucc ≤ (t n).pitch i.succ + (a n)⁻¹ := by
    apply le_of_eq
    simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  have hu : Tendsto (fun n => (t n).pitch 0) atTop atTop :=
    tendsto_atTop_mono' _ (.of_forall fun n => by simpa [t] using (hz n).1.le) ht
  have hl : Tendsto (fun n => (t n).pitch (.last _)) atTop atBot := by
    refine tendsto_atBot_mono' _ (.of_forall fun n => ?_)
      (tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp ht))
    dsimp only [t, Fin.val_last, Function.comp_apply]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show (n:ℝ) + 1 = _ from (rfl : _ = a n),
      mul_div_assoc, sq, mul_div_cancel_right₀ _ (ha n).ne']
    linarith only [(hz n).2]

  refine ⟨t, fun X => (X.tendsto_clip hl hu).congr_dist ?_⟩
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => (dist_comm ..).trans_le (dist_aux _ _
      ((t n).sandwich X (inv_nonneg.mpr (ha n).le) (gap n)))) ?_
  simpa using (((ht.inv_tendsto_atTop).pow 2).const_mul (rk (⊤ : L))).sqrt

end Tape
end OAI.NumberTheory.Langlands.BlochKato.Boiler

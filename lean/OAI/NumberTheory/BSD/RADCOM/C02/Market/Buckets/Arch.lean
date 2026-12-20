module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Slices

/-!
# Archimedean net value via trials

Same exact trial formula as NA prices, provided one uses *injective* trials.
This gives score monotonicity in the process, reducing dependence on
archimedean-specific calculations.
-/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits ScoreSector Filter
open scoped Classical

open Config

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Deck E} {K : Type} [Field K] {t : ℕ+}
  {J X : Type} [Finite X] {N : Layout J X} {w : X → ℝ}

/-- Exponential scaling built into archNet. -/
def warm (t : ℕ+) (w : X → ℝ) (T : X → ℂ) : X → ℂ :=
  fun x => (Real.exp (t * w x) : ℂ) * T x

variable {P : Primer D K} {σ : Arch K} (p : Panel P (.arch σ) t)
  (l : J → D.S.Site) {T : X → ℂ}

omit [Finite X] in
lemma warm_ne : warm t w T ≠ 0 ↔ T ≠ 0 := by
  simp [Ne, funext_iff, warm]

omit [Finite X] in
lemma read_warm (d : Trial N) :
    d.read (warm t w T) = warm t (d.score w) (d.read T) := by
  funext x
  simp only [warm, Trial.read, Trial.score, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod,
    Finset.prod_mul_distrib]

lemma arch_def (L : Layout D.S.Site X) :
    archNet p L w T = p.price.real L (warm t w T) := rfl

lemma arch_zero (L : Layout D.S.Site X) :
    archNet p L w 0 = 0 := by
  rw [arch_def, show warm t w 0 = 0 from by funext; simp [warm]]
  exact p.price.real_zero _

lemma arch_const (L : Layout D.S.Site X) (hT : T ≠ 0) (c : ℝ) :
    archNet p L (fun _ => c) T = p.price.real L T + c := by
  let z : ℂ := Real.exp (t * c)
  have h := p.price.val_smul L z T
  change p.price.val L (warm t (fun _ => c) T) =
    OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot (1 / (t : ℝ)) (OAI.NumberTheory.ExtendedRiemannHypothesis.logBot ‖z‖) + p.price.val L T at h
  have hz : ‖z‖ = Real.exp (t * c) := by simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [p.price.val_eq_real _ (warm_ne.mpr hT), p.price.val_eq_real _ hT, hz,
    OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero (Real.exp_ne_zero _), Real.log_exp, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [arch_def, h, ← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul, add_comm]

omit [Finite X] in
lemma arch_flat {d : Trial N} (h : d.Flat w) (hd : d.read T ≠ 0) (a : d.A) :
    archNet p (d.M.map l) (d.score w) (d.read T) =
      p.price.real (d.M.map l) (d.read T) + d.score w a :=
  (congrArg (fun W => archNet p (d.M.map l) W (d.read T))
    (show d.score w = fun _ => d.score w a from funext fun b => h b a)).trans
      (arch_const _ _ hd _)

lemma arch_trial (hT : T ≠ 0) {d : Trial N} (hi : Function.Injective d.word)
    (hd : d.read T ≠ 0) :
    archNet p (d.M.map l) (d.score w) (d.read T) ≤ d.len * archNet p (N.map l) w T := by
  rw [arch_def, arch_def, ← read_warm]
  exact trial_le p.price l d hi (warm_ne.mpr hT) (by rw [read_warm]; exact warm_ne.mpr hd)

lemma arch_lower (hT : T ≠ 0) (hw : N.IsScore w) {d : Trial N}
    (hi : Function.Injective d.word) (hh : d.Hist) (hd : d.read T ≠ 0) (a : d.A) :
    p.price.real (d.M.map l) (d.read T) + d.score w a ≤
      d.len * archNet p (N.map l) w T := by
  rw [← arch_flat p l (hh.flat hw) hd a]
  exact arch_trial p l hT hi hd

lemma arch_upper (hT : T ≠ 0) (hw : N.IsScore w) {b : ℝ}
    (h : ∀ d : Trial N, Function.Injective d.word → d.Hist → d.read T ≠ 0 → ∀ a : d.A,
      p.price.real (d.M.map l) (d.read T) + d.score w a ≤ d.len * b) :
    archNet p (N.map l) w T ≤ b := by
  have : Nonempty D.S.Site := ⟨D.S.core 0⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d, hi, hh, hd, hb⟩ := amplify_hist (N := N) p.price l
    (T := warm t w T) (warm_ne.mpr hT) hε
  rw [read_warm, warm_ne] at hd
  obtain ⟨a, -⟩ := Function.ne_iff.mp hd
  rw [read_warm, ← arch_def, ← arch_def, arch_flat p l (hh.flat hw) hd a] at hb
  apply le_of_mul_le_mul_left _ d.cast_len_pos
  rw [mul_add]
  exact hb.trans (add_le_add (h d hi hh hd a) le_rfl)

lemma arch_mono (hT : T ≠ 0) (hw : N.IsScore w) {z : X → ℝ} (hz : N.IsScore z)
    (h : ∀ x, w x ≤ z x) :
    archNet p (N.map l) w T ≤ archNet p (N.map l) z T :=
  arch_upper p l hT hw fun d hi hh hd a =>
    le_trans (add_le_add le_rfl (show d.score w a ≤ d.score z a from
      Finset.sum_le_sum fun i _ => h (d.word a i))) (arch_lower p l hT hz hi hh hd a)

lemma arch_low (hT : T ≠ 0) (hw : N.IsScore w) {c : ℝ} (h : ∀ x, c ≤ w x) :
    p.price.real (N.map l) T + c ≤ archNet p (N.map l) w T := by
  rw [← arch_const _ _ hT]
  exact arch_mono _ _ hT (.const ..) hw h

lemma arch_high (hT : T ≠ 0) (hw : N.IsScore w) {c : ℝ} (h : ∀ x, w x ≤ c) :
    archNet p (N.map l) w T ≤ p.price.real (N.map l) T + c := by
  rw [← arch_const _ _ hT]
  exact arch_mono _ _ hT hw (.const ..) h

lemma arch_amplify {n : ℕ} [NeZero n] {I : Type} [Finite I]
    (c : Bin (N.pow n) I)
    (hT : T ≠ 0) {s : Finset D.S.Site} (hs : s.Nonempty) (hl : (N.map l).supp ⊆ s) :
    ∃ i, let d := c.trial i
      d.read T ≠ 0 ∧
      n * archNet p (N.map l) w T ≤
        archNet p (d.M.map l) (d.score w) (d.read T)
          + p.price.width s * Real.log (Nat.card I) := by
  obtain ⟨i, hi, hb⟩ := amplify p.price l c
    (T := warm t w T) (warm_ne.mpr hT) hs hl
  rw [read_warm, warm_ne] at hi
  rw [read_warm] at hb
  exact ⟨i, hi, hb⟩

end OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

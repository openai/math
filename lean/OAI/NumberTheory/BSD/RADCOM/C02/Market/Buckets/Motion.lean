module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Arch
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Coarse

/-!
# Arch motion on scored tensors

Local estimate for one panel, via joint coarse bins and ordinary motion.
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

variable {P : Primer D K} {σ : Arch K} (p : Panel P (.arch σ) t)
  {l r m : J → D.S.Site} {τ : ℝ}
  {T : X → ℂ} {z : X → ℝ}

def mix (τ : ℝ) (w z : X → ℝ) (x : X) : ℝ :=
  (1-τ)*w x + τ*z x

/-- On a piece with small oscillations, convexity for ordinary price lifts. -/
lemma local_convex {δ η : ℝ} (hτ : τ ∈ Set.Icc 0 1) (hT : T ≠ 0)
    (hm : p.price.real (N.map m) T ≤
       (1-τ)*p.price.real (N.map l) T + τ*p.price.real (N.map r) T + η)
    (hw : N.IsScore w) (hz : N.IsScore z) (hb : Range δ w) (hb' : Range δ z) :
    archNet p (N.map m) (mix τ w z) T ≤
      (1-τ)*archNet p (N.map l) w T + τ*archNet p (N.map r) z T + η + δ := by
  have score : N.IsScore (mix τ w z) := (hw.const_mul _).add (hz.const_mul _)
  rw [← add_sub_cancel (p.price.real (N.map m) T) (_ + η + δ)]
  refine arch_high p m hT score fun x => ?_
  have e₁ := arch_low p l hT hw (c := w x - δ) fun y => by linarith only [hb x y]
  have e₂ := arch_low p r hT hz (c := z x - δ) fun y => by linarith only [hb' x y]
  unfold mix
  linarith only [hm, mul_le_mul_of_nonneg_left e₁ (sub_nonneg.mpr hτ.2),
    mul_le_mul_of_nonneg_left e₂ hτ.1]

omit [Finite X] in
lemma trial_score (d : Trial N) (hw : N.IsScore w) : d.M.IsScore (d.score w) :=
  (Layout.IsScore.pi (fun _ => hw)).pull d.local_word

omit [Finite X] in
lemma trial_mix (d : Trial N) :
    d.score (mix τ w z) = mix τ (d.score w) (d.score z) := by
  ext
  simp [Trial.score, mix, Finset.sum_add_distrib, Finset.mul_sum]

lemma trial_mobile {n : ℕ} {C : ℝ}
    (hm : Mobile (D := D) C t l r N) {d : Trial N}
    (hi : Function.Injective d.word) (hd : d.read T ≠ 0) (hn : d.len = n) :
    Mobile (D := D) (n*C) t l r d.M := by
  subst n
  intro j
  obtain ⟨a, -⟩ := Function.ne_iff.mp hd
  have : Nonempty (d.M.Leg j) := ⟨d.M.coord j a⟩
  have h : Real.log (Nat.card (d.M.Leg j)) ≤ d.len * Real.log (Nat.card (N.Leg j)) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
    exact_mod_cast Trial.castLeg_bound hi j
  rcases hm j with h'|⟨hl,hr,h'⟩
  · exact .inl (h.trans (mul_le_mul_of_nonneg_left h' (by positivity)))
  · rw [mul_assoc]
    exact .inr ⟨hl,hr,h.trans (mul_le_mul_of_nonneg_left h' (by positivity))⟩

/-- Lift convexity for unscored tensors to scores by amplifying and binning.
The palette cardinality (hence toll) is independent of the power; amplification
increases allowed log dimension linearly. -/
lemma convex_panel {I : Type} [Finite I] {C ε : ℝ} (hε : 0 < ε)
    (u : Uniform J C (ε/3) I) (n : ℕ) (hn : 0 < n) (hτ : τ ∈ Set.Icc 0 1)
    {s : Finset D.S.Site} (hs : s.Nonempty) (hm : (N.map m).supp ⊆ s)
    (htoll : p.price.width s * Real.log (Nat.card (I × I)) ≤ n * (ε/3))
    (motion : ∀ {A : Type} [Finite A] (L : Layout J A),
      Mobile (D := D) (n*C) t l r L → ∀ U,
      p.price.real (L.map m) U ≤ (1-τ) * p.price.real (L.map l) U +
        τ * p.price.real (L.map r) U + n * (ε/3))
    (hmob : Mobile (D := D) C t l r N)
    (hw : N.IsScore w) (hz : N.IsScore z) (hb : Range C w) (hb' : Range C z) (T : X → ℂ) :
    archNet p (N.map m) (mix τ w z) T ≤
      (1-τ)*archNet p (N.map l) w T + τ*archNet p (N.map r) z T + ε := by
  rcases eq_or_ne T 0 with rfl|hT
  · simpa [arch_zero] using hε.le
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, hc⟩ := u.pair n hw hz hb hb'
  obtain ⟨i, hd, h⟩ := arch_amplify p m (w := mix τ w z) c hT hs hm
  rw [trial_mix] at h
  have mid := local_convex p hτ hd
    (motion _ (trial_mobile hmob (c.inj i) hd (c.len i)) _)
    (trial_score _ hw) (trial_score _ hz) (hc i).1 (hc i).2
  have left := arch_trial p l (w := w) hT (c.inj i) hd
  have right := arch_trial p r (w := z) hT (c.inj i) hd
  rw [c.len] at left right
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  linarith only [h, mid, htoll,
    mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hτ.2), mul_le_mul_of_nonneg_left right hτ.1]

end OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

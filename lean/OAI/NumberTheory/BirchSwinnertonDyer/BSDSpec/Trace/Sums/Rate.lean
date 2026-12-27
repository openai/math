module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Packing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Filter

variable {d d' : ℕ → ℂ} {α r Z β X : ℝ} {M M' : ℂ} {f : ℝ → ℂ}

lemma Band.mono (h : Band d α r M Z β) {α' Z' β' : ℝ}
    (ha : α ≤ α') (hz : Z ≤ Z') (hb : β' - β ≤ Z' - Z) :
    Band d α' r M Z' β' := by
  intro ε hε f hf hs
  obtain ⟨C,hC,h⟩ := h ε hε f hf hs
  refine ⟨20*C, by positivity, fun X hX Y hY s hi => ?_⟩
  have q := Short.of_cont_indicator (F_continuous d r M
    (by positivity : 0 < X) hf.continuous hs) hi.compact
  apply ((h X hX Y hY s hi).raise q (by positivity) hY hz hb).mono
  rw [← mul_assoc]
  have : 1 ≤ X := by linarith
  gcongr

lemma Rate.bands (h : Rate d α r M Z)
    {Z' β' : ℝ} (hz : Z ≤ Z') (hb : β' ≤ maxBeta Z') : Band d α r M Z' β' := by
  apply h.band.mono le_rfl hz
  unfold maxBeta at *
  rw [le_min_iff] at hb
  rw [sub_le_comm, le_min_iff]
  constructor <;> linarith

lemma Rate.mono (h : Rate d α r M Z)
    {α' Z' : ℝ} (ha : α ≤ α') (hz : Z ≤ Z') :
    Rate d α' r M Z' :=
  ⟨h.r_nonneg, h.r_le.trans ha, h.Z_nonneg.trans hz, h.growth.mono ha,
    (h.bands hz le_rfl).mono ha le_rfl (by simp)⟩

lemma Rate.add (h : Rate d α r M Z) (h' : Rate d' α r M' Z) :
    Rate (fun n => d n + d' n) α r (M+M') Z := by
  refine ⟨h.r_nonneg, h.r_le, h.Z_nonneg, h.growth.add h'.growth, ?_⟩
  intro ε hε f hf hs
  obtain ⟨C,hC,h⟩ := h.band ε hε f hf hs
  obtain ⟨D,hD,h'⟩ := h'.band ε hε f hf hs
  refine ⟨C+D, by positivity, fun X hX Y hY s hi => ?_⟩
  have hx : 0 < X := by positivity
  have he : s.indicator (F (fun n => d n + d' n) r (M+M') X f) =
      (fun ξ => s.indicator (F d r M X f) ξ + s.indicator (F d' r M' X f) ξ) := by
    ext1 ξ
    by_cases hξ : ξ ∈ s
    · simp only [indicator_of_mem hξ, F, L]
      rw [test_add d d' (ψ := fun t => f t * phase t ξ) hx (hs.mul_right (f' := fun t => phase t ξ))]
      ring
    · simp [hξ]
  rw [he, add_mul, add_mul]
  exact (h X hX Y hY s hi).add (h' X hX Y hY s hi)
    (Short.of_cont_indicator (F_continuous _ _ _ hx hf.continuous hs) hi.compact)
    (Short.of_cont_indicator (F_continuous _ _ _ hx hf.continuous hs) hi.compact)

lemma Packs.transform {s : Set ℝ} {f g : ℝ → ℂ} {D V : ℝ}
    (p : Packs (s.indicator f) D V) (hf : Continuous f) (hs : IsCompact s)
    {c : ℂ} (he : ∀ t, g t = c * f t) :
    Packs (s.indicator g) D (‖c‖ * V) := by
  apply p.of_mul (Short.of_cont_indicator hf hs) (norm_nonneg _)
  intro t; by_cases ht : t ∈ s <;> simp [ht, he]

lemma Rate.smul (h : Rate d α r M Z) (c : ℂ) :
    Rate (fun n => c * d n) α r (c*M) Z := by
  refine ⟨h.r_nonneg, h.r_le, h.Z_nonneg, h.growth.smul c, ?_⟩
  intro ε hε f hf hs
  obtain ⟨C,hC,h⟩ := h.band ε hε f hf hs
  refine ⟨‖c‖*C+1, by positivity, fun X hX Y hY s hi => ?_⟩
  have he (ξ) : F (fun n => c * d n) r (c*M) X f ξ = c * F d r M X f ξ := by
    simp only [F, L, test_smul]
    ring
  apply ((h X hX Y hY s hi).transform
    (F_continuous _ _ _ (by positivity) hf.continuous hs) hi.compact he).mono
  rw [← mul_assoc, ← mul_assoc]
  gcongr
  linarith

lemma Rate.neg (h : Rate d α r M Z) :
    Rate (fun n => -(d n)) α r (-M) Z := by simpa using h.smul (-1)

lemma Rate.sub (h : Rate d α r M Z) (h' : Rate d' α r M' Z) :
    Rate (fun n => d n - d' n) α r (M-M') Z := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Rate.zero_mean (h : Rate d α r 0 Z) {r' : ℝ} (hr' : 0 ≤ r') (hle : r' ≤ α) :
    Rate d α r' 0 Z := by
  refine ⟨hr', hle, h.Z_nonneg, h.growth, ?_⟩
  have he : F d r' 0 = F d r 0 := by ext; simp [F, L_zero]
  unfold Band
  simp_rw [he]
  exact h.band

lemma Rate.rpow (h : Rate d α r M Z) (u : ℝ) (hu : 0 ≤ r+u) :
    Rate (fun n => (↑((n:ℝ)^u) : ℂ) * d n) (α+u) (r+u) M Z := by
  refine ⟨hu, add_le_add_left h.r_le _, h.Z_nonneg, h.growth.rpow u, ?_⟩
  intro ε hε f hf hs
  let g := fun t => (↑(Real.exp (u*t)) : ℂ) * f t
  have hg : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ (fun t => Real.exp (u*t)))).mul hf
  have hs' : HasCompactSupport g := hs.mul_left
  obtain ⟨C,hC,h⟩ := h.band ε hε g hg hs'
  refine ⟨C, hC, fun X hX Y hY s hi => ?_⟩
  have hx : 0 < X := by positivity
  have he (ξ) : F (fun n => (↑((n:ℝ)^u) : ℂ) * d n) (r+u) M X f ξ =
      ↑(X^u) * F d r M X g ξ := by
    unfold F L test
    rw [mul_sub, mul_finsum_mem]
    congr 1
    · refine finsum_mem_congr rfl fun n hn => ?_
      dsimp only
      rw [logAt_rpow hx hn, Complex.ofReal_mul]
      unfold g; ring
    · rw [rpow_add hx, Complex.ofReal_mul]
      simp_rw [add_mul, Real.exp_add, Complex.ofReal_mul]
      simp only [g, mul_assoc]
      ring
  apply ((h X hX Y hY s hi).transform (F_continuous _ _ _ hx hg.continuous hs')
    hi.compact he).mono
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show α+u-1/2+ε = α-1/2+ε+u by ring, rpow_add hx (α-1/2+ε)]
  exact le_of_eq (by ring)

lemma Rate.of_pointwise (hr : 0 ≤ r) (hle : r ≤ α) (hz : 0 ≤ Z) (hg : Growth d α)
    (h : ∀ ε : ℝ, 0 < ε → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ ξ : ℝ, |ξ| ≤ 2*X →
        ‖F d r M X f ξ‖ ≤ C * X^(α-1/2+ε)) :
    Rate d α r M Z := by
  refine ⟨hr, hle, hz, hg, ?_⟩
  intro ε hε f hf hs
  obtain ⟨C,hC,h⟩ := h ε hε f hf hs
  obtain ⟨A,_,hg⟩ := hg
  obtain ⟨D,hD,h'⟩ := F_l2_high A M hle hf.continuous hs hε
  let R := D + 2*C
  have hR : 0 < R := by unfold R; positivity
  refine ⟨400 * R, by positivity, fun X hX Y hY s hi => ?_⟩
  rw [mul_assoc 400]
  apply Packs.of_trivial (F_continuous _ _ _ (by positivity) hf.continuous hs)
    hi hY (by positivity) hz ((min_le_left _ _).trans (by linarith))
  rcases le_total X Y with hxy | hyx
  · apply (h' d hg X hX Y hxy s hi).trans
    gcongr
    unfold R; linarith
  · calc
      _ ≤ √(volume.real s) * (C * X^(α-1/2+ε)) := by
        apply l2_bound (by positivity) hi.compact.measure_ne_top
        filter_upwards [ae_restrict_mem hi.meas] with ξ hξ
        exact h X hX ξ ((hi.abs_le hξ).trans (by gcongr))
      _ ≤ (2 * √Y) * (C * X^(α-1/2+ε)) := by
        gcongr 1
        apply sqrt_le_iff.mpr
        rw [mul_pow, sq_sqrt (by positivity)]
        exact ⟨by positivity, (hi.volume_le (by positivity)).trans (by gcongr; norm_num)⟩
      _ = 2*C * X^(α-1/2+ε) * √Y := by ring
      _ ≤ _ := by gcongr; unfold R; linarith

lemma Rate.of_small (hr : 0 ≤ r) (hle : r ≤ α) (hz : 0 ≤ Z) (hg : Growth d α)
    (h : Small d α) : Rate d α r 0 Z := by
  apply of_pointwise hr hle hz hg
  intro ε hε f hf hs
  obtain ⟨C,hC,h⟩ := h _ hs ε hε
  obtain ⟨D,hD,hb⟩ := smooth_bound hf.continuous hs
  refine ⟨D*C, by positivity, fun X hX ξ _ => ?_⟩
  rw [F, L_zero, mul_assoc, mul_comm D]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h X hX) hD.le)
  apply test_mass d (by positivity) hs
  · exact fun _ ht => subset_tsupport f (left_ne_zero_of_mul ht)
  · intro t _; simpa [norm_phase] using hb t

lemma Rate.of_lower (hr : 0 ≤ r) (hle : r ≤ α) (hz : 0 ≤ Z) (hg : Growth d (α-1/2)) :
    Rate d α r 0 Z :=
  .of_small hr hle hz (hg.mono (by linarith)) hg.small

lemma Rate.zero (hr : 0 ≤ r) (hle : r ≤ α) (hz : 0 ≤ Z) : Rate (fun _ => 0) α r 0 Z :=
  .of_lower hr hle hz (.of_eventually_zero (.of_forall fun _ => rfl) _)

lemma Rate.congr_eventually (h : Rate d α r M Z)
    (he : ∀ᶠ n in cofinite, d n = d' n) :
    Rate d' α r M Z := by
  have h' : Growth (fun n => d' n - d n) (α-1/2) :=
    .of_eventually_zero (he.mono fun _ hn => sub_eq_zero.mpr hn.symm) _
  simpa only [add_zero, add_sub_cancel] using
    h.add (.of_lower h.r_nonneg h.r_le h.Z_nonneg h')

lemma Rate.congr (h : Rate d α r M Z) (he : ∀ n, 2 ≤ n → d n = d' n) :
    Rate d' α r M Z :=
  h.congr_eventually (eventually_two.mono he)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

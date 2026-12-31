module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Reading tests with extended thresholds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped ENNReal

namespace ExtendedTest

def clip (f : Plane → ℝ≥0∞) (n : ℕ) (q : Plane) : ℝ := (min (f q) n).toReal

theorem ofReal_clip (f : Plane → ℝ≥0∞) (n : ℕ) (q : Plane) :
    ENNReal.ofReal (clip f n q) = min (f q) n :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (min_le_right ..))

theorem iSup_clip (f : Plane → ℝ≥0∞) (q : Plane) :
    ⨆ n, ENNReal.ofReal (clip f n q) = f q := by
  simp_rw [ofReal_clip]
  rw [← inf_iSup_eq]
  rw [ENNReal.iSup_natCast, inf_top_eq]

private lemma pos (a b : ℝ) (ha : 0 ≤ a) : a < b⁺ ↔ a < b :=
  lt_max_iff.trans (or_iff_left ha.not_gt)

theorem ofReal_lsc {f : Plane → ℝ} :
    LowerSemicontinuous (fun q => ENNReal.ofReal (f q)) ↔ IsDepth f := by
  constructor
  · intro h q b hb
    rcases lt_or_ge b 0 with h0 | h0
    · exact .of_forall fun _ => h0.trans_le (posPart_nonneg _)
    have he (r) : ENNReal.ofReal b < ENNReal.ofReal (f r) ↔ b < (f r)⁺ :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).trans (pos _ _ h0).symm
    exact (h q _ ((he _).mpr hb)).mono fun r => (he r).mp
  · intro h q b hb
    have he (r) : b < ENNReal.ofReal (f r) ↔ b.toReal < (f r)⁺ :=
      (ENNReal.lt_ofReal_iff_toReal_lt hb.ne_top).trans
        (pos _ _ ENNReal.toReal_nonneg).symm
    exact (h q _ ((he _).mp hb)).mono fun r => (he r).mpr

theorem depth_clip {f} (h : LowerSemicontinuous f) (n : ℕ) :
    IsDepth (clip f n) := by
  rw [← ofReal_lsc]
  simp only [ofReal_clip]
  exact h.inf lowerSemicontinuous_const

end ExtendedTest

namespace LocalScene

open ExtendedTest

variable {p : ℕ} [Fact p.Prime] {N X L : Type} [Finite X] [Finite L]
  [VerticalSystem] [Nontrivial N]
variable (c : LocalScene p N)

def etest (a : Apt N) (t : ℝ) (r : Reading p X) (f : Plane → ℝ≥0∞) :
    State c.D.data X :=
  ⨆ n, c.test a t r (clip f n)

variable [TestAPI] [Nonempty L] {a : Apt N} {t : ℝ} {r : Reading p X}
  {f : Plane → ℝ≥0∞}
  {s : State c.D.data L} {x : L → X}

theorem etest_le_iff (hr : r.Valid) (hf : LowerSemicontinuous f) :
    (c.etest a t r f).pull x ≤ s ↔
    c.Held s (0,t) x ∧ ∀ᵐ q ∂Λ Plane, f q ≤ (c.spectrum s).profile a t x r q := by
  simp only [etest, State.pull_iSup, iSup_le_iff,
    test_le_iff c hr (depth_clip hf _), Spectrum.accepts_iff _ hr (depth_clip hf _),
    forall_and, forall_const, ← ae_all_iff]
  simp only [← iSup_le_iff, iSup_clip]

theorem pull_etest_ofReal (a t) (hr : r.Valid) {g} (hg : IsDepth g) (x : L → X) :
    (c.etest a t r (fun q => ENNReal.ofReal (g q))).pull x = (c.test a t r g).pull x := by
  apply eq_of_forall_ge_iff
  intro s
  rw [c.etest_le_iff hr (ofReal_lsc.mpr hg), test_le_iff c hr hg, Spectrum.accepts_iff _ hr hg]

theorem etest_ofReal [Nonempty X] (a t) (hr : r.Valid) {g} (hg : IsDepth g) :
    c.etest a t r (fun q => ENNReal.ofReal (g q)) = c.test a t r g := by
  simpa using pull_etest_ofReal c a t hr hg id

theorem etest_cost (hx : c.Held s (0,t) x) (hr : r.Valid) (hf : LowerSemicontinuous f) :
    s.gap ((c.etest a t r f).pull x) ≤
    ∫⁻ q, ENNReal.ofReal r.weight *
      (f q - (c.spectrum s).profile a t x r q) ∂Λ Plane := by
  rw [etest, State.pull_iSup, State.gap_iSup_of_directed]
  · refine iSup_le fun n => (c.test_cost hx hr (depth_clip hf n)).trans
      (lintegral_mono fun q => ?_)
    rw [ofReal_clip]
    gcongr
    exact min_le_left ..
  · refine Monotone.directed_le fun m n h =>
      State.pull_mono x (c.test_mono a t hr (depth_clip hf m) (ae_of_all _ fun q => ?_))
    refine le_trans ?_ (le_posPart _)
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) (min_le_right ..))
      (min_le_min le_rfl (Nat.cast_le.mpr h))

end LocalScene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

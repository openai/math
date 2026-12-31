module

public import OAI.NumberTheory.Langlands.EulerData.StripAPI
import OAI.NumberTheory.Langlands.EulerData.HasSpectrum.SpectrumSum
import OAI.Analysis.Langlands.WindowSum

/-!
# The strip-spectrum hypothesis and reduction of the critical case
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open Complex MerUnits

variable {K : Type} [Field K] [NumberField K] {D : EulerData K}
  {m : ℂ → ℕ} {b : ℝ → ℕ}

/-- Edge multiplicity at real part `r`, for `r=0` or `r=1`. -/
def edge (b : ℝ → ℕ) (r : ℝ) (z : ℂ) : ℕ :=
  if z.re = r then b (-z.im) else 0

def edgePoint (r t : ℝ) : ℂ := r - I * t

@[simp] lemma edgePoint_re (r t : ℝ) : (edgePoint r t).re = r := by simp [edgePoint]
@[simp] lemma edgePoint_im (r t : ℝ) : (edgePoint r t).im = -t := by simp [edgePoint]
@[simp] lemma edge_edgePoint (r t : ℝ) : edge b r (edgePoint r t) = b t := by simp [edge]

lemma edgePoint_injective (r : ℝ) : Function.Injective (edgePoint r) := by
  intro x y h
  simpa using congrArg im h

lemma edge_support (r : ℝ) :
    Function.support (edge b r) ⊆ edgePoint r '' Function.support b := by
  intro z hz
  simp [Function.mem_support, edge] at hz
  exact ⟨_, hz.2, by apply Complex.ext <;> simp [hz.1]⟩

lemma hasSum_edge_iff {R : Type*} [NormedRing R] (r : ℝ) (f : ℂ → R) (u : R) :
    HasSum (fun z ↦ (edge b r z : R) * f z) u ↔
      HasSum (fun t ↦ (b t : R) * f (edgePoint r t)) u := by
  rw [← (edgePoint_injective r).hasSum_iff]
  · simp [Function.comp_def]
  · intro z hz
    have : edge b r z = 0 := by
      by_contra h
      obtain ⟨t, _, e⟩ := edge_support r h
      exact hz ⟨_, e⟩
    simp [this]

lemma stripSigned_eq (z : ℂ) :
    stripSigned m b z = (m z : ℤ) - edge b 0 z - edge b 1 z := by
  by_cases h : z.re = 0
  · simp [stripSigned, edge, h]
  by_cases h' : z.re = 1
  · simp [stripSigned, edge, h']
  simp [stripSigned, edge, h, h']

open scoped ContDiff ComplexConjugate

/-- As `HasStripSpectrum`, but assuming only trace on positive time.
Already sufficient for continuation, divisor and regularized determinant;
the conductor here is arbitrary as regards the trace hypothesis. -/
structure HasPositiveSpectrum (D : EulerData K) (m : ℂ → ℕ) (b : ℝ → ℕ) : Prop where
  b_finite : (Function.support b).Finite
  strip (z : ℂ) : m z ≠ 0 → 0 < z.re ∧ z.re < 1
  symmetry (z : ℂ) : m (1 - conj z) = m z
  count : MerUnits.GoodCount (fun z ↦ (m z : ℤ))
  trace (h : ℝ → ℂ) : ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Set.Ioi 0 →
    HasSum (fun z ↦ (stripSigned m b z : ℂ) * laplace h (z - 1/2)) (-D.trace h)

lemma HasStripSpectrum.positive (H : D.HasStripSpectrum m b) :
    D.HasPositiveSpectrum m b :=
  ⟨H.b_finite, H.strip, H.symmetry, H.count, fun _ hs hc _ ↦ H.trace _ hs hc⟩

namespace HasPositiveSpectrum

variable (H : D.HasPositiveSpectrum m b)

include H

lemma edge_finite (r : ℝ) : (Function.support (edge b r)).Finite :=
  (H.b_finite.image _).subset (edge_support r)

lemma poles_finite : {z | stripSigned m b z < 0}.Finite := by
  apply ((H.edge_finite 0).union (H.edge_finite 1)).subset
  intro z hz
  rw [Set.mem_ofPred, stripSigned_eq] at hz
  simp only [Set.mem_union, Function.mem_support]
  omega

lemma signed_strip (z : ℂ) (hz : stripSigned m b z ≠ 0) :
    0 ≤ z.re ∧ z.re ≤ 1 := by
  unfold stripSigned at hz
  split at hz
  · constructor <;> grind
  · have := H.strip z (by omega)
    exact ⟨this.1.le, this.2.le⟩

lemma goodCount : GoodCount (stripSigned m b) := by
  intro a ha
  apply (H.count a ha).congr_cofinite
  have he (r : ℝ) : ∀ᶠ z in Filter.cofinite, edge b r z = 0 := H.edge_finite r
  filter_upwards [he 0, he 1] with z h₀ h₁
  simp [stripSigned_eq, h₀, h₁]

end HasPositiveSpectrum

/-- In particular the manuscript's unit-window count suffices. -/
lemma count_of_window (m : ℂ → ℕ) {C : ℝ}
    (h : ∀ T : ℝ, ∀ s : Finset ℂ, (∀ z ∈ s, |z.im - T| ≤ 1) →
      (∑ z ∈ s, (m z : ℝ)) ≤ C * Real.log (2 + |T|)) :
    GoodCount (fun z ↦ (m z : ℤ)) := by
  intro a ha
  apply (summable_of_window (t := im) ha (fun _ ↦ by positivity) h).of_nonneg_of_le
    (fun _ ↦ by positivity)
  intro z
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right (abs_im_le_norm z) _) (by linarith)) (by positivity)

/-! Critical-line reduction -/

variable {n : ℝ → ℕ}

/-- Degree-one spectrum supported on the critical line. -/
def middle (n : ℝ → ℕ) (z : ℂ) : ℕ :=
  if z.re = 1/2 then n z.im else 0

lemma middle_support (n : ℝ → ℕ) (z : ℂ) (hz : middle n z ≠ 0) : z.re = 1/2 := by
  by_contra h; simp [middle, h, -one_div] at hz

lemma stripSigned_middle (n b : ℝ → ℕ) :
    stripSigned (middle n) b = signedSpectrum n b := by
  funext z
  by_cases h : z.re = 1/2
  · norm_num [stripSigned, signedSpectrum, middle, h]
  simp only [stripSigned, signedSpectrum, middle, ite_eq_right h, Int.natCast_zero]
  split <;> simp

lemma hasSum_middle {R : Type*} [NormedRing R] {f : ℕ → ℂ → R} {u : R}
    (h0 : ∀ z, f 0 z = 0)
    (hs : HasSum (fun z ↦ f (middle n z) z) u) :
    HasSum (fun t ↦ f (n t) (1/2 + I * t)) u := by
  let p (t : ℝ) := 1/2 + I * t
  have hi : Function.Injective p := by intro x y h; simpa [p] using congrArg im h
  rw [← hi.hasSum_iff] at hs
  · simpa [Function.comp_def, p, middle] using hs
  · intro z hz
    have : z.re ≠ 1/2 := fun he ↦ hz ⟨z.im, by apply Complex.ext <;> simp [p, he]⟩
    simp [middle, this, h0, -one_div]

lemma HasSpectrum.toStrip (h : D.HasSpectrum n b) : D.HasStripSpectrum (middle n) b where
  b_finite := h.b_finite
  strip z hz := by rw [middle_support n z hz]; norm_num
  symmetry z := by
    have h' : 1 - z.re = 1/2 ↔ z.re = 1/2 := by constructor <;> intro <;> linarith
    simp [middle, h', -one_div]
  count := by
    intro a ha
    apply (h.goodCount a ha).of_nonneg_of_le (fun _ ↦ by positivity)
    intro z
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases he : z.re = 1/2
    · simp [middle, signedSpectrum, he]
    · simp [middle, he, -one_div]
  trace f hf hc := by rw [stripSigned_middle]; exact h.trace_hasSum f hf hc

theorem StripAnalyticTheorem.critical (h : StripAnalyticTheorem) : SpectralAnalyticTheorem := by
  intro K _ _ D n b ht hs
  simpa only [stripSigned_middle] using h ht hs.toStrip

theorem StripDeterminantEtaTheorem.critical (h : StripDeterminantEtaTheorem) :
    DeterminantEtaTheorem := by
  intro K _ _ D n b ht hs
  obtain ⟨⟨F, G, H, hF, hG, hH, he⟩, -, hη⟩ := h ht hs.toStrip
  constructor
  · refine ⟨F, G, H, hF, ⟨hG.entire, fun s hs ↦ ?_⟩, hH, he⟩
    obtain ⟨g, hg, hsum, e⟩ := hG.regularized s hs
    exact ⟨_, hg, fun u hu ↦ hasSum_middle
      (f := fun k z ↦ k * (((s-z)/(2*Real.pi)) ^ (-u))) (by simp) (hsum u hu), e⟩
  · obtain ⟨eta, g, hsum, he⟩ := hη (middle_support n)
    refine ⟨eta, g, fun u hu ↦ ?_, ?_⟩
    · simpa using hasSum_middle
        (f := fun k z ↦ (k:ℂ) * Real.sign z.im *
          (((|z.im| : ℝ) : ℂ) / (2 * Real.pi)) ^ (-u))
        (by simp) (hsum u hu)
    · rwa [show n 0 = middle n (1/2) by simp [middle]]

end OAI.NumberTheory.Langlands.EulerData

module

public import OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum.Determinant

/-!
# The tail zeta and determinant

Here we delete an arbitrary finite submultiset `d` from the degree-one
spectral multiplicity `m`, leaving multiplicity `n`. Via the binomial
shift of the sequence (base `s=2`), we get P3's regularization through
the center, including the tail lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum

open Set Filter Complex
open scoped Topology Real

open MerUnits ZetaReg Mellin Canonical

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m d n : ℂ → ℕ} {b : ℝ → ℕ}
  (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered) {s : ℂ}

private lemma value_eq (D : EulerData K) (s : ℂ) :
    value D 2 - freq s 2 * residue D = value D s := by
  unfold value freq residue
  push_cast
  generalize D.shifts = A
  induction A using Multiset.induction with
  | empty => simp
  | @cons μ A ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [← ih]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring

include sp

private lemma smaller_right (le : ∀ z, n z ≤ m z) (hs : 1 < s.re) (z : ℂ) (hz : n z ≠ 0) :
    z.re < s.re :=
  (sp.strip z (by have := le z; omega)).2.trans hs

private lemma smaller_sequence (le : ∀ z, n z ≤ m z) (hs : 1 < s.re) :
    SequenceHyp n (freq s) :=
  (sp.countOne.mono le).seq_freq (sp.smaller_right le hs)

include hD

private lemma right_tail (e : ∀ z, m z = d z + n z) (hd : (Function.support d).Finite)
    (hs : 1 < s.re) :
    ∃ g, HasZeta n (freq s) g ∧
      g 1 = residue D ∧
      zeta g 0 = value D s + (mass b + mass b : ℂ) - mass d ∧
      sp.midDet s = det g * finitePoly hd id tauUnit s := by
  have hseq := sp.smaller_sequence (n := n) (fun z ↦ by rw [e]; omega) hs
  have hne (z : ℂ) (hz : d z ≠ 0) :=
    ne_of_apply_ne re (sp.smaller_right (fun z ↦ by rw [e]; omega) hs z hz).ne'
  have hr : Reg (zseries n (freq s)) _ _ _ _ :=
    ((sp.reg_mid hD hs).sub (reg_finite_freq hd (x := id) hne)).congr (fun u hu ↦ by
      have hu' : 1 < u.re := by linarith
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, eq_comm]
      exact HasSum.tsum_eq ((((sp.sequenceHyp hs).series hu').hasSum.sub
        (hseq.series hu').hasSum).congr_fun (fun z ↦ by simp [e, add_mul])))
  rw [sub_zero] at hr
  refine ⟨_, hseq.hasZeta hr, hr.residue, hr.value, ?_⟩
  rw [hr.determinant, div_mul_cancel₀]
  rw [finitePoly_apply]
  exact Finset.prod_ne_zero_iff.mpr (fun z hz ↦ pow_ne_zero _ (freq_ne (hne z (by simpa using hz))))

/-- Delete arbitrary finite submultiset `d` (and edge terms). We get the
following form of (ana:tail) plus the ensuing determinant identification:

* for **each** s away from the remaining frequencies, the spectral zeta
  of the tail (principal powers) has numerator `F s`, prescribed
  residue at one, value at zero
  given by P3's linear polynomial plus an integer, and exponential
  determinant `H s`, with
* `H` entire, recovering the full degree-one determinant after multiplying
  back the ordinary factors for `d`;
* joint holomorphy of the numerator wherever in an open set satisfying the
  slit-plane condition; local normal convergence there for Re(u)>1. -/
theorem tail (e : ∀ z, m z = d z + n z) (hd : (Function.support d).Finite) :
    ∃ (H : ℂ → ℂ) (F : ℂ → ℂ → ℂ),
      Differentiable ℂ H ∧
      (∀ s, sp.midDet s = H s * finitePoly hd id tauUnit s) ∧
      (∀ s, n s = 0 →
        HasZeta n (freq s) (F s) ∧ F s 1 = residue D ∧
        zeta (F s) 0 = value D s + (mass b + mass b : ℂ) - mass d ∧
        H s = det (F s)) ∧
      ∀ (s u : ℂ), (∀ᶠ t in 𝓝 s, ∀ z, n z ≠ 0 → freq t z ∈ slitPlane) →
        DifferentiableAt ℂ (Function.uncurry F) (s,u) ∧
        (1 < u.re → SeriesAt (fun z p ↦ n z * freq p.1 z ^ (-p.2)) (s,u)) := by
  have le : ∀ z, n z ≤ m z := fun z ↦ by rw [e]; omega
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hseq := sp.smaller_sequence le h2
  obtain ⟨g,hg,hg1,hg0,-⟩ := sp.right_tail hD e hd h2
  let H (s : ℂ) :=
    det g * exp (freq s 2 * deriv g 1) * canon n (freq 2) (-freq s 2)
  let F (s : ℂ) := shiftNum n (freq 2) g (freq s 2)
  have hfreq : Differentiable ℂ (fun s ↦ freq s 2) := by unfold freq; fun_prop
  have hH : Differentiable ℂ H :=
    ((hfreq.mul_const _).cexp.const_mul _).mul
      ((hseq.count (by norm_num)).differentiable.comp hfreq.neg)
  have shift (s : ℂ) (hs : n s = 0) :
      HasZeta n (freq s) (F s) ∧ F s 1 = residue D ∧
      zeta (F s) 0 = value D s + (mass b + mass b : ℂ) - mass d ∧ H s = det (F s) := by
    obtain ⟨hf,h1,h0,hdet⟩ := hseq.shift (w := freq s 2) hg (fun z hz ↦ by
      rw [freq_shift]
      exact freq_ne (by rintro rfl; contradiction))
    rw [funext (fun z ↦ freq_shift s z 2)] at hf
    refine ⟨hf,h1.trans hg1,h0.trans ?_,hdet.symm⟩
    rw [hg0, hg1, ← value_eq D s]
    ring
  refine ⟨H,F,hH,?_,shift,?_⟩
  · exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
      (fun z _ ↦ sp.analytic_midDet hD z)
      (fun z _ ↦ (hH.analyticAt z).mul ((finitePoly_entire ..).analyticAt z))
      (z₀ := 2) (by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h2] with s hs
        obtain ⟨p,hp,-,-,hp'⟩ := sp.right_tail hD e hd hs
        obtain ⟨hf,-,-,hf'⟩ := shift s (by
          by_contra h
          exact (sp.smaller_right le hs s h).false)
        rw [hf', hf.unique hp, hp']))
  · intro s u hs
    have hfam : ∀ᶠ p in 𝓝 (s,u),
        ShiftFamily n (freq 2) Prod.snd (fun p ↦ freq p.1 2) p := by
      filter_upwards [(continuous_fst.tendsto _).eventually hs] with p hp
      have dw := (hfreq _).comp p differentiableAt_fst
      refine ⟨differentiableAt_snd, dw, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [freq_shift]
        exact slitPlane_ne_zero (hp z hz)
      · apply (dw.const_add _).clog
        simpa [Function.comp_def, freq_shift] using hp z hz
    refine ⟨hseq.shiftNum_diff hg hfam, fun hu ↦ ?_⟩
    simpa [rem, freq_shift] using hseq.rem_shift (k := 0) hfam (by simpa)

omit hD

/-- The slit condition on the disk of (ana:tail): we deleted all nearby
frequencies. Distances here are unscaled. -/
lemma tail_disk (e : ∀ z, n z ≤ m z) {s₀ : ℂ} {R : ℝ}
    (hs₀ : 1 < s₀.re)
    (h : ∀ z, n z ≠ 0 → R + ‖s₀ - 1/2‖ ≤ ‖s₀ - z‖)
    (hs : ‖s - 1/2‖ < R) :
    n s = 0 ∧ (∀ᶠ t in 𝓝 s, ∀ z, n z ≠ 0 → freq t z ∈ slitPlane) := by
  suffices h' : ∀ᶠ t in 𝓝 s, ∀ z, n z ≠ 0 → freq t z ∈ slitPlane from
    ⟨by
      by_contra hn
      exact slitPlane_ne_zero (h'.self_of_nhds s hn) (by simp [freq]), h'⟩
  have ho : IsOpen {s : ℂ | ‖s - 1/2‖ < R} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  filter_upwards [ho.mem_nhds hs] with t ht z hz
  change ‖t - 1/2‖ < R at ht
  have hdist : ‖s₀ - t‖ < ‖s₀ - z‖ := by
    have := norm_sub_le (s₀ - 1/2) (t - 1/2)
    rw [sub_sub_sub_cancel_right] at this
    linarith [h z hz]
  rw [freq, ← ofReal_ofNat, ← ofReal_mul, mem_slitPlane_iff, div_ofReal_re, div_ofReal_im]
  have hp : 0 < 2*π := by positivity
  by_cases he : t.im = z.im
  · left
    apply div_pos _ hp
    have h1 := sp.smaller_right e hs₀ z hz
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at hdist
    simp only [normSq_apply, sub_re, sub_im, he] at hdist
    rw [sub_re]
    nlinarith
  · right
    exact div_ne_zero (by rwa [sub_im, sub_ne_zero]) hp.ne'

/-- Nearby frequencies can indeed be finitely deleted. -/
lemma nearby_finite (s₀ : ℂ) (r : ℝ) :
    {z | m z ≠ 0 ∧ ‖s₀ - z‖ ≤ r}.Finite := by
  have h := sp.countOne.eventually (‖s₀‖ + r)
  rw [← compl_compl {z | m z ≠ 0 ∧ ‖s₀ - z‖ ≤ r}]
  change ∀ᶠ z in cofinite, ¬ (m z ≠ 0 ∧ ‖s₀ - z‖ ≤ r)
  filter_upwards [h] with z hz
  rintro ⟨hm,hr⟩
  exact (hz hm).not_ge (by
    calc
      ‖id z‖ = ‖s₀ - (s₀ - z)‖ := by simp
      _ ≤ ‖s₀‖ + ‖s₀ - z‖ := norm_sub_le ..
      _ ≤ _ := by gcongr)

end OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum

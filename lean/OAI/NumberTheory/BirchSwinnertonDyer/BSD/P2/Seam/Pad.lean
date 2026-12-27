module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingPanel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Padding with a mass budget

`padBound` computes a sufficient padding time for a given small positive mass budget
(and an excluded time band). It works simultaneously for any larger time, and for
either sign of the input, to facilitate disjoint switch witnesses etc. For negative
times we have small ν instead of μ. The operation is pointwise; in controlled
families with at-most-exponentially-small budget the time grows at most linearly.
-/

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
namespace Seam

def padTimes (p : Seam) (d : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ (0 < d → ∀ T ≥ t, ∀ i v,
    (p.panel T i v).mu ≤ d/4 ∧
    ((-p).panel T i v).mu ≤ d/4 ∧
    (p.panel (-T) i v).nu ≤ d/4 ∧
    ((-p).panel (-T) i v).nu ≤ d/4)}

/-- Sufficient panel time, with mass budget `d > 0` and excluded time radius `L`. -/
def padBound (p : Seam) (d L : ℝ) : ℝ :=
  max (2 * L) (sInf (p.padTimes d) + 1)

private lemma small_aux (M N d T : ℝ) (hd : 0 < d)
    (hT : 4 * ell (4 * M * N * d⁻¹) ≤ T) :
    M * exp (-(T/4)) * N ≤ d/4 := by
  have h : 4 * M * N * d⁻¹ ≤ exp (T/4) := by
    refine le_trans ?_ (exp_le_exp.mpr (by linarith : ell (4*M*N*d⁻¹) ≤ T/4))
    rw [exp_ell]
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  rw [exp_neg]
  field_simp at h ⊢
  linarith

private lemma good_times (F : Level) :
    ∃ k : ℕ, ∃ M > 0, ∀ (p : Seam), p.AtLevel F → ∀ d,
      4 * ell (4 * M * p.decayNorm (1/4) k * d⁻¹) ∈ p.padTimes d := by
  obtain ⟨k,M,hM,b⟩ := panel_mass F
  refine ⟨k,M,hM, fun p hp d => ?_⟩
  have h : 0 ≤ 4 * ell (4 * M * p.decayNorm (1/4) k * d⁻¹) := by positivity
  refine ⟨h, fun hd T ht i v => ?_⟩
  have hT := h.trans ht
  have h' := small_aux _ _ _ _ hd ht
  have hneg : (-p).decayNorm (1/4) k ≤ p.decayNorm (1/4) k :=
    (p.smooth.hasDecay (by norm_num)).norm_neg k
  have h'' := (mul_le_mul_of_nonneg_left hneg (mul_nonneg hM.le (exp_nonneg _))).trans h'
  refine ⟨(b p hp T i v).1.trans ?_, (b (-p) hp.neg T i v).1.trans ?_,
    (b p hp _ i v).2.trans ?_, (b (-p) hp.neg _ i v).2.trans ?_⟩
  · rwa [abs_of_nonneg hT, show T/4 - T/2 = -(T/4) by ring]
  · rwa [abs_of_nonneg hT, show T/4 - T/2 = -(T/4) by ring]
  · rwa [abs_neg, abs_of_nonneg hT, show T/4 + -T/2 = -(T/4) by ring]
  · rwa [abs_neg, abs_of_nonneg hT, show T/4 + -T/2 = -(T/4) by ring]

variable (p : Seam) (d L : ℝ)

lemma padTimes_nonempty : (p.padTimes d).Nonempty := by
  obtain ⟨F,hF⟩ := p.level
  obtain ⟨_,_,_,b⟩ := good_times F
  exact ⟨_, b p hF d⟩

lemma padBound_mem : p.padBound d L ∈ p.padTimes d := by
  have h : sInf (p.padTimes d) < p.padBound d L :=
    (lt_add_one _).trans_le (le_max_right ..)
  obtain ⟨_,⟨h₁,h₂⟩,h'⟩ := exists_lt_of_csInf_lt (p.padTimes_nonempty d) h
  exact ⟨h₁.trans h'.le, fun hd T ht => h₂ hd T (h'.le.trans ht)⟩

lemma padBound_mass (hd : 0 < d) {T : ℝ} (ht : p.padBound d L ≤ T) (i v) :
    (p.panel T i v).mu ≤ d/4 ∧
    ((-p).panel T i v).mu ≤ d/4 ∧
    (p.panel (-T) i v).nu ≤ d/4 ∧
    ((-p).panel (-T) i v).nu ≤ d/4 :=
  (p.padBound_mem d L).2 hd T ht i v

lemma padBound_nonneg : 0 ≤ p.padBound d L := (p.padBound_mem d L).1

lemma two_mul_le_padBound : 2 * L ≤ p.padBound d L := le_max_left ..

lemma le_padBound : L ≤ p.padBound d L := by
  linarith [p.padBound_nonneg d L, p.two_mul_le_padBound d L]

lemma padBound_le (F : Level) :
    ∃ k : ℕ, ∃ M > 0, ∀ (p : Seam), p.AtLevel F → ∀ d L,
      p.padBound d L ≤ max (2*L) (4 * ell (M * p.decayNorm (1/4) k * d⁻¹) + 1) := by
  obtain ⟨k,M,hM,b⟩ := good_times F
  refine ⟨k,4*M,by positivity, fun p hp d L => ?_⟩
  have h : BddBelow (p.padTimes d) := ⟨0, fun _ ht => ht.1⟩
  exact max_le_max le_rfl (add_le_add (csInf_le h (b p hp d)) le_rfl)

/-- Positive representative on a positive half-line, with small μ mass. -/
def pad : Seam := p.panel (p.padBound d L) 0 false

lemma pad_nonneg : 0 ≤ p.pad d L := p.panel_nonneg _ _ _

lemma pad_nulls : p.pad d L - p ∈ nulls Seam := p.panel_nulls ..

lemma pad_decay : (p.pad d L).HasDecay 2 := p.panel_decay ..

lemma pad_zero_of_nulls (hp : p ∈ nulls Seam) : p.pad d L = 0 :=
  p.panel_zero_of_nulls _ _ _ hp

@[simp] lemma zero_pad : pad 0 d L = 0 :=
  pad_zero_of_nulls _ _ _ (nulls Seam).zero_mem

lemma pad_atLevel {F : Level} {p : Seam} (hp : p.AtLevel F) (d L) :
    (p.pad d L).AtLevel F :=
  panel_atLevel hp ..

lemma pad_mu (hd : 0 < d) : (p.pad d L).mu ≤ d :=
  (p.padBound_mass d L hd le_rfl 0 false).1.trans (by linarith)

variable {p d L}

lemma pad_support {z : TimeAxis} (h : p.pad d L z ≠ 0) : L + 1 ≤ z.t :=
  (add_le_add (p.le_padBound d L) le_rfl).trans (panel_above h)

theorem exists_small_nu (p : Seam) {d : ℝ} (hd : 0 < d) (L : ℝ) :
    ∃ q : Seam, 0 ≤ q ∧ q - p ∈ nulls Seam ∧
      (∀ F, p.AtLevel F → q.AtLevel F) ∧ q.nu ≤ d ∧
      (∃ T : ℝ, ∀ z, q z ≠ 0 → T ≤ z.t ∧ L < |z.t|) := by
  let t := p.padBound d L
  refine ⟨p.panel (-t) 0 false, p.panel_nonneg _ _ _, p.panel_nulls _ _ _,
    fun _ hp => panel_atLevel hp _ _ _, ?_, -t + 1, fun z hz => ⟨panel_above hz, ?_⟩⟩
  · exact (p.padBound_mass d L hd le_rfl 0 false).2.2.1.trans (by linarith)
  · have h := panel_far hz
    rw [abs_neg, abs_of_nonneg (p.padBound_nonneg d L)] at h
    linarith [p.two_mul_le_padBound d L]

namespace WeakCtrl

variable {I : Type} {u : I → ℝ} {p : I → Seam} {d L : I → ℝ}

lemma padBound (hp : WeakCtrl u p) (hd : ExpLin u (fun i => (d i)⁻¹)) (hL : Lin u L) :
    Lin u (fun i => (p i).padBound (d i) (L i)) := by
  obtain ⟨F,hF⟩ := hp.level
  obtain ⟨k,M,_,b⟩ := padBound_le F
  have h := ((ExpLin.const u M).mul (hp.decay.norm k)).mul hd
  refine ((hL.const_mul 2).max ((Lin.const_mul 4 h).add (Lin.const u 1))).of_le' ?_
  intro i
  rw [abs_of_nonneg (padBound_nonneg ..)]
  exact b _ (hF i) _ _

lemma pad (hp : WeakCtrl u p) (hd : ExpLin u (fun i => (d i)⁻¹)) (hL : Lin u L) :
    Controlled u (fun i => (p i).pad (d i) (L i)) :=
  hp.panel (hp.padBound hd hL) (fun _ => 0) (fun _ => false)

end WeakCtrl
end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

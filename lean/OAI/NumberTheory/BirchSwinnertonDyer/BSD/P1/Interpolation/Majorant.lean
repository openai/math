module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Match
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.CoinLaw.Average
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

namespace Interpolation


@[expose] public section

/-- A majorant for use in positive interpolation. -/
structure Majorant (b : ℝ) (m : ℝ → ℕ) (q : Unit → ℝ → ℝ) : Prop where
  decay : HasDecay b q
  lower (x : ℝ) : Real.exp (-b * |x|) ≤ q () x
  vanish (y : ℝ) (hy : y ≠ 0) (k : ℕ) (hk : k < m y) : jet q y k () = 0

end

namespace Signs

open Real CoinLaw LogSparse

def posPart (m : ℝ → ℕ) (y : ℝ) := if 0 < y then m y else 0

abbrev Index (m : ℝ → ℕ) := (y : ℝ) × Fin (posPart m y)

variable {m : ℝ → ℕ} {D δ : ℝ}

def step (i : Index m) := (π/2)/i.1

def w (i : Index m) := 1 / W i.1 ^ 2

lemma w_pos (i : Index m) : 0 < w i := by unfold w; positivity

lemma bound_y (hg : ZeroGap m δ) (i : Index m) : δ ≤ i.1 := by
  have ht := i.2.isLt
  unfold posPart at ht
  split at ht
  · next hy => simpa [abs_of_pos hy] using hg.le i.1 (by omega) hy.ne'
  omega

def total (D : ℝ) := kernelC * D * log (W 0)

lemma total_pos (hD : 0 < D) : 0 < total D :=
  mul_pos (mul_pos kernelC_pos hD) (log_W_pos _)

lemma weight (hm : LogSparse m D) :
    Summable (w (m := m)) ∧ (∑' i : Index m, w i) ≤ total D := by
  have h : LogSparse (posPart m) D := hm.mono (fun y => by unfold posPart; split <;> simp)
  have hf (y : ℝ) : (∑' j, w (m := m) ⟨y,j⟩) = (posPart m y : ℝ) / W (0-y) ^ 2 := by
    simp [w,tsum_fintype,W,div_eq_mul_inv]
  have hs : Summable (w (m := m)) := by
    refine (summable_sigma_of_nonneg (fun i => (w_pos i).le)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [hf] using h.summable_kernel 0
  refine ⟨hs, ?_⟩
  rw [hs.tsum_sigma]
  simpa only [hf,total] using h.tsum_kernel 0

lemma countable_index (hm : LogSparse m D) : Countable (Index m) :=
  Set.countable_univ_iff.mp ((weight hm).1.countable_support.mono fun i _ => (w_pos i).ne')

def amp (δ : ℝ) := 3 * (π/2) * (1 + 1/δ)
def gain (x δ : ℝ) := 9 * (|x|/δ + x^2)

lemma amp_pos (hδ : 0 < δ) : 0 < amp δ := by unfold amp; positivity

lemma gain_nonneg (x : ℝ) (hδ : 0 < δ) : 0 ≤ gain x δ := by unfold gain; positivity

lemma cost (hδ : 0 < δ) {y : ℝ} (hy : δ ≤ y) (x : ℝ) :
    ((π/2)/y) * W y ≤ amp δ ∧
    log (cosh (x/y)) * W y ^ 2 ≤ gain x δ := by
  unfold amp gain
  have hy' := hδ.trans_le hy
  have hn := (W_pos y).le
  rcases le_total y 1 with hs|hs
  · have hw : W y ≤ 3 := by rw [W,abs_of_pos hy']; linarith
    constructor
    · calc
        _ ≤ (π/2)/δ * 3 := by gcongr
        _ = 3 * (π/2) * (1/δ) := by ring
        _ ≤ _ := by gcongr; linarith
    · have hl : log (cosh (x/y)) ≤ |x/y| := by
        refine (log_le_iff_le_exp (cosh_pos _)).mpr ?_
        rw [← cosh_abs,cosh_eq]
        linarith [exp_le_exp.mpr (neg_le_self (abs_nonneg (x/y)))]
      rw [abs_div,abs_of_pos hy'] at hl
      calc
        _ ≤ |x|/y * 3^2 := by gcongr
        _ ≤ |x|/δ * 3^2 := by gcongr
        _ ≤ _ := by linarith [sq_nonneg x]
  · have hw : W y ≤ 3*y := by rw [W,abs_of_pos hy']; linarith
    constructor
    · calc
        _ ≤ (π/2)/y * (3*y) := by gcongr
        _ = 3 * (π/2) * 1 := by field_simp
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · have hl := (log_le_iff_le_exp (cosh_pos _)).mpr (cosh_le_exp_half_sq (x/y))
      calc
        _ ≤ (x/y)^2 / 2 * (3*y)^2 := by gcongr
        _ = 9 * (x^2 / 2) := by field_simp; ring
        _ ≤ _ := by linarith [sq_nonneg x, show 0 ≤ |x|/δ by positivity]

lemma variance (hm : LogSparse m D) (hg : ZeroGap m δ) :
    Summable (fun i : Index m => step i ^ 2) ∧
    sigma (step (m := m)) ≤ amp δ * √(total D) := by
  obtain ⟨hs,hb⟩ := weight hm
  have hp := hg.pos
  have h (i : Index m) : step i ^ 2 ≤ amp δ ^ 2 * w i := by
    have hy := bound_y hg i
    have := hp.trans_le hy
    rw [w,mul_one_div, le_div_iff₀ (by positivity), ← mul_pow, step]
    exact pow_le_pow_left₀ (by positivity) (cost hp hy 0).1 _
  have ht := (hs.mul_left _).of_nonneg_of_le (fun i => sq_nonneg _) h
  refine ⟨ht, (sqrt_le_sqrt (ht.tsum_le_tsum h (hs.mul_left _))).trans ?_⟩
  rw [tsum_mul_left, sqrt_mul (sq_nonneg _), sqrt_sq (amp_pos hp).le]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) (amp_pos hp).le

def ceiling (D δ t : ℝ) := exp (gain (t*(π/2)) δ * total D)

lemma coshes (hm : LogSparse m D) (hg : ZeroGap m δ) (s : Finset (Index m)) (t : ℝ) :
    ∏ i ∈ s, cosh (t * step i) ≤ ceiling D δ t := by
  obtain ⟨hs,hb⟩ := weight hm
  let x := t * (π/2)
  have h (i : Index m) : log (cosh (t * step i)) ≤ gain x δ * w i := by
    rw [w,mul_one_div,le_div_iff₀ (by positivity),step, ← mul_div_assoc]
    exact (cost hg.pos (bound_y hg i) x).2
  rw [ceiling, ← log_le_iff_le_exp (Finset.prod_pos fun _ _ => cosh_pos _),
    log_prod (fun _ _ => (cosh_pos _).ne')]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum s (fun i _ => (w_pos i).le)).trans hb)
    (gain_nonneg _ hg.pos)

lemma hit (hsymm : ∀ y, m (-y) = m y) {y : ℝ} (hy : y ≠ 0) :
    ∃ (s : Finset (Index m)) (t : ℝ), s.card = m y ∧ (∀ i ∈ s, step i = t) ∧
      Complex.cosh (iy y * t) = 0 := by
  suffices aux : ∀ z, 0 < z →
      ∃ (s : Finset (Index m)) (t : ℝ), s.card = m z ∧ (∀ i ∈ s, step i = t) ∧
        Complex.cosh (iy z * t) = 0 by
    rcases lt_or_gt_of_ne hy with h|h
    · simpa only [hsymm,iy_neg,neg_mul,Complex.cosh_neg] using aux (-y) (neg_pos.mpr h)
    · exact aux y h
  intro z hz
  let e : Fin (posPart m z) ↪ Index m :=
    ⟨fun j => ⟨z,j⟩,fun _ _ h => by simpa using h⟩
  refine ⟨Finset.univ.map e,(π/2)/z,by simp [posPart,hz],fun i hi => ?_, ?_⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    rfl
  · have : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    rw [show iy z * (((π/2)/z : ℝ) : ℂ) = (π:ℂ)/2 * Complex.I by
        rw [iy]; push_cast; field_simp,
      Complex.cosh_mul_I, Complex.cos_pi_div_two]

lemma build {b : ℝ} (hb : 0 < b) (hm : LogSparse m D) (hg : ZeroGap m δ)
    (hsymm : ∀ y, m (-y) = m y) :
    ∃ q, Majorant b m q ∧ ∀ k,
      decayNorm b k q ≤ exp (b * (1 + amp δ * √(total D))) *
        (decayNorm b k (base b) * (2 * ceiling D δ b)) := by
  have := countable_index hm
  obtain ⟨hv,hσ⟩ := variance hm hg
  obtain ⟨Ω,m',μ,hμ,X,h⟩ := exists_coinLaw hv (coshes hm hg)
  obtain ⟨hdec,hbound⟩ := h.average_bound hb
  let σ := sigma (step (m := m))
  refine ⟨exp (b * (1+σ)) • average μ X b,
    ⟨hdec.const_smul _,fun x => ?_, ?_⟩, fun k => ?_⟩
  · have hlo := mul_le_mul_of_nonneg_left (h.average_lower hb x)
      (exp_pos (b * (1+σ))).le
    rw [mul_left_comm, ← exp_add, neg_mul b (1 + _), add_neg_cancel, exp_zero,mul_one] at hlo
    exact hlo
  · intro y hy k hk
    obtain ⟨s,t,hs,ht,hz⟩ := hit hsymm hy
    rw [jet_smul, h.average_jet hb ht hz (by rwa [hs]),mul_zero]
  · refine (hdec.norm_const_smul _ k).trans ?_
    rw [norm_of_nonneg (exp_nonneg _)]
    have hneg : ceiling D δ (-b) = ceiling D δ b := by simp [ceiling,gain]
    refine mul_le_mul (exp_le_exp.mpr ?_) ?_ (decayNorm_nonneg ..) (exp_pos _).le
    · gcongr
    · simpa only [hneg,two_mul] using hbound k

end Signs

open Real Signs CoinLaw

@[expose] public section

/-- Lemma "Positive majorant". -/
theorem exists_majorant {b D : ℝ} (hb : 0 < b) (hD : 0 < D) :
    ∃ H : ℝ, 0 < H ∧ ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ {m : ℝ → ℕ} {δ : ℝ}, LogSparse m D → ZeroGap m δ → (∀ y, m (-y) = m y) →
        ∃ q, Majorant b m q ∧ ∀ k, decayNorm b k q ≤ C k * exp (H/δ) := by
  let T := total D
  let x := b * (π/2)
  let c := 3 * (π/2) * √T
  have hT := total_pos hD
  have hx : 0 < x := by unfold x; positivity
  have hc : 0 < c := by unfold c T; positivity
  let H := b*c + 9*x*T
  let B := b*(1+c) + 9*x^2*T
  refine ⟨H,by unfold H T; positivity,
    fun k => 1 + decayNorm b k (base b) * 2 * exp B,fun k => ?_, ?_⟩
  · have := decayNorm_nonneg b k (base b)
    positivity
  intro m δ hm hg hsymm
  obtain ⟨q,hq,h⟩ := build hb hm hg hsymm
  have he : exp (b * (1 + amp δ * √T)) * ceiling D δ b = exp B * exp (H/δ) := by
    rw [ceiling, gain, abs_of_pos hx, ← exp_add, ← exp_add]
    congr 1
    unfold H B T c x amp
    ring
  refine ⟨q,hq, fun k => (h k).trans ?_⟩
  rw [← mul_assoc (decayNorm ..), mul_left_comm, he, ← mul_assoc (_ * 2)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

variable {J : Type*} {v : J → ℝ → ℂ} {m : ℝ → ℕ} {b : ℝ} {q : Unit → ℝ → ℝ}

/-- Add the majorant at an appropriate scale, uniformly across labels. -/
def majorize (N : ℝ) (q : Unit → ℝ → ℝ) (v : J → ℝ → ℂ) : J → ℝ → ℝ :=
  realPart v + N • (fun _ => q ())

theorem Majorant.majorize_spec (h : Majorant b m q) (hb : 0 < b) (hv : HasDecay b v)
    {N : ℝ} (hNv : decayNorm b 0 v ≤ N) :
    0 ≤ majorize N q v ∧
    HasDecay b (majorize N q v) ∧
    JetMatch m (majorize N q v) (realPart v) ∧
    ∀ k, decayNorm b k (majorize N q v) ≤ decayNorm b k v + N * decayNorm b k q := by
  have hN := (decayNorm_nonneg ..).trans hNv
  have hd := h.decay.reindex (fun _ : J => ())
  have hu := hd.const_smul N
  refine ⟨fun j x => ?_, hv.re.add hu, ?_, fun k => ?_⟩
  · have h₁ := ((Complex.abs_re_le_norm (v j x)).trans (hv.apply_le j x)).trans
      (mul_le_mul hNv (h.lower x) (exp_pos _).le hN)
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans h₁)
  · have hj : JetMatch m (fun _ : J => q ()) 0 := by
      intro y k hk
      constructor
      · intro hy j
        rw [jet_zero]
        exact h.vanish y hy k hk
      · intro i j
        rw [jet_zero, jet_zero]
        exact (sub_self (jet q y k ())).trans (sub_self _).symm
    have hj' := hj.smul N
    rw [smul_zero] at hj'
    simpa only [majorize, add_zero] using JetMatch.refl.add hj' hb hv.re hv.re hu .zero
  · refine (hv.re.norm_add hu k).trans ?_
    refine add_le_add (hv.norm_re k) ((hd.norm_const_smul _ k).trans ?_)
    rw [Real.norm_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left (h.decay.norm_reindex _ k) hN

end
end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

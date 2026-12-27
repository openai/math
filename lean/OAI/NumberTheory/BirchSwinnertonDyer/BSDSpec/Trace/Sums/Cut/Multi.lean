module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Cut.Detail
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

namespace Cut

open scoped ComplexConjugate
open WindowSum

/-- The Fourier budget for a window. -/
@[expose] public def Spectral (w : WindowSum) (Z β X W : ℝ) : Prop :=
  ∀ Y : ℝ, 1 ≤ Y → ∀ I, Zone Y I →
    Packs (I.indicator w.FT) (H Y β) (W * X^(-(1/2:ℝ)) * Y ^ (B Z))

/-! ### Kernel -/

def bump : ContDiffBump (0:ℝ) := ⟨1, 3/2, by norm_num, by norm_num⟩
def ρ (x : ℝ) := (bump x : ℂ) * (↑(2*π) : ℂ)⁻¹

lemma ρ_smooth : ContDiff ℝ ∞ ρ :=
  (Complex.ofRealCLM.contDiff.comp bump.contDiff).mul contDiff_const

lemma ρ_compact : HasCompactSupport ρ := by
  have h : HasCompactSupport (fun x => (bump x : ℂ)) :=
    bump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact h.mul_right

lemma ρ_bound (x : ℝ) : ‖ρ x‖ ≤ 1 := by
  unfold ρ
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg bump.nonneg, Complex.norm_of_nonneg (by positivity),
    ← div_eq_mul_inv, div_le_one (by positivity)]
  exact bump.le_one.trans (by linarith [two_le_pi])

lemma ρ_one {x : ℝ} (hx : |x| ≤ 1) : ρ x = (↑(2*π) : ℂ)⁻¹ := by
  unfold ρ; rw [bump.one_of_mem_closedBall, Complex.ofReal_one, one_mul]
  rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]

lemma ρ_zero {x : ℝ} (hx : 3/2 ≤ |x|) : ρ x = 0 := by
  unfold ρ; rw [bump.zero_of_le_dist, Complex.ofReal_zero, zero_mul]
  rwa [dist_zero_right, Real.norm_eq_abs]

def fee (u : ℝ) := ‖hat ρ u‖ * (|u| + 1)
def J := (∫ u, fee u) + 1

lemma kernel_int : Integrable (hat ρ) := hat_integrable ρ_smooth ρ_compact

lemma kernel_mass : (∫ u, hat ρ u) = 1 := by
  calc
    _ = hat (hat ρ) (-0) := by simp [hat,phase]
    _ = 1 := by
      rw [hat_hat ρ_smooth ρ_compact, ρ_one (by norm_num), mul_inv_cancel₀]
      exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma fee_int : Integrable fee := by
  have h : ContDiff ℝ ∞ (iteratedDeriv 1 ρ) := by
    rw [iteratedDeriv_one]; exact ContDiff.deriv' ρ_smooth
  have hi := hat_integrable h (iter_short ρ_smooth ρ_compact 1).compact
  have e : fee = fun u => ‖hat (iteratedDeriv 1 ρ) u‖ + ‖hat ρ u‖ := by
    funext u
    rw [hat_iteratedDeriv ρ_smooth ρ_compact, pow_one, norm_mul, norm_mul, Complex.norm_I,
       Complex.norm_real, Real.norm_eq_abs, fee]
    ring
  rw [e]; exact hi.norm.add kernel_int.norm

lemma fee_nn (u : ℝ) : 0 ≤ fee u := by unfold fee; positivity

lemma J_ge : 1 ≤ J := le_add_of_nonneg_left (integral_nonneg fee_nn)

variable {Y : ℝ}

lemma ρ_short (hy : 0 < Y) : Short (fun t => ρ (t/Y)) := by
  apply Short.of_cont (ρ_smooth.continuous.comp (by fun_prop))
  refine HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc (-(2*Y)) (2*Y)) from isCompact_Icc) (fun t ht => ?_)
  rw [mem_Icc, ← abs_le]
  by_contra! h
  refine ht (ρ_zero ?_)
  rw [abs_div, abs_of_pos hy, le_div_iff₀ hy]
  linarith

lemma kernel_dilate (hy : 0 < Y) (u : ℝ) :
    hat (fun t => ρ (t/Y)) (u/Y) = Y * hat ρ u := by
  have e (t) : phase t (u/Y) = phase (t/Y) u := by
    unfold phase; push_cast; congr 1; ring
  unfold hat
  simp_rw [e]
  rw [Measure.integral_comp_div (fun ξ => ρ ξ * phase ξ u), abs_of_pos hy, Complex.real_smul]

def back (f : ℝ → ℂ) (x : ℝ) := conj (hat (fun t => conj (f t)) x)

lemma back_eq (f : ℝ → ℂ) (x : ℝ) : back f x = ∫ t, f t * phase (-x) t := by
  unfold back hat
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [phase_comm (-x)]
  simp [phase,← Complex.exp_conj]

variable (w : WindowSum)

def specLow (Y : ℝ) (ξ : ℝ) := ρ (ξ/Y) * hat w.primitive ξ
def smooth (Y : ℝ) := back (specLow w Y)

lemma spec_short (hy : 0 < Y) : Short (specLow w Y) :=
  (ρ_short hy).mul w.hat_primitive_cont

lemma smooth_eq (hy : 0 < Y) (x : ℝ) :
    smooth w Y x = ∫ u, hat ρ u * w.primitive (x + u/Y) := by
  let g := fun t => w.primitive (t+x)
  have hg : Integrable g := w.primitive_int.comp_add_right x
  calc
    _ = ∫ ξ, ρ (ξ/Y) * hat g ξ := by
      unfold smooth
      rw [back_eq]
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp only [g,specLow]
      rw [hat_add_right]; ring
    _ = ∫ t, g t * hat (fun ξ => ρ (ξ/Y)) t := hat_flip (ρ_short hy).integrable hg
    _ = _ := by
      have hn : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      apply mul_left_cancel₀ hn
      have e := Measure.integral_comp_div (fun t => g t * hat (fun ξ => ρ (ξ/Y)) t) Y
      rw [abs_of_pos hy, Complex.real_smul] at e
      rw [← e, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      dsimp only [g]
      rw [kernel_dilate hy, add_comm _ x]
      ring

/-! ### Spatial estimates -/

variable {w} {W N : ℝ}

lemma kernel_product (hl : w.Limited N W) (Y x : ℝ) :
    Integrable (fun u => hat ρ u * w.primitive (x+u/Y)) := by
  apply (kernel_int.norm.mul_const (2*W)).mono
  · exact kernel_int.1.mul (w.meas_primitive.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards with u
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hl.primitive_bound _) (norm_nonneg _)).trans (le_abs_self _)

lemma error (hl : w.Limited N W) (hy : 0 < Y) (hY : Y ≤ N) (x : ℝ) :
    ‖w.primitive x - smooth w Y x‖ ≤ J * (4 * W/Y) := by
  have e : w.primitive x = ∫ u, hat ρ u * w.primitive x := by
    rw [integral_mul_const, kernel_mass, one_mul]
  rw [smooth_eq _ hy, e,
      ← integral_sub (kernel_int.mul_const _) (kernel_product hl _ _)]
  simp_rw [← mul_sub]
  apply (norm_integral_le_integral_norm _).trans
  have hW := hl.nonneg
  calc
    _ ≤ ∫ u, fee u * (4*W/Y) := by
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (fee_int.mul_const _) (.of_forall fun u => ?_)
      dsimp only
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (hl.modulus _ _) (norm_nonneg _)).trans
      rw [show x - (x + u/Y) = -(u/Y) by ring, abs_neg, abs_div, abs_of_pos hy]
      calc
        _ ≤ ‖hat ρ u‖ * (4*W * (|u|/Y + 1/Y)) := by gcongr
        _ = _ := by unfold fee; ring
    _ ≤ _ := by rw [integral_mul_const]; gcongr; exact le_add_of_nonneg_right zero_le_one

lemma smooth_total (hl : w.Limited N W) (hy : 0 < Y) :
    Total (smooth w Y) (J * (4*W)) := by
  intro k a b ha
  let g := fun u x => w.primitive (x+u/Y)
  let f := fun i u => hat ρ u * inc (g u) a b i
  have hi (i) : Integrable (f i) := by
    dsimp only [f,g,inc]
    simp_rw [mul_sub]
    exact (kernel_product hl _ _).sub (kernel_product hl _ _)
  have e (i) : inc (smooth w Y) a b i = ∫ u, f i u := by
    unfold inc
    rw [smooth_eq _ hy, smooth_eq _ hy,
        ← integral_sub (kernel_product hl _ _) (kernel_product hl _ _)]
    simp_rw [← mul_sub]; rfl
  have hW := hl.nonneg
  simp_rw [e]
  apply (Finset.sum_le_sum (fun i _ => norm_integral_le_integral_norm (f i))).trans
  rw [← integral_finsetSum _ (fun i _ => (hi i).norm)]
  calc
    _ ≤ ∫ u, fee u * (4*W) := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => (hi i).norm)) (fee_int.mul_const _)
      intro u
      dsimp only [f]
      simp_rw [norm_mul, ← Finset.mul_sum]
      exact mul_le_mul
        (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)))
        (hl.total _ _ _ (ha.add_right (u/Y)))
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (fee_nn _)
    _ ≤ _ := by rw [integral_mul_const]; gcongr; exact le_add_of_nonneg_right zero_le_one

/-! ### Multiscale pieces -/

variable {X Z β : ℝ} {f : ℝ → ℂ}

lemma pack_union {A B' h : ℝ} {s t : Set ℝ} (hf : Continuous f)
    (hs : IsCompact s) (ht : IsCompact t)
    (ha : Packs (s.indicator f) h A) (hb : Packs (t.indicator f) h B') :
    Packs ((s ∪ t).indicator f) h (A+B') := by
  let g := fun x => s.indicator f x + t.indicator f x
  have fs := Short.of_cont_indicator hf hs
  have ft := Short.of_cont_indicator hf ht
  have e (x) : ‖(s ∪ t).indicator f x‖ ≤ 1 * ‖g x‖ := by
    unfold g
    by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ t <;> simp [indicator,h1,h2,← two_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  simpa using (ha.add hb fs ft).of_mul (fs.add ft) zero_le_one e

def M := 2000 * J
lemma M_ge : 2000 ≤ M := by unfold M; linarith [J_ge]
lemma M_pos : 0 < M := by linarith [M_ge]

def Limits (w : WindowSum) (Z β X W : ℝ) : Prop :=
  Range Z β ∧ 1 ≤ X ∧ 0 < W ∧ Spectral w Z β X W ∧ ∃ N, X ≤ N ∧ w.Limited N W

lemma short_conj (hf : Short f) : Short (fun ξ => conj (f ξ)) :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.mem.aestronglyMeasurable)
    (C := 1) (fun ξ => by simp)

lemma piece (h : Limits w Z β X W) (hy : 1 ≤ Y)
    (hf : Short f)
    (hs : ∀ ξ ∈ Function.support f, |ξ| ≤ 2*Y ∧ (Y ≤ |ξ| ∨ Y = 1))
    (he : ∀ ξ, ‖f ξ‖ ≤ 20/Y * ‖w.FT ξ‖)
    (hc : ∀ x, ‖back f x‖ ≤ M*W/Y/2) :
    Strength Z β X (back f) (M*W) := by
  obtain ⟨hr,hX,hW,hb,-⟩ := h
  apply Strength.conjugate
    (detail hr hX hy (mul_pos M_pos hW) (short_conj hf)
      (fun ξ hξ => (hs ξ (fun hz => hξ (by change conj (f ξ) = 0; simp [hz]))).1)
      _ (fun x => by simpa [back] using hc x))
  let s := Icc Y (2*Y)
  let t := Icc (-2*Y) (-Y)
  let u := if Y = 1 then Icc (-1:ℝ) 1 else s
  have hz : Zone Y u := by unfold u; split; exact .inr (.inr ⟨by assumption,rfl⟩); exact .inl rfl
  have p := pack_union w.FT_cont (isCompact_Icc.union isCompact_Icc) hz.compact
    (pack_union w.FT_cont isCompact_Icc isCompact_Icc
      (hb Y hy s (.inl rfl)) (hb Y hy t (.inr (.inl rfl)))) (hb Y hy u hz)
  have e (ξ) : ‖conj (f ξ)‖ ≤ 20/Y * ‖(s ∪ t ∪ u).indicator w.FT ξ‖ := by
    rw [Complex.norm_conj]
    by_cases hξ : f ξ = 0
    · rw [hξ,norm_zero]; positivity
    have ha := hs ξ hξ
    rw [indicator_of_mem]
    · exact he ξ
    by_cases h' : Y ≤ |ξ|
    · rw [le_abs] at h'
      have hx' := abs_le.mp ha.1
      exact .inl (h'.imp (fun h => ⟨h,hx'.2⟩) (fun h => ⟨by linarith, by linarith⟩))
    have hu := ha.2.resolve_left h'
    right; unfold u; rw [_root_.ite_eq_left hu]
    exact abs_le.mp ((le_of_not_ge h').trans_eq hu)
  refine (p.of_mul (.of_cont_indicator w.FT_cont
    ((isCompact_Icc.union isCompact_Icc).union hz.compact)) (by positivity) e).mono ?_
  have k : Y ^ B Z / Y = Y ^ ((P Z - 1 - 2)/2) := by
    rw [show (P Z - 1 - 2)/2 = B Z - 1 by unfold B P; ring, rpow_sub_one (by positivity)]
  calc
    _ = 60 * W * term X Y (P Z - 1) := by unfold term; rw [← k]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [M_ge])
      (term_pos (by positivity) (by positivity) _).le

lemma spec_bound (w : WindowSum) (Y ξ : ℝ) :
    ‖specLow w Y ξ‖ ≤ ‖hat box ξ‖ * ‖w.FT ξ‖ := by
  rw [specLow,norm_mul,w.hat_primitive,norm_mul,mul_comm ‖w.FT ξ‖]
  exact mul_le_of_le_one_left (by positivity) (ρ_bound _)

lemma initial (h : Limits w Z β X W) :
    Strength Z β X (smooth w 1) (M*W) := by
  apply piece h le_rfl (spec_short _ zero_lt_one)
  · intro ξ hξ
    refine ⟨?_,.inr rfl⟩
    by_contra! hx
    apply hξ
    rw [specLow,div_one,ρ_zero (by linarith),zero_mul]
  · intro ξ
    apply (spec_bound ..).trans
    gcongr; linarith [box_bound ξ]
  · obtain ⟨_,hX,hW,_,N,hN,hl⟩ := h
    intro x
    change ‖smooth w 1 x‖ ≤ _
    apply (norm_le_norm_add_norm_sub' _ (w.primitive x)).trans
    have e := error hl zero_lt_one (hX.trans hN) x
    unfold M
    rw [norm_sub_rev]
    nlinarith [hl.primitive_bound x, J_ge]

lemma back_sub {g : ℝ → ℂ} (hf : Short f) (hg : Short g) :
    back (fun ξ => f ξ - g ξ) = fun x => back f x - back g x := by
  funext x
  unfold back
  simp_rw [map_sub,hat_sub (short_conj hf).integrable (short_conj hg).integrable, map_sub]

lemma step (h : Limits w Z β X W)
    (hy : 1 ≤ Y) {T : ℝ} (ht : Y ≤ T) (ht' : T ≤ 4/3 * Y) (hX : T ≤ X) :
    Strength Z β X (fun x => smooth w T x - smooth w Y x) (M*W) := by
  have hy0 : 0 < Y := by positivity
  have ht0 := hy0.trans_le ht
  let f := fun ξ => specLow w T ξ - specLow w Y ξ
  have sf := spec_short w ht0
  have sg := spec_short w hy0
  have e : back f = fun x => smooth w T x - smooth w Y x := back_sub sf sg
  have loc (ξ) (hξ : f ξ ≠ 0) : |ξ| ≤ 2*Y ∧ Y ≤ |ξ| := by
    constructor
    · by_contra! h
      apply hξ
      unfold f specLow
      rw [ρ_zero,ρ_zero]; simp
      · rw [abs_div,abs_of_pos hy0,le_div_iff₀ hy0]; linarith
      · rw [abs_div,abs_of_pos ht0,le_div_iff₀ ht0]; linarith
    · by_contra! h
      apply hξ
      unfold f specLow
      rw [ρ_one,ρ_one,sub_self]
      · rw [abs_div,abs_of_pos hy0,div_le_iff₀ hy0]; linarith
      · rw [abs_div,abs_of_pos ht0,div_le_iff₀ ht0]; linarith
  rw [← e]
  refine piece h hy (sf.sub sg)
    (fun ξ hξ => ⟨(loc ξ hξ).1,.inl (loc ξ hξ).2⟩) ?_ ?_
  · intro ξ
    by_cases hz : f ξ = 0
    · rw [hz,norm_zero]; positivity
    refine (norm_sub_le ..).trans ((add_le_add (spec_bound ..) (spec_bound ..)).trans ?_)
    rw [← add_mul]
    gcongr
    rw [le_div_iff₀ hy0]
    nlinarith [box_decay ξ, (loc ξ hz).2, norm_nonneg (hat box ξ)]
  · obtain ⟨_,_,hW,_,N,hN,hl⟩ := h
    intro x
    rw [e]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (w.primitive x) _).trans
    rw [norm_sub_rev]
    refine (add_le_add (error hl ht0 (hX.trans hN) x)
      (error hl hy0 (ht.trans (hX.trans hN)) x)).trans ?_
    have hn := J_ge
    calc
      _ ≤ J * (4*W/Y) + J * (4*W/Y) := by gcongr
      _ ≤ _ := by unfold M; field_simp; nlinarith

lemma smooth_meas (w : WindowSum) (hy : 0 < Y) : Measurable (smooth w Y) :=
  Complex.continuous_conj.measurable.comp
    (short_conj (spec_short w hy)).hat_contDiff.continuous.measurable

lemma last (h : Limits w Z β X W) :
    Strength Z β X (fun x => w.primitive x - smooth w X x) (M*W) := by
  obtain ⟨hr,hX,hW,_,N,hN,hl⟩ := h
  have hx : 0 < X := by positivity
  apply residue hr hX (mul_pos M_pos hW) (w.meas_primitive.sub (smooth_meas w hx))
  · intro x
    apply (error hl hx hN x).trans
    unfold M; field_simp; nlinarith [J_ge]
  · exact (hl.total.sub (smooth_total hl hx)).mono (by unfold M; nlinarith [J_ge])

lemma scales (h : Limits w Z β X W) (n : ℕ) :
    Strength Z β X (smooth w (min ((4/3:ℝ)^n) X)) (((n:ℝ)+1) * (M*W)) := by
  have hX := h.2.1
  induction n with
  | zero => simpa [hX] using initial h
  | succ n ih =>
    let A : ℝ := (4/3)^n
    have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
    have hm := step h (le_min hA hX)
      (T := min (4/3*A) X)
      (min_le_min (by linarith) le_rfl)
      (by rcases le_total A X with h|h
          · rw [min_eq_left h]; exact min_le_left ..
          · rw [min_eq_right h]; exact (min_le_right ..).trans (by linarith))
      (min_le_right ..)
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
    simpa [A] using ih.add hm h.1

/-- Combine all scales: spectral budget + local size give strength
and total variation bounds for the primitive. -/
public theorem multiscale :
    ∃ C > (0:ℝ), ∀ (w : WindowSum) (Z β X W N : ℝ),
      Range Z β → 2 ≤ X → 0 < W → Spectral w Z β X W →
      X ≤ N → w.Limited N W →
      Strength Z β X w.primitive (C * W * log X) ∧ Total w.primitive (C * W * log X) := by
  refine ⟨10*M,mul_pos (by norm_num) M_pos,?_⟩
  intro w Z β X W N hr hX hW hs hN hl
  have hx : 0 < X := by positivity
  have h : Limits w Z β X W := ⟨hr,by linarith,hW,hs,N,hN,hl⟩
  have hlog : 1/2 ≤ log X := le_trans (by norm_num : (1:ℝ)/2 ≤ 1-2⁻¹)
    ((one_sub_inv_le_log_of_pos (by norm_num)).trans (log_le_log (by norm_num) hX))
  let n := ⌈4*log X⌉₊
  have hn : 4*log X ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ)+2 ≤ 10*log X := by
    have : (n:ℝ) < 4*log X + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hb : X ≤ (4/3)^n := by
    apply (log_le_log_iff hx (by positivity)).mp
    rw [log_pow]
    have : 1/4 ≤ log (4/3) :=
      (one_sub_inv_le_log_of_pos (show 0 < (4:ℝ)/3 by norm_num)).trans' (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := M_ge
  constructor
  · have r := scales h n
    rw [min_eq_right hb] at r
    have b : Strength Z β X w.primitive (((n:ℝ)+2) * (M*W)) := by
      rw [show (n:ℝ)+2 = (n:ℝ)+1+1 by ring,add_mul,one_mul]
      simpa using r.add (last h) hr
    apply b.mono hx.le
    apply (mul_le_mul_of_nonneg_right hn' (by positivity)).trans
    exact le_of_eq (by ring)
  · apply hl.total.mono
    rw [mul_right_comm (10*M)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hW.le

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

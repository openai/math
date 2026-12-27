module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Window
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Complex (I)

def packet (f : ℝ → ℂ) (s : Set ℝ) (G : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t * ∫ ξ in s, G ξ * phase t ξ

variable {f G : ℝ → ℂ} {s : Set ℝ} {X Y : ℝ}

lemma packet_hat (hs : MeasurableSet s) :
    packet f s G = fun t => f t * hat (s.indicator G) t := by
  ext1 t
  rw [packet, hat, ← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases h : ξ ∈ s <;> simp [h, phase_comm]

lemma packet_support :
    Function.support (packet f s G) ⊆ Function.support f :=
  fun _ ht => left_ne_zero_of_mul ht

lemma packet_compact (hf : HasCompactSupport f) : HasCompactSupport (packet f s G) :=
  hf.mul_right

lemma packet_contDiff (hf : ContDiff ℝ ∞ f) (hs : IsCompact s) (hG : Continuous G) :
    ContDiff ℝ ∞ (packet f s G) := by
  rw [packet_hat hs.measurableSet]
  exact hf.mul (Short.of_cont_indicator hG hs).hat_contDiff

lemma L_packet (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (hX : 0 < X)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : IsCompact s) (hG : Continuous G) :
    L d r M X (packet f s G) = ∫ ξ in s, G ξ * F d r M X f ξ := by
  obtain ⟨w,h⟩ := exists_represents d r M hX hf hc
  rw [packet_hat hs.measurableSet, h.ft, h _, w.run_hat_set hs hG]

lemma deriv_packet (hf : Differentiable ℝ f) (hs : IsCompact s) (hG : Continuous G) :
    deriv (packet f s G) =
      (fun t => packet (deriv f) s G t + packet f s (fun ξ => G ξ * (-I * ξ)) t) := by
  have h := Short.of_cont_indicator hG hs
  have he : s.indicator (fun ξ => G ξ * (-I * ξ)) =
      (fun ξ => s.indicator G ξ * (-I * ξ)) := by
    ext1 ξ
    by_cases h : ξ ∈ s <;> simp [h]
  ext1 t
  simp_rw [packet_hat hs.measurableSet, he]
  exact ((hf t).hasDerivAt.mul (h.hasDerivAt_hat t)).deriv

lemma packet_l2 (hs : IsCompact s) (hG : Continuous G)
    {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) :
    l2 (packet f s G) ≤ 3 * C * l2 G (volume.restrict s) := by
  have h := Short.of_cont_indicator hG hs
  have hC := (norm_nonneg _).trans (hb 0)
  rw [packet_hat hs.measurableSet, ← l2_indicator hs.measurableSet, mul_comm 3, mul_assoc]
  exact le_trans (l2_le_mul hC h.hat_mem (.of_forall fun t => by
    rw [norm_mul]
    gcongr; exact hb t)) (mul_le_mul_of_nonneg_left h.hat_l2_le hC)

lemma packet_bound (hs : IsCompact s) (hG : Continuous G) (t : ℝ) :
    ‖packet f s G t‖ ≤ ‖f t‖ * (√(volume.real s) * l2 G (volume.restrict s)) := by
  rw [packet, norm_mul]
  gcongr
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_mul, norm_phase, mul_one]
  exact l2_l1 (continuous_mem2 hG hs) hs.measure_ne_top

private def Estimate (Y : ℝ) (g : ℝ → ℂ) (V : ℝ) : Prop :=
  l2 g ≤ V ∧ ∀ t, ‖g t‖ ≤ √Y * V

private lemma Estimate.mono {g : ℝ → ℂ} {V W : ℝ} (e : Estimate Y g V) (h : V ≤ W) :
    Estimate Y g W :=
  ⟨e.1.trans h, fun t => (e.2 t).trans (by gcongr)⟩

private lemma Estimate.add {g g' : ℝ → ℂ} {V W : ℝ}
    (e : Estimate Y g V) (e' : Estimate Y g' W)
    (hg : Short g) (hg' : Short g') : Estimate Y (fun t => g t + g' t) (V+W) := by
  refine ⟨(l2_triangle hg.mem hg'.mem).trans (add_le_add e.1 e'.1), fun t => ?_⟩
  rw [mul_add]
  exact (norm_add_le ..).trans (add_le_add (e.2 t) (e'.2 t))

private lemma packet_aux (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ Y : ℝ, 1 ≤ Y → ∀ s, Zone Y s →
    ∀ G, Continuous G → ∀ j ≤ k,
      Estimate Y (iteratedDeriv j (packet f s G)) (C * Y^j * l2 G (volume.restrict s)) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C,hC,hb⟩ := smooth_bound hf.continuous hc
    refine ⟨3*C, by positivity, fun Y hY s hs G hG j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero, pow_zero, mul_one]
    refine ⟨packet_l2 hs.compact hG hb, fun t => (packet_bound hs.compact hG t).trans ?_⟩
    have hn : 0 ≤ l2 G (volume.restrict s) := l2_nonneg
    have hv : √(volume.real s) ≤ 3 * √Y := by
      apply (sqrt_le_sqrt (hs.volume_le (by positivity))).trans
      rw [sqrt_mul (by norm_num)]
      gcongr
      exact sqrt_le_iff.mpr (by norm_num)
    calc
      _ ≤ C * ((3*√Y) * l2 G (volume.restrict s)) := by gcongr; exact hb t
      _ = _ := by ring
  | succ k ih =>
    obtain ⟨hd,hf'⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨C,hC,h⟩ := ih hf hc
    obtain ⟨D,hD,hd'⟩ := ih hf' hc.deriv
    refine ⟨D+2*C, by positivity, fun Y hY s hs G hG j hj => ?_⟩
    have hn : 0 ≤ l2 G (volume.restrict s) := l2_nonneg
    cases j with
    | zero => exact (h Y hY s hs G hG 0 (by omega)).mono (by gcongr; linarith)
    | succ j =>
      let G' := fun ξ => G ξ * (-I * ξ)
      have hG' : Continuous G' := by unfold G'; fun_prop
      have p := packet_contDiff hf' hs.compact hG
      have q := packet_contDiff hf hs.compact hG'
      have hj' : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have he : iteratedDeriv (j+1) (packet f s G) =
          (fun t => iteratedDeriv j (packet (deriv f) s G) t +
            iteratedDeriv j (packet f s G') t) := by
        rw [iteratedDeriv_succ', deriv_packet hd hs.compact hG]
        exact funext fun _ => iteratedDeriv_add
          (p.of_le hj').contDiffAt (q.of_le hj').contDiffAt
      have le : l2 G' (volume.restrict s) ≤ (2*Y) * l2 G (volume.restrict s) := by
        apply l2_le_mul (by positivity) (continuous_mem2 hG hs.compact)
        filter_upwards [ae_restrict_mem hs.meas] with x hx
        simp [G']
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hs.abs_le hx) (norm_nonneg _)
      rw [he]
      apply ((hd' Y hY s hs G hG j (by omega)).add (h Y hY s hs G' hG' j (by omega))
        (iter_short p (packet_compact hc.deriv) j)
        (iter_short q (packet_compact hc) j)).mono
      calc
        _ ≤ D * Y^(j+1) * l2 G (volume.restrict s) +
          C * Y^j * ((2*Y)*l2 G (volume.restrict s)) := by gcongr; omega
        _ = _ := by ring

lemma packet_bounds (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ Y : ℝ, 1 ≤ Y → ∀ s, Zone Y s →
    ∀ G, Continuous G → ∀ j ≤ k,
      l2 (iteratedDeriv j (packet f s G)) ≤ C * Y^j * l2 G (volume.restrict s) ∧
      ∀ t, ‖iteratedDeriv j (packet f s G) t‖ ≤
        √Y * (C * Y^j * l2 G (volume.restrict s)) :=
  packet_aux hf hc k

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

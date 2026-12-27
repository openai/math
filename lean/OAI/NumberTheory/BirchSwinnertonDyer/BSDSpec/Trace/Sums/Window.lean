module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sampling

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

variable {d : ℕ → ℂ} {f : ℝ → ℂ} {X α r Y : ℝ} {M : ℂ} {s : Set ℝ}

def WindowSum.Represents (w : WindowSum) (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ ψ, L d r M X (fun t => f t * ψ t) = w.run ψ

lemma WindowSum.Represents.ft {w : WindowSum} (h : w.Represents d r M X f) :
    F d r M X f = w.FT := funext fun _ => h _

private def profile (f : ℝ → ℂ) (r : ℝ) (M : ℂ) (t : ℝ) : ℂ :=
  M * ↑(Real.exp (r*t)) * f t

private lemma profile_cont (hf : Continuous f) : Continuous (profile f r M) := by
  unfold profile; fun_prop

private lemma profile_supp (hf : HasCompactSupport f) : HasCompactSupport (profile f r M) :=
  hf.mul_left

private def window (d : ℕ → ℂ) (r : ℝ) (M : ℂ)
    (hX : 0 < X) (hf : Continuous f) (hs : HasCompactSupport f) : WindowSum where
  u := (finite_points hX hs).toFinset
  t n := logAt X n
  a n := (weight n : ℂ) * d n * f (logAt X n)
  density t := profile f r M t * ↑(X^r)
  short := (Short.of_cont (profile_cont hf) (profile_supp hs)).mul
    (g := fun _ => ↑(X^r)) continuous_const

private lemma represents (hX : 0 < X) (hf : Continuous f) (hs : HasCompactSupport f) :
    (window d r M hX hf hs).Represents d r M X f := by
  intro ψ
  unfold L WindowSum.run
  rw [test_sum d hX hs, ← integral_const_mul]
  · congr 1
    · simp only [window, mul_assoc]
      rw [← Finset.sum_attach]
      rfl
    · apply integral_congr_ae
      filter_upwards with t
      simp only [window, profile]
      ring
  · exact fun t ht => subset_tsupport f (left_ne_zero_of_mul ht)

lemma exists_represents (d : ℕ → ℂ) (r : ℝ) (M : ℂ)
    (hX : 0 < X) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ w : WindowSum, w.Represents d r M X f :=
  ⟨_, represents hX hf hs⟩

lemma F_continuous (d : ℕ → ℂ) (r : ℝ) (M : ℂ)
    (hX : 0 < X) (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (F d r M X f) := by
  obtain ⟨w, hw⟩ := exists_represents d r M hX hf hs
  rw [hw.ft]
  exact w.FT_cont

lemma smooth_bound (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C > 0, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,h⟩ := hf.bounded_above_of_compact_support hs
  exact ⟨max C 1, by positivity, fun x => (h x).trans (le_max_left ..)⟩

private lemma points_apart (hs : IsCompact s) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ X : ℝ, ∀ hX : 0 < X,
      ((finite_points hX hs).toFinset.card : ℝ) ≤ R*X ∧
      Apart (fun n : (finite_points hX hs).toFinset => logAt X n)
        (fun n => logAt X n + 1/(R*X)) := by
  obtain ⟨C,hC,h⟩ := points_size hs
  obtain ⟨D,hD,h'⟩ := card_points hs
  let R := C+D
  have hR : 1 ≤ R := by unfold R; linarith
  refine ⟨R, hR, fun X hX => ⟨?_, fun n => le_add_of_nonneg_right (by positivity), ?_⟩⟩
  · rw [← ncard_eq_toFinset_card _ (finite_points hX hs)]
    exact (h' X hX).trans (by gcongr; unfold R; linarith)
  · let u := (finite_points hX hs).toFinset
    have mem (n : u) : (n:ℕ) ∈ points X s := (finite_points hX hs).mem_toFinset.mp n.2
    have ne (n m : u) (hnm : n < m) : logAt X n + 1/(R*X) ≤ logAt X m := by
      have hn := (mem n).1
      have hm := (mem m).1
      have le : (n.val:ℝ)+1 ≤ m.val := by
        exact_mod_cast (show n.val+1 ≤ m.val from hnm)
      rw [← le_sub_iff_add_le', logAt, logAt, ← log_div (by positivity) (by positivity),
        div_div_div_cancel_right₀ hX.ne']
      calc
        _ ≤ 1 / (m.val:ℝ) := by
          gcongr; exact (h X hX _ (mem m)).trans (by gcongr; unfold R; linarith)
        _ ≤ 1 - ((m.val:ℝ)/n.val)⁻¹ := by rw [inv_div]; field_simp; linarith
        _ ≤ _ := one_sub_inv_le_log_of_pos (by positivity)
    intro n m hnm
    refine disjoint_left.mpr ?_
    rintro x ⟨hn,hn'⟩ ⟨hm,hm'⟩
    rcases lt_or_gt_of_ne hnm with hnm | hnm
    · exact not_lt_of_ge (hn'.trans (ne _ _ hnm)) hm
    · exact not_lt_of_ge (hm'.trans (ne _ _ hnm)) hn

lemma window_log (A : ℝ) (M : ℂ) (hr : r ≤ α) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C > (0 : ℝ), ∀ d, GrowthAt d α A → ∀ X : ℝ, 2 ≤ X →
      ∃ (w : WindowSum) (N : ℝ), X ≤ N ∧ w.Represents d r M X f ∧
        w.Limited N (C * X^α * log X) := by
  obtain ⟨R,hR,h⟩ := points_apart hs
  obtain ⟨D,hD,hd⟩ := atom_local α A hs
  obtain ⟨E,hE,he⟩ := smooth_bound hf hs
  let g := profile f r M
  obtain ⟨F,hF,hb⟩ := smooth_bound (f := g) (profile_cont hf) (profile_supp hs)
  let U := max F (∫ t, ‖g t‖)
  have hU : 0 < U := hF.trans_le (le_max_left ..)
  have hL : 0 < log 2 := log_pos (by norm_num)
  let C := max (D*E*R) (U/log 2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun d hg X hX => ?_⟩
  have hX' : 0 < X := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hLX := log_nonneg hX1
  let w := window d r M hX' hf hs
  have heq (t : ℝ) : ‖w.density t‖ = ‖g t‖ * X^r := by
    change ‖g t * ↑(X^r)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have pay : U * X^r ≤ C * X^α * log X :=
    calc
      _ = U / log 2 * X^r * log 2 := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right ..
  refine ⟨w, R*X, le_mul_of_one_le_left hX'.le hR, represents hX' hf hs,
    by positivity, by positivity, (h X hX').1, (h X hX').2, ?_, ?_, ?_⟩
  · intro i
    let n : ℕ := i
    have hm : n ∈ points X (tsupport f) := (finite_points hX' hs).mem_toFinset.mp i.2
    change ‖(weight n : ℂ) * d n * f (logAt X n)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg hm.1)]
    calc
      _ ≤ (D * X^α * log X / X) * E :=
        mul_le_mul (hd X hX n hm _ (hg n hm.1)) (he _) (norm_nonneg _) (by positivity)
      _ = D*E*R * X^α * log X / (R*X) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left ..
  · intro x
    rw [heq]
    exact le_trans (mul_le_mul_of_nonneg_right ((hb x).trans (le_max_left ..))
      (by positivity)) pay
  · simp_rw [heq]
    rw [integral_mul_const]
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) pay

lemma F_l2_log (A : ℝ) (M : ℂ) (hr : r ≤ α) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C > (0 : ℝ), ∀ d, GrowthAt d α A → ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y →
      ∀ s, Zone Y s →
        l2 (F d r M X f) (volume.restrict s) ≤ C * X^α * log X * √(1+Y/X) := by
  obtain ⟨C,hC,h⟩ := window_log A M hr hf hs
  refine ⟨20*C, by positivity, fun d hd X hX Y hY s hs => ?_⟩
  obtain ⟨w, N, hN, hw, hl⟩ := h d hd X hX
  rw [hw.ft]
  apply (hl.zone (by positivity) hs).trans
  rw [← mul_assoc, ← mul_assoc]
  have : 0 ≤ log X := log_nonneg (by linarith)
  gcongr

lemma F_l2 (A : ℝ) (M : ℂ) (hr : r ≤ α) (hf : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ d, GrowthAt d α A → ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y →
      ∀ s, Zone Y s →
        l2 (F d r M X f) (volume.restrict s) ≤ C * X^(α+ε) * √(1+Y/X) := by
  obtain ⟨C,hC,h⟩ := F_l2_log A M hr hf hs
  refine ⟨C/ε, by positivity, fun d hd X hX Y hY s hs => ?_⟩
  apply (h d hd X hX Y hY s hs).trans
  gcongr 1
  exact absorb_log (by positivity) hC.le hε

lemma high_scale (C α : ℝ) (hC : 0 ≤ C) (hX : 0 < X) (hY : X ≤ Y) :
    C * X^α * √(1+Y/X) ≤ 2*C * X^(α-1/2) * √Y := by
  calc
    _ ≤ C * X^α * (2 * √(Y/X)) := by
      gcongr 1
      apply sqrt_le_iff.mpr
      have hy := (one_le_div hX).mpr hY
      rw [mul_pow, sq_sqrt (by linarith : 0 ≤ Y/X)]
      constructor
      · positivity
      · linarith
    _ = _ := by rw [rpow_sub hX, ← sqrt_eq_rpow, sqrt_div' _ hX.le]; ring

lemma F_l2_high (A : ℝ) (M : ℂ) (hr : r ≤ α) (hf : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ d, GrowthAt d α A → ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, X ≤ Y →
      ∀ s, Zone Y s →
        l2 (F d r M X f) (volume.restrict s) ≤ C * X^(α-1/2+ε) * √Y := by
  obtain ⟨C,hC,h⟩ := F_l2 A M hr hf hs hε
  refine ⟨2*C, by positivity, fun d hd X hX Y hY s hs => ?_⟩
  apply (h d hd X hX Y (by linarith) s hs).trans
  rw [show α-1/2+ε = α+ε-1/2 by ring]
  exact high_scale _ _ hC.le (by positivity) hY

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

module

public import OAI.NumberTheory.Beal.Cyclic.LocalNearest
public import OAI.NumberTheory.Beal.Cyclic.LocalWitness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

/-- Square of the content has good jet bounds even at a square long
flag at `p = 2`. -/
structure Content (M : PadicAlgCl p) (r δ : ℝ) : Prop where
  jet : JExact M r (2*r - δ - 1)
  sq : JExact (M^2) (2*r) (2*r - 1)

theorem Content.of_loss {M : PadicAlgCl p} {r δ : ℝ}
    (h : JExact M r (r - 1)) (hr : r ≤ δ) : Content M r δ := by
  refine ⟨h.mono (by linarith), ?_⟩
  exact_mod_cast h.pow_loss 2

theorem Content.rotate {M w : PadicAlgCl p} {r δ : ℝ}
    (h : Content M r δ) (hw : JExact w 0 (0 - 1)) (hr : r ≤ δ) :
    Content (w*M) r δ := by
  constructor
  · have hm := hw.mul h.jet
    rw [zero_add] at hm
    exact hm.mono (le_min (by linarith) (by linarith))
  · rw [mul_pow]
    simpa only [mul_zero, zero_add] using (hw.pow_loss 2).mul_loss h.sq

structure TargetRow (s : Shape) (w x : PadicAlgCl p) (b : Bool)
    (F : Flag) (M : PadicAlgCl p) : Prop where
  pow : x ^ s.n = ε b
  penalty : s.penalty F = s.weightLog b
  left : 1 - x = M * F.α 0
  right : w + s.vel w * x = M * F.α 1
  content : Content M (s.vf p b) (s.vd p)

def HasTarget (s : Shape) (w x : PadicAlgCl p) (b : Bool) : Prop :=
  ∃ F M, s.TargetRow w x b F M

variable {s : Shape} {w x : PadicAlgCl p} {b : Bool}

theorem HasTarget.step (h : s.HasTarget w x b) (hw : s.Root w) :
    s.HasTarget w (x * w^2) b := by
  obtain ⟨F, M, h⟩ := h
  let F' := bare (F.mat * !![-(s.e : ℤ), 1; -1, 0]) (by rw [Matrix.det_mul, F.det]; simp [Matrix.det_fin_two])
  have ha : F'.α 0 = F.α 0 * -s.e - F.α 1 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hb : F'.α 1 = F.α 0 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨F', w*M, ?_, ?_, ?_, ?_, h.content.rotate hw.loss (s.vf_le p b)⟩
  · rw [mul_pow, h.pow, hw.rotate_pow, mul_one]
  · rw [← h.penalty]
    simp only [penalty, ha, hb]
    push_cast
    ring_nf
  · rw [ha]
    push_cast
    have hr := h.right
    unfold vel at hr
    unfold Root at hw
    linear_combination hw - w * (s.e : PadicAlgCl p) * h.left - w * hr
  · rw [hb]
    unfold vel
    unfold Root at hw
    linear_combination w * h.left + x*w * hw

theorem HasTarget.rotate (h : s.HasTarget w x b) (hw : s.Root w) (i : ℕ) :
    s.HasTarget w (x * (w^2)^i) b := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step hw

private theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]

private theorem short (hw : s.Root w) : s.HasTarget w 1 true := by
  refine ⟨bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two]), s.det w,
    by rw [one_pow]; rfl, ?_, ?_, ?_, Content.of_loss hw.jet_det le_rfl⟩
  · cases s <;> norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    · rw [log_sqrt (by norm_num), log_four_eq]
      ring
    · rw [log_div (by norm_num) (by norm_num), log_four_eq, log_sqrt (by norm_num)]
      ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, det]

private theorem long_hex (w : PadicAlgCl p) : hex.HasTarget w (-1) false := by
  refine ⟨bare !![2, -1; 1, 0] (by simp [Matrix.det_fin_two]), 1,
    by norm_num [n, ε], ?_, ?_, ?_,
    Content.of_loss (JExact.one.mono (by show (0:ℝ) - 1 ≤ 0; norm_num)) (hex.vd_nonneg p)⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num), log_four_eq,
      log_sqrt (by norm_num)]
    ring
  · norm_num [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]

private theorem long_square (hw : square.Root w) : square.HasTarget w w false := by
  have hh := hw
  simp [Root, e] at hh
  refine ⟨bare !![1, -1; 0, 1] (by simp [Matrix.det_fin_two]), 1 - w,
    by simp [n, ε]; linear_combination hh, ?_, ?_, ?_, ?_⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [log_sqrt (by norm_num), log_four_eq]
    ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]
    linear_combination hh
  · have hs : JExact ((1-w)^2) (square.vd p) (square.vd p - 1) := by
      have hi : (1-w)^2 = -(square.det w) := by
        simp [det, vel, e]; linear_combination hh
      rw [hi]
      exact hw.jet_det.neg
    change Content _ (square.vd p / 2) _
    constructor
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_self]
      apply (((JExact.one.mono (by norm_num)).bound).sub hw.loss.bound).exact
      simpa using hs.val.of_pow (by decide)
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hs

theorem exists_target (hw : s.Root w) (b : Bool) : ∃ x, s.HasTarget w x b := by
  cases b
  · cases s
    · exact ⟨_, long_square hw⟩
    · exact ⟨_, long_hex w⟩
  · exact ⟨_, short hw⟩

theorem exists_near_target {z : PadicAlgCl p} (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ x F M, s.TargetRow w x b F M ∧
      JBound (z - x) (m - s.wild p) (m - s.wild p - 1) := by
  obtain ⟨x, hx⟩ := exists_target hw b
  have hp : x ^ s.n = ε b := by obtain ⟨_, _, ht⟩ := hx; exact ht.pow
  obtain ⟨i, hi⟩ := nearest hw hp hz hm
  obtain ⟨F, M, ht⟩ := hx.rotate hw i
  exact ⟨_, F, M, ht, hi⟩

theorem weightLog_nonneg (s : Shape) (b : Bool) : 0 ≤ s.weightLog b := by
  cases s <;> cases b <;> simp only [weightLog] <;>
    first | exact le_rfl | exact div_nonneg (log_nonneg (by norm_num)) (by norm_num)

end OAI.NumberTheory.Beal.Cyclic.Shape

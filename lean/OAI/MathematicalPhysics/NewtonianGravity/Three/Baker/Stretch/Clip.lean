module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch.Selector
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Complex estimates on the majority selector and an analytic clip

The reversible gap stretcher will use a saturated kick. We choose
a piecewise-quadratic potential rounded off using this same
majority selector. We need

* super-accuracy when separated: for the selector, outside a band
  of width about 2⁻ˢ (will be inverse polynomial); for the resulting
  kick, outside fixed small bands about the two edges,
* boundedness of the `w · S'(w)` term (with `S` the selector)
  even inside the band,
* acceptance of some small imaginary parts.

Here we give elementary pointwise estimates. In particular we
track elasticity `z f'(z)` through the majority iteration: on the
positive unit interval it is bounded by the value, which we can
generalize to allow small complex errors.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

open NC

def maj (v : ℂ) : ℂ := v * (3 - v ^ (2 : ℕ)) / 2
def majD (v : ℂ) : ℂ := 3 / 2 * (1 - v ^ (2 : ℕ))

def vote : ℕ → ℂ → ℂ
  | 0, z => z
  | i + 1, z => maj (vote i z)

def sens : ℕ → ℂ → ℂ
  | 0, _ => 1
  | i + 1, z => majD (vote i z) * sens i z

def elastic (i : ℕ) (z : ℂ) : ℂ := z * sens i z

theorem elastic_succ (i : ℕ) (z : ℂ) :
    elastic (i + 1) z = majD (vote i z) * elastic i z := by
  rw [elastic, sens, elastic, mul_left_comm]

def turns (s : ℕ) : ℕ := 5 * s + s + 1

def gain (s : ℕ) : ℝ := 100 ^ turns s

def err (s : ℕ) : ℝ := (1 / 2) ^ (2 ^ s : ℕ)

def sel (s : ℕ) (z : ℂ) : ℂ := (1 + vote (turns s) z) / 2

theorem one_le_gain (s : ℕ) : 1 ≤ gain s :=
  one_le_pow₀ (by est)

theorem err_pos (s : ℕ) : 0 < err s :=
  pow_pos (by est) _

theorem err_succ (s : ℕ) : err (s + 1) = err s ^ (2 : ℕ) := by
  rw [err, pow_succ, pow_mul, err]

theorem vote_neg (i : ℕ) (z : ℂ) : vote i (-z) = -vote i z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [vote, vote, ih, maj, maj, neg_sq, neg_mul, neg_div]

theorem sens_neg (i : ℕ) (z : ℂ) : sens i (-z) = sens i z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sens, sens, vote_neg, majD, majD, neg_sq, ih]

theorem elastic_neg (i : ℕ) (z : ℂ) : elastic i (-z) = -elastic i z := by
  rw [elastic, sens_neg, neg_mul, elastic]

/-! ## Connection to affine germs -/

theorem majority_apply (f : Germ) (u : ℂ) :
    majority f u = (maj (f u).1, majD (f u).1 * (f u).2) := by
  simp only [majority, sc, pr, cn, Pi.add_apply, Pi.neg_apply, Prod.fst_add,
    Prod.snd_add, Prod.fst_neg, Prod.snd_neg, maj, majD]
  congr 1 <;> ring

theorem round_apply (l : Aff) (u z : ℂ) (hz : cx l.1 * u + cx l.2 = z) (i : ℕ) :
    round l i u = (vote i z, sens i z * cx l.1) := by
  induction i with
  | zero => rw [round, affine_apply, hz, vote, sens, one_mul]
  | succ i ih => rw [round, majority_apply, ih, vote, sens, mul_assoc]

theorem selector_apply (l : Aff) (u z : ℂ) (hz : cx l.1 * u + cx l.2 = z) (s : ℕ) :
    selector l (turns s) u = (sel s z, sens (turns s) z * cx l.1 / 2) := by
  simp only [selector, sc, sel, Pi.add_apply, cn, round_apply l u z hz, Prod.fst_add,
    Prod.snd_add, zero_add, one_div_mul_eq_div]

/-- Factor when differentiating a selected square. -/
def adjustment (s : ℕ) (z : ℂ) : ℂ := sel s z + elastic (turns s) z / 4

theorem edge_slope (l : Aff) (u z : ℂ) (hz : cx l.1 * u + cx l.2 = z)
    (s : ℕ) (t : RawQ) :
    (edge l (turns s) t u).2 = 2 * cx t * cx l.1 * z * adjustment s z := by
  simp only [edge, sc, pr, affine_apply, selector_apply l u z hz, hz, adjustment, elastic]
  ring

/-! ## Invariant for majority -/

open Complex

structure Admits (s : ℕ) (z : ℂ) : Prop where
  norm : ‖z‖ ≤ 1
  im : gain s * |z.im| ≤ 1 / 100

variable {s : ℕ} {z : ℂ}

theorem Admits.neg (h : Admits s z) : Admits s (-z) where
  norm := by rw [norm_neg]; exact h.norm
  im := by rw [neg_im, abs_neg]; exact h.im

private theorem maj_re (v : ℂ) :
    (maj v).re = v.re * ((3 - v.re ^ (2 : ℕ)) / 2 + 3 / 2 * v.im ^ (2 : ℕ)) := by
  simp only [maj, div_ofNat_re, sq, mul_re, mul_im, sub_re, sub_im, re_ofNat, im_ofNat]
  est

private structure Cone (v e : ℂ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ v.re
  small : v.re ≤ 1 + δ
  thin : |v.im| ≤ δ
  e_small : |e.re| ≤ v.re + δ
  e_thin : |e.im| ≤ δ

private theorem Cone.step {v e : ℂ} {δ : ℝ} (h : Cone v e δ) (hδ : δ ≤ 1 / 100) :
    Cone (maj v) (majD v * e) (100 * δ) := by
  rcases h with ⟨h₀, h₁, h₂, h₃, h₄⟩
  have hr : |(majD v).re| ≤ (3 - v.re ^ (2 : ℕ)) / 2 + 3 / 2 * v.im ^ (2 : ℕ) := by
    simp only [majD, sq, mul_re, mul_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im,
      re_ofNat, im_ofNat, one_re, one_im]
    est [h₀, h₁, hδ]
  have hr' : (3 - v.re ^ (2 : ℕ)) / 2 + 3 / 2 * v.im ^ (2 : ℕ) ≤ 2 := by est [h₂, hδ]
  have hpos : 0 ≤ δ := (abs_nonneg _).trans h₂
  have hi : |(majD v).im| ≤ 4 * δ := by
    simp only [majD, sq, mul_re, mul_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im,
      re_ofNat, im_ofNat, one_re, one_im]
    est [h₀, h₁, h₂, hδ]
  constructor
  · rw [maj_re]
    est [hr, h₀]
  · rw [maj_re]
    have : v.re * ((3 - v.re ^ (2 : ℕ)) / 2) ≤ 1 := by
      est [h₀, sq_nonneg (v.re - 1)]
    have hs : v.im ^ (2 : ℕ) ≤ δ := by est [h₂, hδ]
    rw [mul_add]
    refine add_le_add this ?_
    est [hs, h₀, h₁, hδ]
  · have hid : (maj v).im = v.im * ((3 - 3 * v.re ^ (2 : ℕ) + v.im ^ (2 : ℕ)) / 2) := by
      simp only [maj, sq, mul_re, mul_im, sub_re, sub_im, div_ofNat_im, re_ofNat, im_ofNat]
      est
    rw [hid, abs_mul, mul_comm]
    exact mul_le_mul (by est [h₀, h₁, h₂, hδ]) h₂ (abs_nonneg _) (by est)
  · rw [mul_re, maj_re]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    refine (add_le_add
      (mul_le_mul_of_nonneg hr h₃ (abs_nonneg _) (add_nonneg h₀ hpos))
      (mul_le_mul_of_nonneg hi h₄ (abs_nonneg _) hpos)).trans ?_
    est [hpos, hδ, hr']
  · rw [mul_im]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    refine (add_le_add
      (mul_le_mul (hr.trans hr') h₄ (abs_nonneg _) (by est))
      (mul_le_mul hi h₃ (abs_nonneg _) (by est [hpos]))).trans ?_
    est [hpos, h₁, hδ]

private theorem Admits.cone (h : Admits s z) (hz : 0 ≤ z.re)
    {i : ℕ} (hi : i ≤ turns s) :
    Cone (vote i z) (elastic i z) (gain s * |z.im|) := by
  have cmp {i : ℕ} (hi : i ≤ turns s) : 100 ^ i * |z.im| ≤ gain s * |z.im| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by est) hi) (abs_nonneg _)
  suffices hc : Cone (vote i z) (elastic i z) (100 ^ i * |z.im|) from
    ⟨hc.nonneg, hc.small.trans (by est [cmp hi]), hc.thin.trans (cmp hi),
      hc.e_small.trans (by est [cmp hi]), hc.e_thin.trans (cmp hi)⟩
  induction i with
  | zero =>
    rw [vote, elastic, sens, mul_one, pow_zero, one_mul]
    exact ⟨hz, (re_le_norm z).trans (by est [h.norm]), le_rfl, by est [hz], le_rfl⟩
  | succ i ih =>
    rw [vote, elastic_succ, pow_succ', mul_assoc]
    exact (ih (Nat.le_of_succ_le hi)).step ((cmp (Nat.le_of_succ_le hi)).trans h.im)

theorem Admits.bounds (h : Admits s z) {i : ℕ} (hi : i ≤ turns s) :
    ‖vote i z‖ ≤ 2 ∧ ‖elastic i z‖ ≤ 2 ∧
      |(vote i z).im| ≤ gain s * |z.im| ∧ |(elastic i z).im| ≤ gain s * |z.im| := by
  wlog hz : 0 ≤ z.re generalizing z
  · simpa [vote_neg, elastic_neg] using this h.neg (by rw [neg_re]; est [hz])
  have hv := h.cone hz hi
  refine ⟨(norm_le_abs_re_add_abs_im _).trans ?_, (norm_le_abs_re_add_abs_im _).trans ?_,
    hv.thin, hv.e_thin⟩
  · rw [abs_of_nonneg hv.nonneg]; est [h.im, hv.small, hv.thin]
  · est [h.im, hv.small, hv.e_small, hv.e_thin]

theorem Admits.adjustment (h : Admits s z) :
    ‖adjustment s z‖ ≤ 2 ∧ |(adjustment s z).im| ≤ gain s * |z.im| := by
  obtain ⟨hv, he, hv', he'⟩ := h.bounds le_rfl
  unfold Stretch.adjustment sel
  constructor
  · apply (norm_add_le _ _).trans
    simp only [norm_div, norm_ofNat]
    est [hv, he, norm_one (α := ℂ)]
  · rw [add_im, div_ofNat_im, add_im, one_im, div_ofNat_im]
    est [hv', he']

/-! ## Super-convergence when separated -/

private theorem Admits.expand (h : Admits s z) (hz : 0 ≤ z.re)
    {i : ℕ} (hi : i ≤ turns s) :
    4 / 5 ≤ (vote i z).re ∨ (7 / 6) ^ i * z.re ≤ (vote i z).re := by
  induction i with
  | zero =>
    right
    rw [pow_zero, one_mul]; exact le_rfl
  | succ i ih =>
    have hc := h.cone hz (Nat.le_of_succ_le hi)
    rw [pow_succ', mul_assoc, vote, maj_re]
    by_cases hb : 4 / 5 ≤ (vote i z).re
    · left
      have h₁ : (vote i z).re ≤ 1.01 := by est [hc.small, h.im]
      est [hb, h₁]
    · right
      apply (mul_le_mul_of_nonneg_left
        ((ih (Nat.le_of_succ_le hi)).resolve_left hb) (by est : (0 : ℝ) ≤ 7 / 6)).trans
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by est [hc.nonneg, hb]) hc.nonneg

private theorem maj_error (v : ℂ) (hv : ‖v‖ ≤ 2) :
    ‖maj v - 1‖ ≤ 2 * ‖v - 1‖ ^ (2 : ℕ) := by
  have he : maj v - 1 = -(v + 2) / 2 * (v - 1) ^ (2 : ℕ) := by unfold maj; ring
  rw [he, norm_mul, norm_pow, norm_div, norm_neg, norm_ofNat]
  exact mul_le_mul_of_nonneg_right (by est [hv, show ‖(2 : ℂ)‖ = 2 from norm_ofNat _])
    (sq_nonneg _)

private theorem Admits.settle (h : Admits s z) (hz : 1 ≤ 2 ^ s * z.re)
    {i : ℕ} (hi : 5 * s + i ≤ turns s) :
    ‖vote (5 * s + i) z - 1‖ ≤ err i / 2 := by
  induction i with
  | zero =>
    have hpos : (0 : ℝ) ≤ 2 ^ s := pow_nonneg (by est) _
    have h₀ : 0 ≤ z.re := by est [hz, hpos]
    have hv : 4 / 5 ≤ (vote (5 * s) z).re := by
      apply (h.expand h₀ hi).elim id
      rw [Nat.add_zero, pow_mul]
      intro ha
      exact (show (4 : ℝ) / 5 ≤ 1 by est).trans (hz.trans ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by est) (by est) _) h₀).trans ha))
    rw [Nat.add_zero] at hi ⊢
    have hc := h.cone h₀ hi
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re, one_re, sub_im, one_im, sub_zero, err, pow_zero, pow_one]
    est [hv, hc.small, hc.thin, h.im]
  | succ i ih =>
    have hi' : 5 * s + i ≤ turns s := Nat.le_of_succ_le hi
    rw [← Nat.add_assoc, vote, err_succ]
    exact (maj_error _ (h.bounds hi').1).trans (by est [ih hi'])

theorem err_le_one (s : ℕ) : err s ≤ 1 :=
  pow_le_one₀ (by est) (by est)

private theorem majD_error (v : ℂ) (hv : ‖v‖ ≤ 2) :
    ‖majD v‖ ≤ 5 * ‖v - 1‖ := by
  have he : majD v = -(3 / 2) * (v + 1) * (v - 1) := by unfold majD; ring
  rw [he, norm_mul, norm_mul, norm_neg, norm_div, norm_ofNat, norm_ofNat]
  exact mul_le_mul_of_nonneg_right (by est [hv, norm_one (α := ℂ)]) (norm_nonneg _)

theorem Admits.high (h : Admits s z) (hz : 1 ≤ 2 ^ s * z.re) :
    ‖sel s z - 1‖ ≤ err s ∧ ‖elastic (turns s) z‖ ≤ 5 * err s := by
  constructor
  · have hv := h.settle hz (i := s + 1) le_rfl
    change ‖vote (turns s) z - 1‖ ≤ err (s + 1) / 2 at hv
    rw [err_succ] at hv
    rw [show sel s z - 1 = (vote (turns s) z - 1) / 2 by unfold sel; ring,
      norm_div, norm_ofNat]
    est [hv, err_pos s, err_le_one s]
  · have hi : 5 * s + s ≤ turns s := Nat.le_succ _
    obtain ⟨hv, he, _⟩ := h.bounds hi
    rw [turns, elastic_succ, norm_mul]
    est [majD_error _ hv, h.settle hz hi, he]

theorem Admits.low (h : Admits s z) (hz : 2 ^ s * z.re ≤ -1) :
    ‖sel s z‖ ≤ err s ∧ ‖elastic (turns s) z‖ ≤ 5 * err s := by
  have he := h.neg.high (by rw [neg_re, mul_neg]; est [hz])
  have hv : sel s (-z) - 1 = -sel s z := by rw [sel, vote_neg, sel]; ring
  rwa [hv, norm_neg, elastic_neg, norm_neg] at he

/-! ## Analytic clip

Use two rounded edges at ±1. In our invariant we may always reflect
to the positive branch, so the assumptions below include a lower
bound on the real part of y in some estimates.

We divide selector arguments by a workspace W; y should be small
enough to fit both arguments after this division. We will also
reserve space for a central argument (y/W) at full stretch.
-/

def tailTerm (s : ℕ) (W : ℝ) (y : ℂ) : ℂ :=
  (y - 1) * adjustment s ((y - 1) / W)

def clip (s : ℕ) (W : ℝ) (y : ℂ) : ℂ :=
  y - tailTerm s W y + tailTerm s W (-y)

theorem clip_odd (s : ℕ) (W : ℝ) (y : ℂ) : clip s W (-y) = -clip s W y := by
  rw [clip, clip, neg_neg]; ring

variable {W : ℝ} {y : ℂ}

structure Fits (s : ℕ) (W : ℝ) (y : ℂ) : Prop where
  size : ‖y‖ + 1 ≤ W
  im : gain s * |y.im| ≤ 1 / 100

theorem Fits.neg (h : Fits s W y) : Fits s W (-y) where
  size := by rw [norm_neg]; exact h.size
  im := by rw [neg_im, abs_neg]; exact h.im

theorem Fits.large (h : Fits s W y) : 1 ≤ W := by est [h.size]

theorem Fits.thin (h : Fits s W y) : |y.im| ≤ 0.01 := by est [h.im, one_le_gain s]

theorem admits_of_room (hw : 1 ≤ W) (hz : ‖z‖ ≤ W) (hi : gain s * |z.im| ≤ 1 / 100) :
    Admits s (z / W) where
  norm := by rw [norm_div, norm_real, Real.norm_eq_abs]; est [hw, hz]
  im := by rw [div_ofReal_im, abs_div, mul_div_assoc']; est [hw, hi]

theorem Fits.center (h : Fits s W y) : Admits s (y / W) :=
  admits_of_room h.large (by est [h.size]) h.im

private theorem Fits.tail_size (h : Fits s W y) : ‖y - 1‖ ≤ W := by
  est [h.size, norm_one (α := ℂ)]

theorem Fits.edge (h : Fits s W y) : Admits s ((y - 1) / W) :=
  admits_of_room h.large h.tail_size (by rw [sub_im, one_im, sub_zero]; exact h.im)

private theorem adjustment_error (c : ℂ)
    (hv : ‖sel s z - c‖ ≤ err s) (he : ‖elastic (turns s) z‖ ≤ 5 * err s) :
    ‖adjustment s z - c‖ ≤ 3 * err s := by
  rw [adjustment, add_sub_right_comm]
  apply (norm_add_le ..).trans
  rw [norm_div, norm_ofNat]
  est [hv, he]

private theorem Fits.low (h : Fits s W y) (hsep : 100 * W ≤ 2 ^ s) (hy : y.re ≤ 0.99) :
    ‖tailTerm s W y‖ ≤ W * (3 * err s) := by
  obtain ⟨hv, he⟩ := h.edge.low (by rw [div_ofReal_re, sub_re, one_re]; est [hsep, h.large, hy])
  have ha := adjustment_error 0 (by rw [sub_zero]; exact hv) he
  rw [sub_zero] at ha
  rw [tailTerm, norm_mul]
  exact mul_le_mul h.tail_size ha (norm_nonneg _) (by est [h.large])

private theorem Fits.high (h : Fits s W y) (hsep : 100 * W ≤ 2 ^ s) (hy : 1.01 ≤ y.re) :
    ‖tailTerm s W y - (y - 1)‖ ≤ W * (3 * err s) := by
  obtain ⟨hv, he⟩ := h.edge.high (by rw [div_ofReal_re, sub_re, one_re]; est [hsep, h.large, hy])
  rw [tailTerm, ← mul_sub_one, norm_mul]
  exact mul_le_mul h.tail_size (adjustment_error _ hv he) (norm_nonneg _) (by est [h.large])

private theorem Fits.tail_im (h : Fits s W y) :
    |(tailTerm s W y).im| ≤ gain s * |y.im| + |y.im| * 2 := by
  obtain ⟨ha, hi⟩ := h.edge.adjustment
  rw [div_ofReal_im, sub_im, one_im, sub_zero, abs_div,
    abs_of_pos (by est [h.large] : 0 < W)] at hi
  rw [tailTerm, mul_im]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, sub_im, one_im, sub_zero]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans ha) (abs_nonneg _))
  exact (mul_le_mul ((abs_re_le_norm _).trans h.tail_size) hi
    (abs_nonneg _) (by est [h.large])).trans (by est [h.large])

theorem Fits.clip_im (h : Fits s W y) :
    |(clip s W y).im| ≤ 7 * gain s * |y.im| := by
  rw [clip, add_im, sub_im]
  have hn := h.neg.tail_im
  rw [neg_im, abs_neg] at hn
  est [h.tail_im, hn, one_le_gain s]

section
variable (h : Fits s W y) (hsep : 100 * W ≤ 2 ^ s)
include h hsep

theorem clip_in (hy₀ : -0.99 ≤ y.re) (hy : y.re ≤ 0.99) :
    ‖clip s W y - y‖ ≤ 6 * W * err s := by
  rw [clip, add_sub_right_comm, sub_right_comm, sub_self, zero_sub]
  apply (norm_add_le ..).trans
  rw [norm_neg]
  est [h.low hsep hy, h.neg.low hsep (by rw [neg_re]; est [hy₀])]

theorem clip_out (hy : 1.01 ≤ y.re) :
    ‖clip s W y - 1‖ ≤ 6 * W * err s := by
  rw [clip, add_sub_right_comm, sub_right_comm, ← neg_sub]
  apply (norm_add_le ..).trans
  rw [norm_neg]
  est [h.high hsep hy, h.neg.low hsep (by rw [neg_re]; est [hy])]

private theorem clip_edge (hsmall : 6 * W * err s ≤ 0.01) (hy : 0.99 ≤ y.re) :
    ‖clip s W y - 1‖ ≤ 0.1 := by
  by_cases hout : 1.01 ≤ y.re
  · exact (clip_out h hsep hout).trans (by est [hsmall])
  have he : ‖y - 1‖ ≤ 0.02 := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re, sub_im, one_im, one_re, sub_zero]
    est [h.thin, hy, hout]
  have ht : ‖tailTerm s W y‖ ≤ 0.04 := by
    rw [tailTerm, norm_mul]
    est [he, h.edge.adjustment.1]
  rw [clip, add_sub_right_comm, sub_right_comm]
  est [he, ht, hsmall, h.neg.low hsep (by rw [neg_re]; est [hy])]

theorem clip_norm (hsmall : 6 * W * err s ≤ 0.01) : ‖clip s W y‖ ≤ 2 := by
  wlog hy : 0 ≤ y.re generalizing y
  · have hn := this h.neg (by rw [neg_re]; est [hy])
    rwa [clip_odd, norm_neg] at hn
  rcases le_total 0.99 y.re with hi | hi
  · est [clip_edge h hsep hsmall hi, norm_one (α := ℂ)]
  · est [clip_in h hsep (by est [hy]) hi,
      norm_le_abs_re_add_abs_im y, h.thin, hsmall, hy, hi]

theorem clip_re (hsmall : 6 * W * err s ≤ 0.01) (hy : 0.75 ≤ y.re) :
    0.6 ≤ (clip s W y).re := by
  rcases le_total 0.99 y.re with hi | hi
  · have h' := (abs_re_le_norm _).trans (clip_edge h hsep hsmall hi)
    rw [sub_re, one_re] at h'
    est [h']
  · have h' := (abs_re_le_norm _).trans (clip_in h hsep (by est [hy]) hi)
    rw [sub_re] at h'
    est [h', hy, hsmall]

end

/-! ## Stretching invariant

We analyze the positive direction only,
reflecting if necessary. Write y,p for position and momentum in
scaled units. In the inner region the kick-drift step

  p ← p + clip(y)/2,  y ← y + p

doubles y+p and halves y−2p up to small errors. This lets us both
pick out the desired sign and amplify the gap; see the `launch`
condition. Once y is fairly positive the clip will take over and
limit growth to quadratic; y remains well clear of zero, and the
transition band (0.99 < Re y < 1.01) can be visited at most once.

Our exact polynomial step is applied to complex inputs. We keep
the imaginary parts small, allowing an extra growth factor in the
transition.
-/

def tiny (T : ℕ) : ℝ := 1 / (2 ^ T) ^ 5

structure Runway (T s : ℕ) (W : ℝ) : Prop where
  width : (T + 1 : ℝ) ^ (2 : ℕ) + 1 ≤ W
  sep : 100 * W ≤ 2 ^ s
  small : tiny T ≤ 0.01
  error : 6 * W * err s ≤ tiny T
  thin : gain s * (4 ^ T * (8 * gain s * tiny T)) ≤ 1 / 100

theorem tiny_pos (T : ℕ) : 0 < tiny T :=
  one_div_pos.mpr (pow_pos (pow_pos (by est) _) _)

theorem tiny_le (T : ℕ) : tiny T ≤ 1 / 2 ^ T :=
  one_div_le_one_div_of_le (pow_pos (by est) _)
    (le_self_pow₀ (one_le_pow₀ (by est)) (by decide))

def Thin (M : ℝ) (y p : ℂ) : Prop := |y.im| ≤ M ∧ |p.im| ≤ M

structure CoreSide (T i : ℕ) (y p : ℂ) : Prop where
  thin : Thin (4 ^ i * tiny T) y p
  stable : |y.re - 2 * p.re| ≤ 0.04
  growing : 2 ^ i * (2 / 2 ^ T) + tiny T ≤ y.re + p.re

structure FarSide (T s i : ℕ) (y p : ℂ) : Prop where
  thin : Thin (4 ^ i * (8 * gain s * tiny T)) y p
  ahead : 1.01 ≤ y.re
  fast : 0.3 ≤ p.re

structure Flying (T s i : ℕ) (y p : ℂ) : Prop where
  position : ‖y‖ ≤ (i + 1 : ℝ) ^ (2 : ℕ)
  momentum : ‖p‖ ≤ i + 1
  branch : CoreSide T i y p ∨ FarSide T s i y p

variable {T i : ℕ} {p : ℂ}

theorem launch (s : ℕ) (hy : ‖y‖ ≤ 0.01) (hp : ‖p‖ ≤ 0.01)
    (hi : Thin (tiny T) y p) (hg : 3 / 2 ^ T ≤ y.re + p.re) :
    Flying T s 0 y p where
  position := by rw [Nat.cast_zero]; est [hy]
  momentum := by rw [Nat.cast_zero]; est [hp]
  branch := by
    refine Or.inl ⟨by rwa [pow_zero, one_mul], ?_, ?_⟩
    · est [(abs_re_le_norm _).trans hy, (abs_re_le_norm _).trans hp]
    · rw [pow_zero]
      est [hg, tiny_le T, show (0 : ℝ) < 2 ^ T from pow_pos (by est) _]

theorem Flying.finish (h : Flying T s T y p) : 0.75 ≤ y.re := by
  rcases h.branch with hc | hf
  · est [hc.growing, hc.stable, tiny_pos T, show (0 : ℝ) < 2 ^ T from pow_pos (by est) _]
  · est [hf.ahead]

private theorem CoreSide.lower (h : CoreSide T i y p) : -0.99 ≤ y.re := by
  have hx : (0 : ℝ) < 2 ^ i * (2 / 2 ^ T) := by positivity
  est [hx, tiny_pos T, h.stable, h.growing]

private theorem global_thin (h : Flying T s i y p) :
    Thin (4 ^ i * (8 * gain s * tiny T)) y p := by
  rcases h.branch with hc | hf
  · have hi : 4 ^ i * tiny T ≤ 4 ^ i * (8 * gain s * tiny T) :=
      mul_le_mul_of_nonneg_left (by est [one_le_gain s, tiny_pos T]) (pow_nonneg (by est) _)
    exact ⟨hc.thin.1.trans hi, hc.thin.2.trans hi⟩
  · exact hf.thin

theorem Flying.fits (h : Flying T s i y p) (r : Runway T s W) (hi : i ≤ T) :
    Fits s W y where
  size := by est [Nat.cast_le (α := ℝ) |>.mpr hi, h.position, r.width]
  im := by
    apply le_trans _ r.thin
    apply mul_le_mul_of_nonneg_left _ (by est [one_le_gain s])
    exact (global_thin h).1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by est) hi) (by est [one_le_gain s, tiny_pos T]))

private theorem step_thin {M : ℝ} {c : ℂ} (h : Thin (4 ^ i * M) y p)
    (hc : |c.im| ≤ 2 * (4 ^ i * M)) :
    Thin (4 ^ (i + 1) * M) (y + (p + c / 2)) (p + c / 2) := by
  simp only [Thin, add_im, div_ofNat_im, pow_succ']
  constructor
  · est [h.1, h.2, hc]
  · est [h.2, hc]

private theorem step_core (h : CoreSide T i y p) {c : ℂ} (hc : ‖c - y‖ ≤ tiny T)
    (ht : tiny T ≤ 0.01) :
    CoreSide T (i + 1) (y + (p + c / 2)) (p + c / 2) := by
  have hr := (abs_re_le_norm _).trans hc
  rw [sub_re] at hr
  constructor
  · refine step_thin h.thin ?_
    have hv := (abs_im_le_norm _).trans hc
    rw [sub_im] at hv
    est [hv, h.thin.1, show (1 : ℝ) ≤ 4 ^ i from one_le_pow₀ (by est)]
  · simp only [add_re, div_ofNat_re]
    est [h.stable, hr, ht]
  · simp only [pow_succ', add_re, div_ofNat_re]
    est [h.growing, hr]

private theorem step_far (h : Flying T s i y p) (r : Runway T s W) (hi : i ≤ T)
    (hy : 0.75 ≤ y.re) :
    FarSide T s (i + 1) (y + (p + clip s W y / 2)) (p + clip s W y / 2) := by
  have hp : 0.3 ≤ p.re := by
    rcases h.branch with hc | hf
    · est [hc.stable, hy]
    · exact hf.fast
  have fit := h.fits r hi
  have hr := clip_re fit r.sep (r.error.trans r.small) hy
  constructor
  · refine step_thin (global_thin h) ?_
    rcases h.branch with hc | hf
    · -- crossing: enlarge envelope for the imaginary parts
      exact fit.clip_im.trans (by est [one_le_gain s, hc.thin.1])
    · have hc := (abs_im_le_norm _).trans ((clip_out fit r.sep hf.ahead).trans r.error)
      rw [sub_im, one_im, sub_zero] at hc
      est [hc, one_le_gain s, show (1 : ℝ) ≤ 4 ^ i from one_le_pow₀ (by est)]
  · rw [add_re, add_re, div_ofNat_re]; est [hy, hp, hr]
  · rw [add_re, div_ofNat_re]; est [hp, hr]

theorem Flying.kick_size (h : Flying T s i y p) (r : Runway T s W) (hi : i ≤ T) :
    ‖p + clip s W y / 2‖ ≤ ((i + 1 : ℕ) : ℝ) + 1 := by
  apply (norm_add_le ..).trans
  rw [norm_div, norm_ofNat, Nat.cast_succ]
  est [h.momentum, clip_norm (h.fits r hi) r.sep (r.error.trans r.small)]

theorem Flying.step (h : Flying T s i y p) (r : Runway T s W) (hi : i ≤ T)
    {y' p'} (hp : p' = p + clip s W y / 2) (hy : y' = y + p') :
    Flying T s (i + 1) y' p' := by
  rw [hy, hp]
  have hq := h.kick_size r hi
  refine ⟨?_, hq, ?_⟩
  · rw [Nat.cast_succ] at hq ⊢
    est [h.position, hq]
  rcases le_total 0.75 y.re with hn | hn
  · exact Or.inr (step_far h r hi hn)
  rcases h.branch with hc | hf
  · have he := clip_in (h.fits r hi) r.sep hc.lower (by est [hn])
    exact Or.inl (step_core hc (he.trans r.error) r.small)
  · exfalso; est [hf.ahead, hn]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

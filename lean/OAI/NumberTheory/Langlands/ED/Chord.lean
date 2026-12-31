module

public import OAI.NumberTheory.Langlands.ED.ConeState

/-! # Evaluating a quadratic path in a Hermitian mixed direction -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped ComplexConjugate

variable {d : Type}

def chord (x y : d → ℂ) : Matrix d d ℂ :=
  dir x y + dir y x

def chordTerm (P : Matrix d d ℂ → ℂ) (x y u v : d → ℂ) : ℝ :=
  (dxy x y (dxy u v P) 0).re + (dxy x y (dxy v u P) 0).re

variable {P : Matrix d d ℂ → ℂ}

private theorem mirror (r : RealPoly P) (x y u v : d → ℂ) :
    (dxy y x (dxy v u P) 0).re = (dxy x y (dxy u v P) 0).re := by
  have h := dxy_conj (dxy_conj r v u) y x 0
  rw [star_zero] at h
  rw [h, Complex.conj_re]

theorem Rect.chord_diff (hp : Rect P) (r : RealPoly P) (x y : d → ℂ) :
    (hp.poly.diff 0 (chord x y)).re = 2 * (dxy x y P 0).re := by
  rw [chord, map_add, hp.diff, hp.diff,
    ← r.conj_dxy (star_zero _), Complex.add_re, Complex.conj_re, two_mul]

theorem Rect.chord_hess (hp : Rect P) (r : RealPoly P) (x y u v : d → ℂ) :
    (hp.poly.hess 0 (chord x y) (chord u v)).re = 2 * chordTerm P x y u v := by
  simp only [chord, map_add, LinearMap.add_apply, hp.hess, Complex.add_re, chordTerm]
  rw [mirror r x y u v, mirror r x y v u]
  ring

variable {ι : Type*} [Fintype ι]

theorem Rect.chord_diff_sum (hp : Rect P) (r : RealPoly P) (x y : ι → d → ℂ) :
    (hp.poly.diff 0 (∑ i, chord (x i) (y i))).re =
      2 * ∑ i, (dxy (x i) (y i) P 0).re := by
  simp only [map_sum, Complex.re_sum, hp.chord_diff r, Finset.mul_sum]

theorem Rect.chord_hess_sum (hp : Rect P) (r : RealPoly P) (x y : ι → d → ℂ) :
    let W := ∑ i, chord (x i) (y i)
    (hp.poly.hess 0 W W).re =
      2 * ∑ i, ∑ j, chordTerm P (x i) (y i) (x j) (y j) := by
  dsimp
  rw [map_sum (hp.poly.hess 0), LinearMap.sum_apply]
  simp only [map_sum, Complex.re_sum, hp.chord_hess r, Finset.mul_sum]

theorem Rect.eval_chord (hp : Rect P) (r : RealPoly P) (x y : ι → d → ℂ)
    {W : Matrix d d ℂ} (he : W = ∑ i, chord (x i) (y i))
    (h : (pathPoly (fun z => P (z • W))).natDegree ≤ 2) :
    (P W).re = (P 0).re +
      2 * ∑ i, (dxy (x i) (y i) P 0).re +
      ∑ i, ∑ j, chordTerm P (x i) (y i) (x j) (y j) := by
  rw [hp.poly.quadratic_expansion h, he]
  rw [Complex.add_re, Complex.add_re, Complex.div_ofNat_re,
    hp.chord_diff_sum r, hp.chord_hess_sum r, mul_div_cancel_left₀ _ (by norm_num)]

end OAI.NumberTheory.Langlands.ED

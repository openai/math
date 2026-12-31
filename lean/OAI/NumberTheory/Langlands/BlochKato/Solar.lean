module

public import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Cal.SolarMidCAT
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import Mathlib.Tactic.LinearCombination

/-!
# Solar chord

Unequal-coefficient extension of SolarMid, for the long plane. We get
an absolute error estimate via longer radial tests and quadrilateral
comparison, not requiring control of radii even in the regime of a very
long chord.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X]

private lemma half (x y z : X) :
    dist (interp x y (1/2)) z ^ 2 ≤
      (dist x z ^ 2 + dist y z ^ 2)/2 - dist x y ^ 2/4 := by
  linear_combination dist_interp_sq_le x y z (t := 1/2) (by norm_num) (by norm_num)

variable {o a b x y : X} {u : ℝ}

private lemma radial_chord
    (hx : x = interp o a (1/2)) (hy : y = interp o b (1/2))
    (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    (1-u)*dist x o ^ 2 + u*dist y o ^ 2 + (u^2+u) * dist x y ^ 2 - u*dist a b ^ 2/2 ≤
      dist (interp x y u) o ^ 2 := by
  have L (a b : X) := dist_interp_left a b (t := 1/2) (by norm_num) (by norm_num)
  have R := dist_interp_right o a (t := 1/2) (by norm_num) (by norm_num)
  have ya := half o b a
  rw [← hy, dist_comm b a] at ya
  have ma := dist_interp_sq_le x y a h₀ h₁
  have xm := half o a (interp x y u)
  rw [← hx, dist_comm x, dist_interp_left x y h₀ h₁,
    dist_comm o (interp ..), dist_comm a] at xm
  rw [← hx] at R
  rw [R] at ma
  rw [show dist x o = _ from hx.symm ▸ L o a, show dist y o = _ from hy.symm ▸ L o b]
  linear_combination 2*xm + ma + u * ya

/-- CAT squared variance slack. -/
def slack (u : ℝ) (dxy dxp dyp : ℝ) : ℝ :=
  (1-u)*dxp^2 + u*dyp^2 - u*(1-u)*dxy^2

private lemma chord_cat {p z : X} {t jx jy jp : ℝ}
    (hx : SolarTrap o z t 0 jx x) (hy : SolarTrap o z t 0 jy y) (hp : SolarTrap o z t 0 jp p)
    (ex : x = interp o a (1/2)) (ey : y = interp o b (1/2))
    (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    2*t*((1-u)*jx + u*jy - jp) ≤
    2*dist o z ^ 2 + slack u (dist x y) (dist x p) (dist y p) +
      2*u*(dist a b ^ 2/4 - dist x y ^ 2) := by
  have h := CAT0.quadrilateral p (interp x y u) o z
  rw [dist_comm p (interp ..)] at h
  unfold slack
  have : 0 ≤ 1-u := by linarith only [h₁]
  linear_combination (1-u)*hx.2 + u*hy.2 + hp.1 + radial_chord ex ey h₀ h₁
    + dist_interp_sq_le x y z h₀ h₁ + h
    + sq_nonneg (dist (interp x y u) p - dist o z) + dist_interp_sq_le x y p h₀ h₁

end OAI.NumberTheory.Langlands.BlochKato.Cal

namespace OAI.NumberTheory.Langlands.BlochKato.Eye.Law

open MeasureTheory EN Cal

variable {Ω : Type} {X : Geo finiteKit} [IsCone X] [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Lab finiteKit} {e : Eye X Ω} (h : e.Law μ) {s u : ℝ}

include h

private lemma tr_est {ω} (hs : 0 < s) (F : (e.shade ω).Image A)
    (z : State X A) (t : Tone A) :
    SolarTrap (F.pt 0) (F.pt (t.state X)) s 0 (e.J z t ω) (F.pt (dilate s z)) := by
  unfold SolarTrap
  rw [dist_comm (F.pt 0)]
  simp only [h.J_eq, sub_zero, F.dist_pt, (h.law ω).norm, dist_dilate_zero _ hs.le]
  exact (h.law ω).trap z _ hs

private lemma chord_aux (x y p : State X A) (t : Tone A)
    (hs : 0 < s) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (ω) :
    2*s*((1-u)*e.J x t ω + u*e.J y t ω - e.J p t ω) ≤
      2*dist (t.state X) 0 ^ 2 +
      slack u (e.δ x y s ω) (e.δ x p s ω) (e.δ y p s ω) +
      2*u*((e.δ x y (2*s) ω)^2/4 - (e.δ x y s ω)^2) := by
  obtain ⟨F⟩ := (h.law ω).exists_image A
  have m (z : State X A) :
      F.pt (dilate s z) = interp (F.pt 0) (F.pt (dilate (2*s) z)) (1/2) := by
    have n (v : State X A) : (e.shade ω).D 0 v = dist 0 v := by
      rw [(h.law ω).symm, (h.law ω).norm, dist_comm]
    rw [← (h.law ω).pt_interp F (n _) (by norm_num) (by norm_num),
      interp_zero_left _ (by norm_num) (by norm_num),
      dilate_dilate _ (by norm_num) (by positivity), show 1/2 * (2*s) = s by ring]
  have tr (z) : SolarTrap (F.pt 0) (F.pt (t.state X)) s 0 (e.J z t ω) (F.pt (dilate s z)) :=
    tr_est h hs F z t
  have a := chord_cat (tr x) (tr y) (tr p) (m x) (m y) h₀ h₁
  rw [dist_comm] at a
  simp only [h.δ_eq]
  simpa only [F.dist_pt, (h.law ω).norm] using a

/-- Solar chord inequality. The two geometric errors are generic CAT
chord defect and loss of solar squared distance between endpoints. -/
lemma chord (x y p : State X A) (t : Tone A)
    (hs : 0 < s) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (ω) :
    2*s*((1-u)*e.J x t ω + u*e.J y t ω - e.J p t ω) ≤
      2*dist (t.state X) 0 ^ 2 +
      s^2 * slack u (dist x y) (dist x p) (dist y p) +
      u*(3-u) * ((s*dist x y)^2 - (e.δ x y s ω)^2) := by
  apply (chord_aux h x y p t hs h₀ h₁ ω).trans
  unfold slack
  have : 0 ≤ 1-u := by linarith only [h₁]
  have over (x y : State X A) {s} (hs : 0 ≤ s) : (e.δ x y s ω)^2 ≤ (s*dist x y)^2 :=
    pow_le_pow_left₀ (h.δ_nonneg ..) (h.δ_le x y hs ω) _
  linear_combination (1-u) * over x p hs.le + u * over y p hs.le
    + u * over x y (s := 2*s) (by positivity) / 2

lemma solar_err (x y : State X A) (t : Tone A) (ω) :
    |e.J y t ω - e.J x t ω| ≤
      e.δ x y 1 ω * dist (t.state X) 0 + dist (t.state X) 0 ^ 2 / 2 := by
  obtain ⟨F⟩ := (h.law ω).exists_image A
  have aux (x y : State X A) :
      e.J y t ω - e.J x t ω ≤
      e.δ x y 1 ω * dist (t.state X) 0 + dist (t.state X) 0 ^ 2 / 2 := by
    rw [h.δ_eq, ← (h.law ω).norm, ← F.dist_pt, ← F.dist_pt,
      dist_comm (F.pt (t.state X))]
    linear_combination (tr_est h one_pos F y t).2 / 2 + (tr_est h one_pos F x t).1 / 2 +
      CAT0.quadrilateral (F.pt (dilate 1 x)) (F.pt (dilate 1 y)) (F.pt 0) (F.pt (t.state X)) / 2
  refine abs_le.mpr ⟨?_,aux x y⟩
  rw [neg_le,neg_sub,h.δ_symm]
  exact aux y x

end OAI.NumberTheory.Langlands.BlochKato.Eye.Law

module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.SolarMid
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# CAT certificates for solar inequalities

First establish the three inequalities in any CAT(0) space.
Then note the exact numerical consequences used in limiting laws.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

private lemma two {s : ℝ} (h : 0 < s) (x y : ℝ) :
    2*x*y ≤ s*x^2 + s⁻¹*y^2 := by
  apply le_of_mul_le_mul_left _ h
  rw [mul_add, ← mul_assoc s s⁻¹, mul_inv_cancel₀ h.ne']
  linear_combination sq_nonneg (s*x-y)

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X]

private lemma half (x y z : X) :
    dist (interp x y (1/2)) z ^ 2 ≤
      (dist x z ^ 2 + dist y z ^ 2)/2 - dist x y ^ 2/4 := by
  linear_combination dist_interp_sq_le x y z (t := 1/2) (by norm_num) (by norm_num)

lemma solarQuad_cat (x y p z : X) :
    SolarQuad (dist x y ^ 2) (dist x p ^ 2) (dist y p ^ 2)
      (dist x z ^ 2) (dist y z ^ 2) (dist p z ^ 2) := by
  intro s hs
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
    (dist_triangle p (interp x y (1/2)) z) |>.trans
  rw [dist_comm p]
  linear_combination
    two hs (dist (interp x y (1/2)) z) (dist (interp x y (1/2)) p)
    + (1+s) * half x y z + (1+s⁻¹) * half x y p

/-- A J value trapped by radial bounds. Here `o` is origin, `z` is test, `x` a point
at solar time `t`. In application J is minus the convex speed-weighted Busemann
function of the ray (based at o, evaluated at z), up to an additive constant c. -/
def SolarTrap (o z : X) (t c j : ℝ) (x : X) : Prop :=
  0 ≤ 2*t*(j-c) + dist x z ^ 2 - dist x o ^ 2 ∧
  2*t*(j-c) + dist x z ^ 2 - dist x o ^ 2 ≤ dist o z ^ 2

lemma solarLip_cat {o z x y : X} {t c jx jy}
    (hx : SolarTrap o z t c jx x) (hy : SolarTrap o z t c jy y) :
    SolarLip t (dist o z ^ 2) jx jy (dist x y ^ 2) := by
  intro s hs
  linear_combination hx.1 + hy.2 + CAT0.quadrilateral x y o z + two hs (dist x y) (dist o z)

/-- Lower bound radial length squared at midpoint. Loss controlled by
excess opening in a doubling of the radial parameter. -/
private lemma radial {o a b x y : X}
    (hx : x = interp o a (1/2)) (hy : y = interp o b (1/2)) :
    (dist x o ^ 2 + dist y o ^ 2)/2 + 3 * dist x y ^ 2/4 - dist a b ^ 2/4 ≤
      dist (interp x y (1/2)) o ^ 2 := by
  have L (a b : X) := dist_interp_left a b (t := 1/2) (by norm_num) (by norm_num)
  have R := dist_interp_right o a (t := 1/2) (by norm_num) (by norm_num)
  have ya := half o b a
  rw [← hy, dist_comm b a] at ya
  have ma := half x y a
  have xm := half o a (interp x y (1/2))
  rw [← hx, dist_comm x, L, dist_comm o (interp ..), dist_comm a] at xm
  rw [← hx] at R
  rw [R] at ma
  rw [show dist x o = _ from hx.symm ▸ L o a, show dist y o = _ from hy.symm ▸ L o b]
  linear_combination 2*xm + ma + ya / 2

lemma solarMid_cat {o z a b x y p : X} {t c jx jy jp}
    (hx : SolarTrap o z t c jx x) (hy : SolarTrap o z t c jy y) (hp : SolarTrap o z t c jp p)
    (ex : x = interp o a (1/2)) (ey : y = interp o b (1/2)) :
    SolarMid t (dist o z ^ 2) jx jy jp (dist x y ^ 2)
      (dist x p ^ 2) (dist y p ^ 2) (dist a b ^ 2) := by
  let m := interp x y (1/2)
  have h := CAT0.quadrilateral p m o z
  rw [dist_comm p m] at h
  unfold SolarMid
  linear_combination hx.2 / 2 + hy.2 / 2 + hp.1 + radial ex ey + half x y z + h
    + sq_nonneg (dist m p - dist o z) + half x y p

private lemma vanish {x y : ℝ} (h : ∀ s : ℝ, 0 < s → x ≤ s*y) : x ≤ 0 := by
  by_contra! hx
  have hy : 0 < y := by linarith [h 1 one_pos]
  have := h ((x/2)/y) (by positivity)
  rw [div_mul_cancel₀ _ hy.ne'] at this
  linarith

lemma SolarQuad.exact {dxy dxp dyp dxz dyz dpz}
    (h : SolarQuad dxy dxp dyp dxz dyz dpz)
    (he : (dxp+dyp)/2 ≤ dxy/4) :
    dpz ≤ (dxz+dyz)/2-dxy/4 := by
  set a := (dxz+dyz)/2-dxy/4
  have hs (s : ℝ) (hpos : 0 < s) : dpz ≤ (1+s)*a :=
    (h s hpos).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)))
  rw [←sub_nonpos]
  exact vanish (y := a) fun s hp => by linarith [hs s hp]

/-- Saturation of J down to arbitrarily small temperatures forces exact solar distance.
`q` is target squared distance, matched against a test of squared speed q and its
scaled copies. -/
lemma SolarLip.exact {t q dxy : ℝ} (ht : 0 < t)
    (sat : ∀ u : ℝ, 0 < u → ∃ jx jy, u*q ≤ jy-jx ∧ SolarLip t (u^2*q) jx jy dxy) :
    t^2 * q ≤ dxy := by
  have hs (s : ℝ) (hpos : 0 < s) : t^2*q ≤ dxy + s*(t^2*q) := by
    obtain ⟨jx,jy,h1,h2⟩ := sat (t*s) (by positivity)
    apply le_of_mul_le_mul_left _ hpos
    linear_combination h2 s hpos + 2*t * h1 + (s*t^2*q)* (inv_mul_cancel₀ hpos.ne')
  rw [←sub_nonpos]
  exact vanish (y := t^2*q) fun s hp => by linarith [hs s hp]

lemma SolarMid.exact {k jx jy jp q : ℝ}
    (sat : ∀ t : ℝ, 0 < t → ∃ dxp dyp,
      (dxp+dyp)/2 ≤ t^2*q/4 ∧
      SolarMid t k jx jy jp (t^2*q) dxp dyp ((2*t)^2*q)) :
    jx + jy ≤ 2*jp := by
  rw [← sub_nonpos]
  apply vanish (y := 2*k)
  intro s hp
  obtain ⟨_,_,he,h⟩ := sat s⁻¹ (by positivity)
  unfold SolarMid at h
  linear_combination s*h + s*he - (jx+jy-2*jp) * (mul_inv_cancel₀ hp.ne')

end OAI.NumberTheory.Langlands.BlochKato.Cal

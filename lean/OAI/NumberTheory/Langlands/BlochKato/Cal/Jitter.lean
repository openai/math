module

public import OAI.NumberTheory.Langlands.CAT0ConvexMinimization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Approximate convex functions and split projection

For calibration in Paper 9, C6 restriction principle. We need to propagate
comparisons through generic projection in spite of small errors of
convexity. The manuscript uses finite groups, sampling and iteration to
control these errors. Here we only use the fact that asymptotic invariance
under flips detects splitting, with **no rate at all** required in that
fact. Analogous to averaging, by minimizing a perturbed potential we pay
for only *one* step of (imperfect) interpolation with a suitably
translated copy of our point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- Isometric involutions. -/
structure Jitter (X : Type*) [MetricSpace X] where
  j : ℕ → X → X
  dist_j : ∀ k y z, dist (j k y) (j k z) = dist y z
  invol : ∀ k y, j k (j k y) = y

namespace Jitter

variable (J : Jitter X)

def Holds (p : X) : Prop := Tendsto (fun k => J.j k p) atTop (𝓝 p)

structure Projects (x p : X) : Prop where
  holds : J.Holds p
  best : ∀ y, J.Holds y → dist p x ≤ dist y x

variable [CAT0 X] [CompleteSpace X]

lemma intercept {x p : X} (hp : J.Projects x p)
    (S : X → Prop) (hx : S x) (hj : ∀ k y, S y → S (J.j k y))
    (r : ℝ) (hb : ∀ y, S y → dist p y ≤ r)
    (z : X) {ε : ℝ} (he : 0 < ε) :
    ∃ y, S y ∧ dist z p ^ 2 - ε ≤ dist z y ^ 2 - dist p y ^ 2 := by
  let P (w : X) (a : ℝ) := ∀ y, S y → dist w y ^ 2 - dist p y ^ 2 ≤ a
  have hP : StrongGeoLevels 1 P := by
    intro v a hva w b hwb t ht ht'
    refine ⟨_, fun y hy => ?_, le_refl _⟩
    have : 0 ≤ 1 - t := by linarith
    linear_combination dist_interp_sq_le v w y ht ht' + (1-t) * hva y hy + t * hwb y hy
  have base : P p 0 := fun _ _ => by simp
  obtain ⟨v, a, ha, hv⟩ := hP.exists_min one_pos ⟨_, _, base⟩
    ⟨-(dist p x ^ 2), fun w b hw => by nlinarith [hw x hx]⟩
    (by
      intro w b m hw hww hm
      obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hww
      exact ⟨q, m, fun y hy => le_of_tendsto_of_tendsto'
        (((hq.dist tendsto_const_nhds).pow 2).sub_const _) hm (fun n => hw n y hy),
        le_rfl⟩)
  have hvj k : dist v (J.j k v)^2 ≤ dist (J.j k p) p * (2*r) := by
    suffices P (J.j k v) (a + dist (J.j k p) p * (2*r)) by linarith [hv _ _ this]
    intro y hy
    obtain ⟨u,rfl⟩ : ∃ u, y = J.j k u := ⟨_, (J.invol k y).symm⟩
    have hu : S u := J.invol k u ▸ hj k _ hy
    rw [J.dist_j]
    have dt := dist_triangle (J.j k p) p (J.j k u)
    rw [J.dist_j] at dt
    have dv : 0 ≤ dist p u + dist p (J.j k u) := by positivity
    linear_combination ha u hu + (dist p u + dist p (J.j k u)) * dt
      + dist (J.j k p) p * hb u hu + dist (J.j k p) p * hb _ hy
  have hvh : J.Holds v := by
    have h : Tendsto (fun k => dist (J.j k p) p * (2*r)) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hp.holds).mul_const (2*r)
    have h2 := squeeze_zero (fun k => sq_nonneg _) hvj h
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using h2.sqrt
  have ha0 : 0 ≤ a := le_trans
    (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hp.best v hvh) _)) (ha x hx)
  have : v = p := dist_eq_zero.mp (by nlinarith [hv _ _ base])
  subst v
  by_contra! bad
  rw [dist_comm z p] at bad
  linarith [hv z _ (fun y hy => (bad y hy).le)]

lemma improves {x p : X} (hp : J.Projects x p) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1)
    (L : X → ℝ → Prop) (hx : L x 0) (hb : ∀ y, L y 0 → dist p y ≤ ε⁻¹)
    (hn : ∀ y c, L y c → 0 ≤ c)
    (hj : ∀ k y, L y 0 → L (J.j k y) 0)
    (hc : ∀ z c y, L z c → L y 0 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      L (interp z y s) ((1-s)*c + ε^5)) :
    ∃ z c, L z c ∧ c + 2 * dist z p ≤ 5 * ε := by
  let a y c := dist y p ^ 2 + ε * c
  let T : Set ℝ := {u | ∃ y c, L y c ∧ a y c = u}
  have b : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,c,h,rfl⟩
    exact add_nonneg (sq_nonneg _) (mul_nonneg he.le (hn y c h))
  have n : T.Nonempty := ⟨_, x,_,hx,rfl⟩
  obtain ⟨_,⟨z,c,hz,rfl⟩,hm⟩ := exists_lt_of_csInf_lt n
    (show sInf T < sInf T + ε^6 from lt_add_of_pos_right _ (by positivity))
  refine ⟨z,c,hz,?_⟩
  obtain ⟨y,hy,hg⟩ := J.intercept hp (fun u => L u 0) hx hj _ hb z (pow_pos he 2)
  have s := pow_pos he 4
  have s' : ε^4 ≤ 1 := pow_le_one₀ he.le he'
  have s'' : 0 ≤ 1-ε^4 := by linarith
  have wm := hm.le.trans (add_le_add_left (csInf_le b ⟨_,_,hc z c y hz hy _ s.le s',rfl⟩) _)
  have hd := dist_interp_sq_le z y p s.le s'
  have h2 : ε^2 * dist y p ^ 2 ≤ 1 := by
    rw [← mul_pow, dist_comm]
    apply pow_le_one₀ (by positivity)
    simpa only [mul_inv_cancel₀ he.ne'] using mul_le_mul_of_nonneg_left (hb y hy) he.le
  rw [dist_comm p y] at hg
  unfold a at wm
  apply le_of_mul_le_mul_left _ (pow_pos he 5)
  linear_combination wm + hd
    + ε^4*(1-ε^4) * hg + ε^4*(1-ε^4) * sq_nonneg (dist z p)
    + ε^6 * h2 + pow_nonneg he.le 10
    + ε^4 * sq_nonneg (dist z p - ε)

end Jitter

end OAI.NumberTheory.Langlands.BlochKato.Cal

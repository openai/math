module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic

/-!
Elementary real interpolation: equal decrements on dyadic halves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

namespace Halving

/-- Markers at level k. -/
def node (m c : ℝ) (k i : ℕ) := c * (m + i / 2 ^ k)

lemma pair {m c} (h : 0 ≤ c) (k i) : node m c k i ≤ node m c k (i+1) := by
  unfold node
  gcongr
  exact Nat.le_succ i

private lemma even (m c k i) : node m c (k+1) (2*i) = node m c k i := by
  unfold node
  push_cast
  rw [pow_succ]
  ring

private lemma odd (m c k i) :
    node m c (k+1) (2*i + 1) = (node m c k i + node m c k (i+1)) / 2 := by
  simp [node, pow_succ]
  ring

/-- Linear between endpoints and clipped outside. -/
lemma interpolate (f : ℝ → ℝ) (anti : Antitone f)
    {m c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (lo : ∀ x, x ≤ m*c → f x = C)
    (hi : ∀ x, (m+1)*c ≤ x → f x = 0)
    (mid : ∀ k i : ℕ, i < 2 ^ k →
      let a := node m c k i
      let b := node m c k (i+1)
      f a - f ((a+b)/2) = f ((a+b)/2) - f b)
    (x : ℝ) :
    f x = C * (max ((m+1)*c - max x (m*c)) 0 / c) := by
  let l := m*c
  let r := (m+1)*c
  have e : r - l = c := by dsimp [r,l]; ring
  change f x = C * (max (r - max x l) 0 / c)
  rcases le_total x l with h|h
  · rw [lo x h, max_eq_right h, e, max_eq_left hc.le, div_self hc.ne', mul_one]
  rw [max_eq_left h]
  rcases le_total r x with h'|h'
  · rw [hi x h', max_eq_right (sub_nonpos.mpr h'), zero_div, mul_zero]
  rw [max_eq_left (sub_nonneg.mpr h')]
  let g y := C * ((r-y)/c)
  have anti' : Antitone g := by intro a b hab; unfold g; gcongr
  let ok k a b := a ≤ x ∧ x ≤ b ∧ f a = g a ∧ f b = g b ∧ f a - f b = C / 2 ^ (k : ℕ)
  have step k : ∃ i : ℕ, i < 2 ^ k ∧ ok k (node m c k i) (node m c k (i+1)) := by
    induction k with
    | zero =>
      refine ⟨0, by decide, ?_⟩
      rw [show node m c 0 0 = l by simp [node,l,mul_comm],
          show node m c 0 1 = r by simp [node,r,mul_comm]]
      refine ⟨h,h',?_⟩
      rw [lo l le_rfl, hi r le_rfl]
      simp [g, e, hc.ne']
    | succ k ih =>
      obtain ⟨i, hi, xa, xb, ga, gb, len⟩ := ih
      let a := node m c k i
      let b := node m c k (i+1)
      let y := (a+b)/2
      have fd : f a - f y = f y - f b := mid k i hi
      change f a - f b = _ at len
      have gy : f y = g y := by
        have gd : g a - g y = g y - g b := by dsimp only [g, y]; ring
        change f a = _ at ga
        change f b = _ at gb
        linarith only [gd,fd,ga,gb]
      have fy : f a - f y = C / 2 ^ (k+1) := by
        rw [pow_succ, show C / (2 ^ k * 2) = (C / 2 ^ k) / 2 by ring]
        linarith only [len, fd]
      rcases le_total x y with hxy|hyx
      · refine ⟨2*i, by rw [pow_succ]; omega, ?_⟩
        rw [even, odd]
        exact ⟨xa, hxy, ga, gy, fy⟩
      · refine ⟨2*i+1, by rw [pow_succ]; omega, ?_⟩
        rw [odd, show 2*i+1+1 = 2*(i+1) by omega, even]
        exact ⟨hyx, xb, gy, gb, fd.symm.trans fy⟩
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  change |f x - g x| ≤ 0
  apply ge_of_tendsto' (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)) : Tendsto (fun n : ℕ => C / 2 ^ n) _ _)
  intro k
  obtain ⟨i, -, xa, xb, ga, gb, len⟩ := step k
  rw [abs_le, ← len]
  constructor <;> linarith only [anti xa, anti xb, anti' xa, anti' xb, ga, gb]

end Halving
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

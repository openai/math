module
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Contact

open Real

/-- Midpoint plus penalty argument. -/
def tilted (x z b : ℝ) : ℝ :=
  (x+z)/2 + (x-z)^2 / (16*b)

structure Tram (f d : ℝ → ℝ) (m base b : ℝ) : Prop where
  many : 1 ≤ m
  pos : 0 < b
  small : b ≤ 1
  convex : ConvexOn ℝ Set.univ f
  nn : ∀ x, 0 ≤ f x
  tail (x : ℝ) (hx : -1 ≤ x) : f x ≤ b^2 / (x+2)^4
  floor (x : ℝ) : base ≤ d x + m * f x
  step (x z : ℝ) : |d x - d z| ≤
    2*m*(f x + f z - 2*f (tilted x z b)) + 42*b

namespace Tram
variable {f d : ℝ → ℝ} {m base b : ℝ} (T : Tram f d m base b)

include T in
private lemma lowerSlope {x y : ℝ} (h : x ≤ y) :
    f x - f y ≤ (y-x) * f (x-1) := by
  let r := y-x+1
  have hr : 0 < r := by cash
  have hf := T.convex.2 (Set.mem_univ (x-1)) (Set.mem_univ y)
    (by cash : 0 ≤ (y-x)/r) (by cash : 0 ≤ 1/r) (by cash)
  simp only [smul_eq_mul] at hf
  rw [show (y-x)/r*(x-1)+1/r*y = x by cash] at hf
  cash only [hf,h,T.nn x]

private lemma bend {k N : ℝ} (hk : 2 ≤ k) (hk' : k ≤ N)
    (pos : 0 < b) (small : b ≤ 1) :
    let x := N/(k-1)-1
    let y := N/k-1
    let z := N/(k+1)-1
    y ≤ tilted x z b ∧
      b * ((tilted x z b - y) * k^2) ≤ 3 * (y+1)^2 := by
  intro x y z
  have hw : 1 ≤ y+1 := by cash
  let r := k^2 / ((k-1)*(k+1))
  have r0 : 0 ≤ r := by cash
  have r2 : r ≤ 2 := by cash
  have hk₀ : 0 < k := by cash
  have iden : b * ((tilted x z b - y) * k^2) =
      b * ((y+1)*r) + (y+1)^2 * (r/2)^2 := by
    have hk₁ : 0 < k - 1 := by cash
    unfold tilted x y z r
    field_simp
    ring
  have w0 : 0 ≤ y+1 := by cash
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hk₀)
    apply nonneg_of_mul_nonneg_right _ pos
    rw [iden]
    positivity
  · rw [iden]
    calc
      _ ≤ 1 * ((y+1)^2 * 2) + (y+1)^2 * (2/2)^2 := by
        have : y+1 ≤ (y+1)^2 := by cash -zeta only [hw]
        gcongr
      _ = _ := by ring

include T

private lemma middle {k N : ℝ} (hk : 2 ≤ k) (hk' : k ≤ N) (hN : m ≤ N^2) :
    let x := N/(k-1)-1
    let y := N/k-1
    let z := N/(k+1)-1
    m * (f y - f (tilted x z b)) ≤ 3*b := by
  intro x y z
  obtain ⟨ha,hb⟩ : y ≤ tilted x z b ∧ b * ((tilted x z b-y)*k^2) ≤ 3 * (y+1)^2 :=
    bend hk hk' T.pos T.small
  have hy : 0 ≤ y := by cash
  have hm : 0 ≤ m := by cash only [T.many]
  have ht := T.tail (y-1) (by cash)
  rw [show y-1+2 = y+1 by ring] at ht
  have pos := T.pos
  calc
    _ ≤ m * ((tilted x z b - y) * f (y-1)) :=
      mul_le_mul_of_nonneg_left (T.lowerSlope ha) hm
    _ ≤ N^2 * ((tilted x z b - y) * (b^2/(y+1)^4)) := by
      have : 0 ≤ tilted x z b - y := sub_nonneg.mpr ha
      gcongr
      exact mul_nonneg this (T.nn _)
    _ = (b*((tilted x z b-y)*k^2)) * (b/(y+1)^2) := by
      rw [show N = k*(y+1) by cash]
      field_simp
    _ ≤ (3*(y+1)^2) * (b/(y+1)^2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

private lemma ride {k N : ℝ} (hk : 2 ≤ k) (hk' : k ≤ N) (hN : m ≤ N^2) :
    let x := N/(k-1)-1
    let y := N/k-1
    let z := N/(k+1)-1
    min (d x) (d y) + 2*m*(f y - f x) ≤
      min (d y) (d z) + 2*m*(f z - f y) + 54*b := by
  intro x y z
  have h : min (d x) (d y) ≤ min (d y) (d z) + |d x - d z| := by
    rw [← min_add_add_right]
    exact le_min ((min_le_right ..).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((min_le_left ..).trans (sub_le_iff_le_add'.mp (le_abs_self _)))
  have hm : m * (f y - f (tilted x z b)) ≤ 3*b := T.middle hk hk' hN
  linarith only [T.step x z, hm, h]

private lemma far {N x : ℝ} (h : 2 ≤ N) (hN : m ≤ N^2) (hx : N/2 - 1 ≤ x) :
    m * f x ≤ 4*b := by
  have pos := T.pos
  have q : 1 ≤ x+2 := by cash
  calc
    _ ≤ (4 * (x+2)^4) * (b^2 / (x+2)^4) := by
      apply mul_le_mul _ (T.tail x (by cash)) (T.nn _) (by positivity)
      calc
        m ≤ N^2 := hN
        _ ≤ 4*(x+2)^2 := by cash
        _ ≤ _ := by gcongr; decide
    _ = 4*b^2 := by field_simp
    _ ≤ 4*b := by cash only [pos,T.small]

private lemma track {N : ℝ} (h : 2 ≤ N) (hN : m ≤ N^2)
    (i : ℕ) (hi : (i : ℝ) + 1 ≤ N) :
    let x := N/(i+1)-1
    let y := N/(i+2)-1
    base ≤ min (d x) (d y) + 2*m*(f y - f x) + (12+54*i)*b := by
  induction i with
  | zero =>
    intro x y
    have hx : N/2-1 ≤ x := by unfold x; norm_num; cash
    have hy : N/2-1 ≤ y := by simp [y]
    have hd : base - 4*b ≤ min (d x) (d y) := by
      apply le_min
      · linarith only [T.floor x,T.far h hN hx]
      · linarith only [T.floor y,T.far h hN hy]
    rw [Nat.cast_zero]
    linarith only [hd,T.far h hN hx,mul_nonneg (zero_le_one.trans T.many) (T.nn y)]
  | succ i ih =>
    rw [Nat.cast_succ] at hi ⊢
    let k := (i:ℝ)+2
    have t := T.ride (k := k) (by unfold k; exact le_add_of_nonneg_left (by positivity))
      (by cash) hN
    specialize ih (by cash)
    rw [show (i:ℝ)+1 = k-1 by unfold k; ring] at ih
    rw [show (i:ℝ)+1+1 = k by unfold k; ring,
      show (i:ℝ)+1+2 = k+1 by unfold k; ring]
    dsimp only [k] at t ih ⊢
    linarith only [t,ih]

theorem arrive : base ≤ d 0 + 130 * b * √m := by
  let i := ⌈√m⌉₊
  have hlo : √m ≤ i := Nat.le_ceil _
  have hhi : (i : ℝ) < √m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm := T.many
  have h1 : 1 ≤ √m := by cash only [hm]
  let x := 1/((i:ℝ)+1)
  have hx : 0 ≤ x := by unfold x; positivity
  have t := T.track (N := (i:ℝ)+2) (by linarith) (by cash only [hm,hlo]) i (by linarith)
  rw [div_self (by positivity), sub_self, show ((i:ℝ)+2)/(i+1)-1 = x by unfold x; field_simp; ring] at t
  dsimp only at t
  have ht : f 0 - f x ≤ x * b := by
    have h := T.lowerSlope hx
    rw [sub_zero] at h
    apply h.trans
    gcongr
    apply (T.tail _ (by norm_num)).trans
    norm_num
    cash only [T.pos,T.small]
  have e : m * (f 0 - f x) ≤ b * √m := by
    apply (mul_le_mul_of_nonneg_left ht (by linarith)).trans
    rw [← mul_assoc, mul_comm b]
    apply mul_le_mul_of_nonneg_right _ T.pos.le
    unfold x
    cash only [hm,hlo]
  have u : (12 + 54 * (i:ℝ)) * b ≤ 128 * b * √m := by
    cash only [T.pos,h1,hhi]
  linarith only [t,e,u,min_le_right (d x) (d 0)]

end Tram
end OAI.NumberTheory.BSD.C02.Contact

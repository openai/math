module

public import OAI.NumberTheory.EllipticRank.Geo.Defect
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Shape

open Hue
open scoped Stage
variable {p : Stage} (s : Shape p)

/-- Multiplicity at a shape. -/
def lanes : ℕ := 2^(s.bits + 4*p.cat)

/-- Scaled nominal mass of the repeated box in the design. -/
def price := (s.lanes : ℝ) * s.B^p.e.d / s.P^(p.e.d+8)

theorem lanes_pos : 0 < s.lanes := pow_pos (by decide) _
@[scoped lcash_rule] theorem lanes_rule : 0 < (s.lanes : ℝ) := by exact_mod_cast s.lanes_pos

theorem price_pos : 0 < s.price :=
  div_pos (mul_pos s.lanes_rule (pow_pos s.B_pos _)) (pow_pos s.P_pos _)

variable (t : Shape p)

def toll (i : Hue) (k : ℕ) :=
  p.x k * (s.erase i).defect / (t.P * s.B)

def tax (i : Hue) (k : ℕ) :=
  p.q (s.n i) * p.x k / t.P

namespace Move

variable {s t : Shape p} {i : Hue} {k : ℕ} (h : s.Move t i k)
include h

theorem lanes : t.lanes = s.lanes * 2^k := by
  unfold Shape.lanes
  rw [h.bits, add_right_comm, pow_add _ (_+_)]

theorem ratio :
    t.price / s.price = (2:ℝ)^k * (t.B/s.B)^p.e.d * (s.P/t.P)^(p.e.d+8) := by
  unfold price
  rw [h.lanes, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, div_pow]
  have := s.lanes_rule.ne'
  field_simp

theorem one_toll :
    1 - s.toll t i k = p.q k * (t.B/s.B) * (s.P/t.P) := by
  rw [toll, ←h.reciprocity]
  field_simp [s.B_pos.ne',t.P_pos.ne']
  ring

theorem one_tax :
    1 - s.tax t i k = s.P/t.P := by
  rw [tax, show _ = t.P-s.P from (eq_sub_of_add_eq' h.P_eq.symm)]
  field_simp [t.P_pos.ne']
  ring

/-- Price changes by a defect loss and a residual-exponent loss. -/
theorem ratio_toll :
    t.price / s.price = (1 - s.toll t i k)^p.e.d * (1 - s.tax t i k)^8 := by
  rw [h.one_toll, h.one_tax, h.ratio, mul_pow, mul_pow, Stage.q_pow, pow_add]
  ring

theorem toll_01 : s.toll t i k ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold toll; grows
  · rw [← sub_nonneg, h.one_toll]
    grows

theorem tax_01 : s.tax t i k ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold tax; grows
  · rw [← sub_nonneg, h.one_tax]
    grows

theorem price_le : t.price ≤ s.price := by
  rw [← div_le_one s.price_pos, h.ratio_toll]
  obtain ⟨ha,hb⟩ := h.toll_01
  obtain ⟨hc,hd⟩ := h.tax_01
  apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right
  · exact pow_le_one₀ (sub_nonneg.mpr hb) (sub_le_self _ ha)
  · exact pow_nonneg (sub_nonneg.mpr hd) _
  · exact pow_le_one₀ (sub_nonneg.mpr hd) (sub_le_self _ hc)

end Move

private theorem path_loss (n m : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    let loss := 1 - (1-x)^n * (1-y)^m
    loss ≤ n*x + m*y ∧ n*x - (n*x)^2 ≤ loss := by
  obtain ⟨xa,xb⟩ := hx
  obtain ⟨ya,yb⟩ := hy
  have pa := pow_nonneg (sub_nonneg.mpr xb) n
  have pb := pow_le_one₀ (sub_nonneg.mpr xb) (sub_le_self 1 xa) (n:=n)
  have qb := pow_le_one₀ (sub_nonneg.mpr yb) (sub_le_self 1 ya) (n:=m)
  have f : 1 - n*x ≤ (1-x)^n := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -x by cash) n
  have g : 1 - m*y ≤ (1-y)^m := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -y by cash) m
  constructor
  · cash
  · have b : (1-x)^n * (1+n*x) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by cash) n) pa).trans
      rw [←mul_pow]
      apply pow_le_one₀ <;> cash
    cash

namespace Move

variable {s t : Shape p} {i : Hue} {k : ℕ} (h : s.Move t i k)
include h

theorem loss :
    1 - t.price / s.price ≤ p.e.d * s.toll t i k + 8 * s.tax t i k ∧
    p.e.d * s.toll t i k - (p.e.d * s.toll t i k)^2 ≤ 1 - t.price / s.price := by
  rw [h.ratio_toll]
  have z := path_loss p.e.d 8 _ _ h.toll_01 h.tax_01
  norm_num only [Nat.cast_ofNat] at z
  exact z

theorem one_loss (hk : k = 1) :
    1 - t.price / s.price ≤ 1 / p.N^138 := by
  apply h.loss.1.trans
  subst k
  grows unfold [toll,tax]

theorem clear_loss (hi : i ≠ fog) (h₀ : s.n fog = 0) :
    1 - t.price / s.price ≤ 1 / p.N^59 := by
  apply h.loss.1.trans
  have hm : k ≤ p.marker :=
    (Nat.le_add_left _ _).trans (h.le.trans (p.full_mark hi))
  have hd := (s.erase i).clear_bound (by rw [s.erase_off i fog (Ne.symm hi), h₀])
  grows [hm,hd] unfold [toll,tax]

theorem fog_loss (hi : i = fog) :
    1 - t.price / s.price ≤ 100000 / p.N^40 := by
  subst i
  apply h.loss.1.trans
  grows [h.k_le, (s.erase fog).clear_bound s.erase_fog] unfold [toll,tax]

/-- For a fog move, leading loss from `pair` (the interaction in clear
defect), with precision beyond signal order. -/
theorem fog_lead (hi : i = fog) :
    |1 - t.price / s.price - p.e.d * (p.path k * (s.erase fog).pair / 4)| ≤ 1/p.N^44 := by
  subst i
  have hk := h.k_le
  have hd := (s.erase fog).clear_bound s.erase_fog
  have herr : (p.e.d * s.toll t fog k)^2 ≤ 1/p.N^58 := by grows [hk,hd] unfold [toll]
  have he : 8 * s.tax t fog k ≤ 1/p.N^58 := by grows [hk] unfold [tax]
  have hl : |1 - t.price / s.price - p.e.d * s.toll t fog k| ≤ 1/p.N^58 := by
    cash only [herr,he,h.loss]
  have hv : |4 - t.P*s.B| ≤ 1/p.N^58 := by
    rw [show 4-t.P*s.B = -((t.P-2)*s.B+2*(s.B-2)) by ring]
    grows [t.P_tight,s.B_tight]
  have hd' : |(s.erase fog).defect - (s.erase fog).pair| ≤ 2/p.N^186 :=
    ((s.erase fog).clear_close s.erase_fog).1
  have hn : |p.x k * (s.erase fog).defect - p.path k * (s.erase fog).pair| ≤ 20/p.N^246 := by
    rw [← sub_add_sub_cancel _ (p.path k * (s.erase fog).defect), ← sub_mul, ← mul_sub]
    grows [hk,hd,hd',p.x_close k hk]
  have hu : |s.toll t fog k - p.path k * (s.erase fog).pair / 4| ≤ 1/p.N^245 := by
    have hq (a b z : ℝ) (hz : z ≠ 0) :
        a/z - b/4 = (a-b)/z + b*(4-z)/(4*z) := by field_simp; ring
    rw [toll,hq _ _ _ (mul_pos t.P_pos s.B_pos).ne']
    grows [hk,hv,hn]
  rw [← sub_add_sub_cancel _ (p.e.d * s.toll t fog k), ← mul_sub]
  grows [hl,hu]

end Move
end Shape
end OAI.NumberTheory.EllipticRank.Geo

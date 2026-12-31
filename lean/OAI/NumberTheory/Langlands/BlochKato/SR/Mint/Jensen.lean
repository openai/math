module

public import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BlochKato.SR.Pool.PoolLaws
import OAI.NumberTheory.Langlands.Concave.Moreau
import OAI.Analysis.Langlands.Age.Score.Kernel
import Mathlib.Tactic.LinearCombination

/-!
# Jensen savings at a mint

Paper 9 SR §46 and §53. Two uses of the concavity after a solar
change: to save on vertical testing by using some prox gap, and
to directly pay for defects.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}
  {B : Mint M μ lab} {f g : Age G}

namespace Mint

/-- Demandable payment density at the interpolation point, using
a solar edit at the first endpoint. -/
def due (B : Mint M μ lab) (f : Age G) (x y : B.X) (t : ℝ) (i : Ω) : ℝ :=
  t*(1-t) * halfDist x y + B.γ f (B.solar f x) (interp x y t) i -
    t * B.γ f (B.solar f x) y i

namespace Keeps

variable (k : B.Keeps)
include k

/-- Expand J against a bounded-support edit, globally. -/
theorem J_eq {m} (hm : B.Backed f m) (x i) :
    (B.P i).J (m i) x =
      f (lab i) * (halfDist (m i) 0 / f (lab i)^2 + halfDist x 0 - B.γ f m x i) := by
  by_cases h : f (lab i) = 0
  · rw [hm.off i h, (k.pool i).zero_left, h, zero_mul]
  · unfold γ Pool.Γ
    rw [sub_sub_cancel, mul_div_cancel₀ _ h]

theorem due_le {s : Ω → ℝ} {h : Concave B.X}
    (hf : Paper M f) (hs : 0 ≤ B.pay f s)
    (hj : B.Jensen s h) {x y} (hx : x ∈ h.dom) (hy : y ∈ h.dom)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    B.pay f (fun i => s i * B.due f x y t i) ≤
      h (interp x y t) - ((1-t)*h x + t*h y) := by
  let C := (1-t) * halfDist x 0 + t * halfDist y 0 -
    halfDist (interp x y t) 0 - t*(1-t) * halfDist x y
  have hc : 0 ≤ C := by
    unfold C halfDist
    linear_combination dist_interp_sq_le x y 0 ht ht' / 2
  let j (z) := B.bill.toLinearMap (fun i => s i * (B.P i).J (B.solar f x i) z)
  have hid : (1-t) * j x + t * j y - j (interp x y t) =
      B.pay f (fun i => s i * B.due f x y t i) + C * B.pay f s := by
    simp only [j, pay_def, k.J_eq (k.solar_backed hf x)]
    gather_meter
    congr 1
    funext i
    rcases (hf.point (lab i)).eq_or_lt with p|p
    · simp [← p]
    · have hz : B.γ f (B.solar f x) x i = 0 := (k.pool i).Γ_self p x
      rw [hz]
      unfold due C
      ring
  have hy' : (1-t)*(h x + j x) + t*(h y + j y) ≤
      h (interp x y t) + j (interp x y t) := hj hf x x hx y hy t ht ht'
  linear_combination hy' - hid + mul_nonneg hc hs

theorem guard_due (hf : Paper M f) (x y t) : Guarded (B.here f) (B.due f x y t) :=
  ((Guarded.const _).add (k.guard_γ (k.solar_backed hf x) _)).sub
    ((k.guard_γ (k.solar_backed hf x) y).const_mul _)

end Keeps

namespace Law

variable (k : B.Law)
include k

private theorem rebate (hf : Paper M f) {x y}
    (hx : x ∈ B.d.h.dom) (hy : y ∈ B.d.h.dom) :
    B.pay f (fun i => (B.due f x y (1/2) i + B.due f y x (1/2) i)/2) ≤
      B.d.h (interp x y (1/2)) - (B.d.h x + B.d.h y)/2 := by
  have h (a b) (ha : a ∈ B.d.h.dom) (hb : b ∈ B.d.h.dom) :=
    k.toKeeps.due_le hf (by rw [k.toKeeps.pay_one]; exact Age.H_nonneg hf.nonneg)
      k.jensen_h ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have h₁ := h x y hx hy
  have h₂ := h y x hy hx
  have hm := interp_one_sub y x (1/2)
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at hm
  rw [hm] at h₂
  have hd := div_le_div_of_nonneg_right (add_le_add h₁ h₂) (show (0:ℝ) ≤ 2 by norm_num)
  simp only [one_mul, Gather.add, Gather.div] at hd
  exact hd.trans_eq (by ring)

/-- Pay for all midpoint defects. -/
theorem pay (hf : Paper M f) {x y} (hx : x ∈ B.d.dom) (hy : y ∈ B.d.dom)
    {c : ℝ} (hc : 0 ≤ c) (hr : ∀ z, f z ≠ 0 → -c ≤ M.r f z) :
    let m := B.solar f x
    let n := B.solar f y;
    -c * (B.d.h (interp x y (1/2)) - (B.d.h x + B.d.h y)/2) ≤
      B.save f m n + B.pay f (fun i => -c * B.γ f (B.mid m n) (interp x y (1/2)) i) := by
  intro m n
  refine (mul_le_mul_of_nonpos_left (k.rebate hf hx.1 hy.1) (neg_nonpos.mpr hc)).trans ?_
  unfold save
  gather_meter
  have a := k.toKeeps
  have gm := a.solar_backed hf x
  have gn := a.solar_backed hf y
  have gb := k.backed hf (k.mid hf (k.solar hf x hx) (k.solar hf y hy))
  have gl := (((a.guard_due hf x y (1/2)).add (a.guard_due hf y x (1/2))).div_const 2).const_mul (-c)
  have gs := (hf.guard (B.pos f) (M.continuous_r f)).mul (a.guard_defect gm gn)
  let t := a.meter hf
  refine (t.read gl).le (t.read (gs.add ((a.guard_γ gb _).const_mul (-c)))) ?_
  filter_upwards [B.pos f] with i hi
  have hr' := mul_le_mul_of_nonneg_right (hr _ hi.ne')
    ((B.P i).defect_nonneg (f (lab i)) (B.solar f x i) (B.solar f y i))
  have hs :
      B.γ f (B.mid (B.solar f x) (B.solar f y)) (interp x y (1/2)) i +
      (B.P i).defect (f (lab i)) (B.solar f x i) (B.solar f y i) ≤
      (B.due f x y (1/2) i + B.due f y x (1/2) i)/2 := by
    have hm := interp_one_sub y x (1/2)
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at hm
    simp only [due, hm, halfDist, dist_comm y x, γ, Mint.mid, Mint.solar]
    let u := (B.P i).S (f (lab i))
    have p := k.pool i
    have hxy := p.Γ_mixed hi (u x) (u y) x y
    unfold u at hxy
    rw [p.Γ_self hi x, p.Γ_self hi y] at hxy
    linear_combination p.mid_Γ hi ((B.P i).S (f (lab i)) x) ((B.P i).S (f (lab i)) y)
      (interp x y (1/2)) + hxy / 4 + sq_nonneg
      (dist ((B.P i).S (f (lab i)) x) ((B.P i).S (f (lab i)) y)/f (lab i) - dist x y) / 8
  linear_combination hr' + c * hs

/-- With a vertical proximal q, the amount that can be claimed
in addition to the q-vs-z test. -/
theorem vertical (hf : Paper M f) {b : ℝ} (hb : 0 < b) (x) {z} (hz : z ∈ B.d.v.dom) :
    let q := B.d.v.prox b x
    b * B.pay f (fun i => Age.u (lab i) * (halfDist q z - B.γ f (B.solar f q) z i)) ≤
      b * (B.d.v.M b x - B.d.v z) + halfDist x z - halfDist q z := by
  intro q
  let D := halfDist q z
  let V := B.pay f (fun i => Age.u (lab i) * (halfDist q z - B.γ f (B.solar f q) z i))
  let C := D * B.pay f (fun i => Age.u (lab i))
  have hq : q ∈ B.d.v.dom := B.d.v.prox_mem hb _
  have hgap (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      t * (V - t * C) ≤ B.d.v (interp q z t) - ((1-t)*B.d.v q + t*B.d.v z) := by
    have a := k.toKeeps
    refine LE.le.trans ?_ (a.due_le hf (by rw [a.pay_u]; exact Age.V_nonneg hf.nonneg)
      k.jensen_v hq hz ht.le ht')
    have hu := hf.guard (B.pos f) Age.continuous_u
    have h₀ : 0 ≤ B.pay f (fun i => Age.u (lab i) * B.γ f (B.solar f q) (interp q z t) i) :=
      a.pay_nonneg hf (hu.mul (a.guard_γ (a.solar_backed hf q) _))
        ((B.pos f).mono fun i hi => mul_nonneg (Age.u_pos _).le ((a.pool i).Γ_nonneg hi ..))
    refine (le_add_of_nonneg_right h₀).trans_eq ?_
    unfold V C D due
    gather_meter
    congr 1
    funext i
    ring
  have he : b * (B.d.v.M b x - B.d.v q) = -halfDist x q := by
    rw [B.d.v.M_eq hb]
    unfold q halfDist
    field_simp
    ring
  have hprox (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      b * (V - t * C) - t * D ≤
        b * (B.d.v.M b x - B.d.v z) + halfDist x z - halfDist q z := by
    have htz := B.d.v.concave.1 hq hz ht.le ht'
    have h₁ : b * (B.d.v (interp q z t) - B.d.v.M b x) ≤ halfDist x (interp q z t) := by
      rw [← le_div_iff₀' hb, halfDist, div_div]
      linear_combination B.d.v.le_M hb x htz
    have h₂ : halfDist x (interp q z t) ≤
        (1-t)*halfDist x q + t*halfDist x z - t*(1-t)*halfDist q z := by
      rw [halfDist_comm x q, halfDist_comm x z, halfDist_comm x]
      unfold halfDist
      linear_combination dist_interp_sq_le q z x ht.le ht' / 2
    apply le_of_mul_le_mul_left _ ht
    unfold D
    linear_combination b * hgap t ht ht' + h₁ + h₂ + (1-t)*he
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (((h0.mul_const C).const_sub V).const_mul b).sub (h0.mul_const D)
  rw [zero_mul, zero_mul, sub_zero, sub_zero] at h
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin, h0.eventually (ge_mem_nhds zero_lt_one)] using hprox

end Law
end Mint
end OAI.NumberTheory.Langlands.BlochKato.SR

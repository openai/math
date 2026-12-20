module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Defs

import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap

/-! Geometry in shrinking chambers.

* A normalized fit criterion guarantees strict legality.
* A single multiplicative lower factor, independent of widths, lets us
  squeeze the occupation fraction at all frequencies and ages.
* Interior choices of amplitudes for rectangles eventually meet both
  the through-box price and the direct pack constraints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired
open Filter Topology Cones

/-- Fit criterion for a pair of normalized physical widths. -/
structure Balance (x y : ℝ) : Prop where
  left : 0 < x
  right : 0 < y
  add_le_mul : x+y ≤ x*y

lemma Balance.harm {x y} (h : Balance x y) : 1 ≤ harm x y :=
  (le_div_iff₀ (add_pos h.left h.right)).mpr (by simpa using h.add_le_mul)

namespace Chamber
variable (k : Chamber)

abbrev price : Price := .const k.e k.B.nuHi

lemma valid : k.price.Valid k.B.band := Price.valid_const le_rfl

/-- Squeeze factor for occupation. -/
def press : ℝ := (k.e - k.B.nuHi * k.B.h) / (k.B.nuHi * k.s)

namespace Good
variable {k} (g : k.Good)
include g

lemma c_le_exp_mul {t} (ht : t ∈ k.B.cc) : k.c ≤ Real.exp t * k.s :=
  g.scale.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.1) g.s_pos'.le)

lemma c_le_nuHi_mul : k.c ≤ k.B.nuHi * k.s :=
  g.c_le_exp_mul Band.hi_mem_cc

lemma press_pos : 0 < k.press := div_pos g.low_pos (mul_pos k.B.nuHi_pos g.s_pos')

variable {x y : ℝ} (h : Balance x y)
include h

lemma lower_cap {t} (ht : t ∈ k.B.cc) :
    k.c * harm x y ≤ cap (k.s * x) (k.c * y) t := by
  rw [← harm_mul, cap, ← mul_assoc]
  exact harm_mono (mul_pos g.c_pos' h.left) (mul_pos g.c_pos' h.right)
    (mul_le_mul_of_nonneg_right (g.c_le_exp_mul ht) h.left.le) le_rfl

lemma upper_cap {t} (ht : t ∈ k.B.cc) :
    cap (k.s * x) (k.c * y) t ≤ k.B.nuHi * k.s * harm x y := by
  rw [← harm_mul, cap, ← mul_assoc]
  apply harm_mono (mul_pos (mul_pos (Real.exp_pos _) g.s_pos') h.left)
      (mul_pos g.c_pos' h.right)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) g.s_pos'.le)
      h.left.le
  · exact mul_le_mul_of_nonneg_right g.c_le_nuHi_mul h.right.le

lemma legal {t} (ht : t ∈ k.B.cc) :
    k.e < cap (k.s * x) (k.c * y) t :=
  g.level.trans_le ((le_mul_of_one_le_right g.c_pos'.le h.harm).trans
    (g.lower_cap h ht))

lemma lower_frac {z} (hz : z ∈ k.B.cell.closed) :
    k.press * ((x+y)/(x*y)) ≤ k.price.frac (k.s * x) (k.c * y) z := by
  have qlow : k.e - k.B.nuHi * k.B.h ≤ k.price.q z :=
    (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hz.2.2 k.B.nuHi_pos.le) _).trans (le_max_left ..)
  have qhi : k.price.q z ≤ k.e :=
    max_le (sub_le_self _ (mul_nonneg k.B.nuHi_pos.le hz.2.1)) g.level_pos.le
  have pos : 0 < cap (k.s*x) (k.c*y) z.1 :=
    g.level_pos.trans (g.legal h hz.1)
  rw [Price.frac, min_eq_right ((div_le_one pos).mpr (qhi.trans (g.legal h hz.1).le))]
  rw [press, ← inv_div (x * y), ← div_eq_mul_inv, div_div]
  exact div_le_div₀ (le_max_right ..) qlow pos (g.upper_cap h hz.1)

lemma upper_frac {z} (hz : z ∈ k.B.cell.closed) :
    k.price.frac (k.s * x) (k.c * y) z ≤ (x+y)/(x*y) := by
  have qhi : k.price.q z ≤ k.c :=
    max_le ((sub_le_self _ (mul_nonneg k.B.nuHi_pos.le hz.2.1)).trans g.level.le)
      g.c_pos'.le
  rw [← inv_div (x*y), ← one_div, ← mul_div_mul_left _ _ g.c_pos'.ne', mul_one]
  exact (min_le_right ..).trans
    (div_le_div₀ g.c_pos'.le qhi (mul_pos g.c_pos' (harm_pos h.left h.right))
      (g.lower_cap h hz.1))

end Good

namespace Shrinks
variable {L : Filter ℕ} {K : ℕ → Chamber} (h : Shrinks L K)
include h

lemma press : Tendsto (fun i => (K i).press) L (𝓝 1) := by
  rw [← one_div_one]
  refine (h.low.div h.ratio one_ne_zero).congr' ?_
  filter_upwards [h.good] with i g
  exact div_div_div_cancel_right₀ g.c_pos'.ne' _ _

lemma paid {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hs : α + β < 1) :
    ∀ᶠ i in L, Single.Paid (K i).price ((K i).s * α) ((K i).c * β) (K i).B := by
  filter_upwards [h.good, h.press.eventually (lt_mem_nhds hs)] with i g p
  refine
    { y_nonneg := mul_nonneg g.s_pos'.le ha
      z_nonneg := mul_nonneg g.c_pos'.le hb
      le := ?_ }
  intro t ht
  rw [← mul_assoc]
  have low := (le_div_iff₀' (mul_pos (K i).B.nuHi_pos g.s_pos')).mp p.le
  rw [mul_add] at low
  exact le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ht.2) g.s_pos'.le) ha)
    (mul_le_mul_of_nonneg_right g.c_le_nuHi_mul hb)) low

lemma pack {x y : ℝ} (b : Balance x y) {Λ : Type*} (sites : Finset Λ)
    {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hs : α + β < 1) (hle : α ≤ x / 2)
    (cost : sites.card * α < x+y) :
    ∀ᶠ i in L, Single.Pack (K i).B.band ((K i).s * x) ((K i).c * y) 0 sites
      (fun _ => (K i).s * α) (fun _ => (K i).c * β) := by
  have r := h.ratio.mul_const ((sites.card : ℝ) * α)
  rw [one_mul] at r
  filter_upwards [h.good, h.paid ha hb hs, r.eventually (gt_mem_nhds cost)]
    with i g p l
  refine
    { d_nonneg := le_rfl
      d_le := (half_pos (mul_pos g.s_pos' b.left)).le
      y_nonneg := fun _ _ => p.y_nonneg
      y_le := fun _ _ => by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hle g.s_pos'.le
      z_nonneg := fun _ _ => p.z_nonneg
      small := ?_
      total := ?_ }
  · intro t ht _ _
    rw [sub_zero]
    exact (p.le t ht).trans ((sub_le_self _
      (mul_nonneg (K i).B.nuHi_pos.le (K i).B.h_nonneg)).trans (g.legal b ht).le)
  · intro t ht
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm (sites.card : ℝ),
        ← mul_assoc, sub_zero, ← mul_assoc (Real.exp t) _ x]
    have q : (K i).B.nuHi * (K i).s * (sites.card * α) ≤ (K i).c * (x+y) := by
      rw [← div_le_iff₀' g.c_pos', ← div_mul_eq_mul_div]
      exact l.le
    apply le_trans _ (le_trans q _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) g.s_pos'.le) (by positivity)
    · rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (g.c_le_exp_mul ht) b.left.le) le_rfl

end Shrinks

/-- A fixed finite set of sites suffices to approximate the limiting
fraction of a single cone by rectangles. -/
lemma Shrinks.amplitudes
    (Λ : Type*) [Infinite Λ] {L : Filter ℕ} {K : ℕ → Chamber}
    (h : Shrinks L K) {x y t : ℝ} (b : Balance x y)
    (ht : t < (x+y)/(x*y)) :
    ∃ (α β : ℝ) (sites : Finset Λ),
      0 < α ∧ α ≤ x ∧ 0 < β ∧ β ≤ y ∧ sites.Nonempty ∧
      t < sites.card * (α / x * (β / y)) ∧
      ∀ᶠ i in L, Single.Paid (K i).price ((K i).s * α) ((K i).c * β) (K i).B ∧
        Single.Pack (K i).B.band ((K i).s * x) ((K i).c * y) 0 sites
          (fun _ => (K i).s * α) (fun _ => (K i).c * β) := by
  rw [lt_div_iff₀ (mul_pos b.left b.right)] at ht
  obtain ⟨m,hmin,hm⟩ := exists_between (max_lt (add_pos b.left b.right) ht)
  obtain ⟨m0, tm⟩ := max_lt_iff.mp hmin
  obtain ⟨β,hbmin,hb⟩ :=
    exists_between (max_lt zero_lt_one ((div_lt_one m0).mpr tm))
  obtain ⟨b0,tb⟩ := max_lt_iff.mp hbmin
  rw [div_lt_iff₀' m0] at tb
  have small : Tendsto (fun n : ℕ => m / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n, npos, ax, ab⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((small.eventually (gt_mem_nhds (half_pos b.left))).and
      (small.eventually (gt_mem_nhds (sub_pos.mpr hb))))).exists
  let α := m / n
  have a0 : 0 < α := div_pos m0 (by positivity)
  have sum : α + β < 1 := lt_sub_iff_add_lt.mp ab
  obtain ⟨s,card⟩ := Infinite.exists_subset_card_eq Λ n
  have e : s.card * α = m := by
    rw [card]
    unfold α
    field_simp
  have cost : s.card * α < x+y := e.trans_lt hm
  refine ⟨α, β, s, a0, ax.le.trans (half_le_self b.left.le), b0,
    hb.le.trans (b.harm.trans (harm_lt_right b.left b.right).le),
    Finset.card_pos.mp (card.symm ▸ npos), ?_, ?_⟩
  · rw [div_mul_div_comm, ← mul_div_assoc, ← mul_assoc, e]
    exact (lt_div_iff₀ (mul_pos b.left b.right)).mpr tb
  · exact (h.paid a0.le b0.le sum).and (h.pack b s a0.le b0.le sum ax.le cost)

end Chamber
end OAI.NumberTheory.BSD.RADCOM.Paired

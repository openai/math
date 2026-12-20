module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.PriceDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-! Regular profiles and exhaustion from elementary kernel-price laws. -/

public section

open Set Filter
open scoped Topology
open OAI.NumberTheory.BSD.RADCOM.Profile

namespace OAI.NumberTheory.BSD.RADCOM.KernelPrice

variable {G : QGroup}


lemma regular_congr {k k' : KernelPrice G}
    (he : ∀ ⦃P : Profile G⦄, P.Lsc → ∀ w, k.cost w P = k'.cost w P) {P : Profile G} :
    k.Regular P ↔ k'.Regular P := by
  constructor
  · intro h
    refine ⟨h.lsc, fun w => ?_⟩
    rw [← he h.lsc]
    exact h.finite w
  · intro h
    refine ⟨h.lsc, fun w => ?_⟩
    rw [he h.lsc]
    exact h.finite w

lemma basic_congr {k k' : KernelPrice G} [hk : k.Basic]
    (he : ∀ ⦃P : Profile G⦄, P.Lsc → ∀ w, k.cost w P = k'.cost w P) : k'.Basic where
  nonneg hp w := by rw [← he hp]; exact Basic.nonneg hp w
  eq_zero hp _ hw := by rw [← he hp]; exact Basic.eq_zero hp hw
  zero w := by rw [← he lsc_zero]; exact Basic.zero _
  lower hp w := by rw [← he hp]; exact Basic.lower hp w
  rt hp w z := by rw [← he hp, ← he (hp.rt z)]; exact Basic.rt hp w z
  ltv hp w z := by rw [← he hp, ← he (hp.ltv z)]; exact Basic.ltv hp w z
  scale hp w _ hr := by rw [← he hp, ← he (hp.scale _)]; exact Basic.scale hp w hr
  regular hp _ hw hc := by
    rw [← he hp] at hc
    exact (regular_congr he).mp (Basic.regular hp hw hc)
  regular_sup := by
    intro _ _
    simp only [← regular_congr he]
    exact Basic.regular_sup
  regular_inf := by
    intro _ _
    simp only [← regular_congr he]
    exact Basic.regular_inf
  exists_thin ε h := by
    simp only [← regular_congr he]
    exact Basic.exists_thin ε h

variable (k : KernelPrice G) [k.Basic]

lemma regular_zero : k.Regular 0 :=
  ⟨lsc_zero, fun w => by rw [Basic.zero]; exact EReal.zero_ne_top⟩

variable {k} {P Q : Profile G}

namespace Regular

lemma sup (h : k.Regular P) (h' : k.Regular Q) : k.Regular (P ⊔ Q) := Basic.regular_sup h h'
lemma inf (h : k.Regular P) (h' : k.Regular Q) : k.Regular (P ⊓ Q) := Basic.regular_inf h h'

omit [k.Basic] in
private lemma ne_top_mul (h : k.Regular P) (w : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ↑a * k.cost w P ≠ ⊤ := by
  rw [EReal.mul_ne_top]
  exact ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.mpr ha),
    .inl (EReal.coe_ne_top _), .inr (h.finite w)⟩

lemma rt (h : k.Regular P) (z : Z G) : k.Regular (P.rt z) := by
  refine ⟨h.lsc.rt z, fun w => ?_⟩
  rw [Basic.rt h.lsc]
  exact h.ne_top_mul w z.R_pos.le

lemma ltv (h : k.Regular P) (z : Z G) : k.Regular (P.ltv z) := by
  refine ⟨h.lsc.ltv z, fun w => ?_⟩
  rw [Basic.ltv h.lsc]
  exact h.ne_top_mul w z.R_pos.le

lemma scale (h : k.Regular P) (a : ℝ) : k.Regular (P.scale a) := by
  rcases le_or_gt a 0 with ha|ha
  · have hz : P.scale a = 0 := by ext; simp [scale_apply, max_eq_left ha]
    rw [hz]
    exact regular_zero _
  · refine ⟨h.lsc.scale a, fun w => ?_⟩
    rw [← mul_div_cancel₀ w ha.ne', Basic.scale h.lsc _ ha]
    exact h.ne_top_mul _ (sq_nonneg _)

end Regular

variable (k)

lemma layerable : Layerable k.Regular where
  sup := by intro _ _; exact Basic.regular_sup
  inf := by intro _ _; exact Basic.regular_inf
  bump z U hU h δ hh hd := by
    obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    obtain ⟨P, hP, hm, ht⟩ := Basic.exists_thin (k := k) _ (half_pos hr)
    have hhP : 0 < P.height := by
      refine lt_of_le_of_ne P.height_nonneg (Ne.symm ?_)
      rw [Ne, Profile.height_eq_zero]
      intro h0
      simp [h0] at hm
    let c := (h+δ) / P.height
    have hc : 0 < c := div_pos (add_pos hh hd) hhP
    have he : c * P.height = h+δ := div_mul_cancel₀ _ hhP.ne'
    have hsup : h / c < P.height := by
      rw [div_lt_iff₀' hc, he]
      exact lt_add_of_pos_right _ hd
    obtain ⟨x, hx⟩ := (lt_ciSup_iff P.bddAbove).mp hsup
    have hx0 := (div_pos hh hc).trans hx
    let y := x⁻¹ * z
    have hxz : x * y = z := by simp [y]
    have hhP' := (hP.scale c).rt y
    refine ⟨_, hhP', hhP'.lsc, ?_, ?_, ?_⟩
    · intro t ht'
      rw [mem_support, rt_apply, scale_apply_of_nonneg _ hc.le,
        mul_pos_iff_of_pos_left hc] at ht'
      apply hr'
      rw [Metric.mem_closedBall, ← hxz, ← dist_mul_right _ _ y⁻¹, mul_inv_cancel_right]
      calc
        _ ≤ dist (t*y⁻¹) 1 + dist x 1 := dist_triangle_right _ _ _
        _ ≤ r/2 + r/2 := add_le_add (ht.dist_le ht') (ht.dist_le hx0)
        _ = _ := add_halves r
    · rw [height_le_iff]
      intro t
      rw [rt_apply, scale_apply_of_nonneg _ hc.le, ← he]
      exact mul_le_mul_of_nonneg_left (P.le_height _) hc.le
    · rw [rt_apply, ← hxz, mul_inv_cancel_right, scale_apply_of_nonneg _ hc.le]
      exact (div_lt_iff₀' hc).mp hx

lemma exhaust_regular {P : Profile G} (h : P.Lsc) :
    ∃ s, Exhausts s P ∧ ∀ n, k.Regular (s n) :=
  k.layerable.exhaust h

lemma dense_regular : Dense {P : Profile G | k.Regular P} :=
  k.layerable.dense.mono fun _ h => h.1

end OAI.NumberTheory.BSD.RADCOM.KernelPrice

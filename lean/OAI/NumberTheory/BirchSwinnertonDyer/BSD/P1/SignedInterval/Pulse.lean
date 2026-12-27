module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval.Difference
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places
import OAI.NumberTheory.BirchSwinnertonDyer.Test

/-!
# Signed intervals meet the first-difference estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval

open Common Real MeasureTheory Filter
open Set hiding center

structure Pulse (G : Type) where
  t : ℝ
  w : ℝ
  pos : 0 < w
  short : w ≤ log 2
  tag : G
  b : ℝ

namespace Pulse

variable {G : Type} (p : Pulse G)

def interval := Ioo p.t (p.t+p.w)
def coeff := p.b * exp (p.t/2)
def fee := p.b^2 * p.w * log (exp 1 / p.w)

def test := p.coeff • Cheb.box p.tag (-1/2) p.t (p.t+p.w)

def Hit (g : G) (x : ℝ) := g = p.tag ∧ x ∈ p.interval

lemma bv : BVTest p.test := (Cheb.box_BV ..).smul _

lemma width : p.w ≤ 1 := p.short.trans ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))

lemma base_le_fee : p.b^2 * p.w ≤ p.fee := by
  have hw := p.pos
  apply le_mul_of_one_le_right (by positivity)
  rw [log_div (by positivity) hw.ne', log_exp]
  linarith [log_nonpos hw.le p.width]

lemma fee_le_sq : p.fee ≤ p.b^2 := by
  have hw := p.pos
  rw [fee, mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_eq_mul_inv, log_mul (by positivity) (by positivity), log_exp]
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hw)) hw.le
  rw [mul_sub, mul_inv_cancel₀ hw.ne'] at this
  linarith

lemma value {g x} (h : p.Hit g x) : p.test g x = p.b * exp ((p.t-x)/2) := by
  have hx : x ∈ Ioo p.t (p.t+p.w) := h.2
  simp only [test, coeff, Pi.smul_apply, smul_eq_mul, Cheb.box, _root_.ite_eq_left h.1, indicator_of_mem hx]
  rw [mul_assoc, ← exp_add]
  ring_nf

lemma miss {g x} (h : ¬ p.Hit g x) : p.test g x = 0 := by
  simp only [test, Pi.smul_apply, smul_eq_mul, Cheb.box]
  split
  · rw [indicator_of_notMem (fun hx : x ∈ Ioo p.t (p.t+p.w) ↦ h ⟨by assumption,hx⟩), mul_zero]
  · simp

lemma loc {g x} (h : p.test g x ≠ 0) : p.Hit g x := by by_contra hn; exact h (p.miss hn)

private def cost (h : ℝ) : ℝ := p.b^2 * p.w / max h p.w

private lemma min_eq {h : ℝ} (hh : 0 < h) :
    p.b^2 * min h p.w = p.cost h * h := by
  have := p.pos
  unfold cost
  rcases le_total h p.w with l | l
  · rw [min_eq_left l, max_eq_right l, mul_div_cancel_right₀ _ p.pos.ne']
  · rw [min_eq_right l, max_eq_left l, div_mul_cancel₀ _ hh.ne']

@[fun_prop] private lemma cost_cont : Continuous p.cost :=
  continuous_const.div (continuous_id'.max continuous_const)
    (fun _ ↦ (p.pos.trans_le (le_max_right ..)).ne')

private lemma pay : (∫ h in Icc 0 1, p.cost h) = p.fee := by
  have hlo : (∫ h in 0..p.w, p.cost h) = ∫ _h in 0..p.w, p.b^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.pos.le]
    exact fun h hh ↦ by rw [cost, max_eq_right hh.2, mul_div_cancel_right₀ _ p.pos.ne']
  have hhi : (∫ h in p.w..1, p.cost h) = ∫ h in p.w..1, p.b^2 * p.w * h⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.width]
    exact fun h hh ↦ by rw [cost, max_eq_left hh.1, div_eq_mul_inv]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (p.cost_cont.intervalIntegrable 0 p.w) (p.cost_cont.intervalIntegrable p.w 1),
    hlo, intervalIntegral.integral_const, hhi, intervalIntegral.integral_const_mul,
    integral_inv_of_pos p.pos zero_lt_one, fee, log_div (by positivity) p.pos.ne',
    log_div (by positivity) p.pos.ne', log_one, log_exp, smul_eq_mul]
  ring

private def start (d : ℝ) := if 0 ≤ d then p.t+p.w-min |d| p.w else p.t
private def edge (d : ℝ) := (Icc (p.start d) (p.start d + min |d| p.w)).indicator (fun _ ↦ p.b^2)

private lemma edge_nn (d x : ℝ) : 0 ≤ p.edge d x := indicator_nonneg (fun _ _ ↦ sq_nonneg _) x

private lemma edge_int (d : ℝ) : Integrable (p.edge d) :=
  (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc

private lemma edge_sum (d : ℝ) : (∫ x, p.edge d x) = p.b^2 * min |d| p.w := by
  have hw := p.pos
  unfold edge
  rw [integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc_of_le
      (le_add_of_nonneg_right (by positivity)), add_sub_cancel_left, smul_eq_mul, mul_comm]

private lemma edge_bound {g d x} (h : p.Hit g x) (hm : ¬ p.Hit g (x+d)) :
    p.test g x^2 ≤ p.edge d x := by
  rw [edge, indicator_of_mem, p.value h, mul_pow]
  · apply mul_le_of_le_one_right (sq_nonneg _)
    exact pow_le_one₀ (by positivity) (exp_le_one_iff.mpr (by linarith [h.2.1]))
  · have : x+d ∉ Ioo p.t (p.t+p.w) := fun hx ↦ hm ⟨h.1,hx⟩
    obtain ⟨_,l,u⟩ := h
    simp only [start, mem_Icc]
    split
    · rw [abs_of_nonneg (by assumption)]
      have h' : p.t+p.w ≤ x+d := le_of_not_gt (fun e ↦ this ⟨by linarith,e⟩)
      rw [sub_le_comm]
      exact ⟨le_min (by linarith) (by linarith), by linarith⟩
    · rw [abs_of_neg (by linarith)]
      have h' : x+d ≤ p.t := le_of_not_gt (fun e ↦ this ⟨e, by linarith⟩)
      refine ⟨l.le, ?_⟩
      rw [← sub_le_iff_le_add']
      exact le_min (by linarith) (by linarith)

end Pulse

variable {G : Type} {ι : Type*} (s : Finset ι) (p : ι → Pulse G)

def Separate : Prop :=
  (s : Set ι).Pairwise fun i j ↦ (p i).tag = (p j).tag →
    Disjoint (p i).interval (p j).interval

def total := ∑ i ∈ s, (p i).test
def bill := ∑ i ∈ s, (p i).fee

lemma regular : BVTest (total s p) := .sum (fun _ _ ↦ Pulse.bv _)

private def sheet (d x : ℝ) := ∑ i ∈ s, (p i).edge d x
private lemma sheet_nn (d x : ℝ) : 0 ≤ sheet s p d x :=
  Finset.sum_nonneg fun _ _ ↦ Pulse.edge_nn ..

private lemma sheet_int (d : ℝ) : Integrable (sheet s p d) :=
  integrable_finsetSum _ (fun _ _ ↦ Pulse.edge_int ..)

private lemma sheet_sum (d : ℝ) :
    (∫ x, sheet s p d x) = ∑ i ∈ s, (p i).b^2 * min |d| (p i).w := by
  unfold sheet
  rw [integral_finsetSum _ (fun _ _ ↦ Pulse.edge_int ..)]
  simp_rw [Pulse.edge_sum]

namespace Separate
variable {s p} (hs : Separate s p)

include hs

private lemma value {i g x} (hi : i ∈ s) (h : (p i).Hit g x) :
    total s p g x = (p i).test g x := by
  simp only [total, Finset.sum_apply]
  refine Finset.sum_eq_single_of_mem i hi (fun j hj ne ↦ (p j).miss (fun h' ↦ ?_))
  exact disjoint_left.mp (hs hj hi ne (h'.1.symm.trans h.1)) h'.2 h.2

private lemma lift {d x g} (no : ∀ i ∈ s, (p i).Hit g x → ¬ (p i).Hit g (x+d)) :
    total s p g x ^ 2 ≤ sheet s p d x := by
  by_cases h : ∃ i ∈ s, (p i).Hit g x
  · obtain ⟨i,hi,hx⟩ := h
    rw [hs.value hi hx]
    exact ((p i).edge_bound hx (no i hi hx)).trans
      (Finset.single_le_sum (f := fun i ↦ (p i).edge d x)
        (fun _ _ ↦ Pulse.edge_nn ..) hi)
  · push Not at h
    have : total s p g x = 0 := by
      simp only [total, Finset.sum_apply]
      exact Finset.sum_eq_zero fun _ hi ↦ Pulse.miss _ (h _ hi)
    simpa [this] using sheet_nn s p d x

private lemma jump {d : ℝ} (hd : 0 < d) (g : G) (x : ℝ) :
    diff (total s p) d g x ^ 2 ≤ 2 * (sheet s p (-d) (x+d) + sheet s p d x) := by
  simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases no : ∀ i ∈ s, (p i).Hit g x → ¬ (p i).Hit g (x+d)
  · have back : ∀ i ∈ s, (p i).Hit g (x+d) → ¬ (p i).Hit g (x+d+ -d) := by
      rw [add_neg_cancel_right]
      exact fun i hi ha hb ↦ no i hi hb ha
    have sq (u v : ℝ) : (u-v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u+v)]
    refine (sq _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hs.lift back) (le_trans ?_ (hs.lift no))) (by norm_num))
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity)
      (exp_le_one_iff.mpr (by linarith)))
  · push Not at no
    obtain ⟨i,hi,h,k⟩ := no
    rw [hs.value hi k, hs.value hi h, Pulse.value _ h, Pulse.value _ k,
      mul_left_comm (exp _), ← exp_add, show -d/2 + ((p i).t-x)/2 =
        ((p i).t-(x+d))/2 by ring, sub_self, zero_pow (by decide)]
    exact mul_nonneg (by norm_num) (add_nonneg (sheet_nn ..) (sheet_nn ..))

end Separate

variable [Finite G] [Nonempty G]

private lemma account {b : ℝ → ℝ} (hi : Integrable b) {f : G → ℝ → ℝ}
    (h : ∀ g x, f g x ^ 2 ≤ b x) : l2Sq f ≤ ∫ x, b x := by
  let := Fintype.ofFinite G
  rw [l2Sq_def_real, Nat.card_eq_fintype_card, inv_mul_le_iff₀ (by positivity),
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun g _ ↦ integral_mono_of_nonneg
    (.of_forall fun _ ↦ sq_nonneg _) hi (.of_forall (h g))

namespace Separate
variable {s p} (hs : Separate s p)

include hs

lemma size : l2Sq (total s p) ≤ bill s p := by
  calc
    _ ≤ ∫ x, sheet s p 1 x := by
      refine account (sheet_int ..) (fun g x ↦ hs.lift ?_)
      intro i _ h k
      linarith [h.2.1, k.2.2, (p i).width]
    _ ≤ _ := by
      rw [sheet_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_one, min_eq_right (p i).width]
      exact (p i).base_le_fee

lemma permit : Permit (total s p) (bill s p) := by
  refine ⟨regular .., hs.size, fun h ↦ 4 * ∑ i ∈ s, (p i).cost h, ?_, ?_⟩
  · intro h hd _
    rw [div_le_iff₀ hd]
    have hi := (sheet_int s p (-h)).comp_add_right h
    have hj := sheet_int s p h
    calc
      _ ≤ ∫ x, 2 * (sheet s p (-h) (x+h) + sheet s p h x) :=
        account ((hi.add hj).const_mul _) (hs.jump hd)
      _ = _ := by
        rw [integral_const_mul, integral_add hi hj, integral_add_right_eq_self, sheet_sum, sheet_sum]
        simp_rw [abs_neg, abs_of_pos hd, fun i ↦ (p i).min_eq hd, ← Finset.sum_mul]
        ring
  · intro u hu _
    have hc : Continuous (fun h ↦ 4 * ∑ i ∈ s, (p i).cost h) := by fun_prop
    refine ⟨hc.integrableOn_Icc, ?_⟩
    calc
      _ ≤ ∫ h in Icc 0 1, 4 * ∑ i ∈ s, (p i).cost h := by
        apply setIntegral_mono_set hc.integrableOn_Icc _
          (ae_of_all _ (Icc_subset_Icc hu.le le_rfl))
        refine .of_forall (fun x ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
        have := (p i).pos
        unfold Pulse.cost
        positivity
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (p i).cost_cont.integrableOn_Icc)]
        simp only [Pulse.pay, bill]

end Separate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval

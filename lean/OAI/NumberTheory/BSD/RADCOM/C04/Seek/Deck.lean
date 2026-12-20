module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Regression
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Watch
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay

/-! # Union bounds on usable decks of clusters -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Real

variable {E : Curve} {g : ℕ} {s : Play E g}

lemma hit_le_peak {deck : Finset (Cluster E g)} {a} (ha : a ∈ s.pool deck) (z) :
    s.hit z a ≤ s.peak deck z :=
  Finset.le_sup ha

lemma Edge.weight_eq {p r i β M y} (e : s.Edge p r i β M y) :
    s.weight p.todo = K s.n s.j i * s.weight r.todo := by
  rw [← e.erase, weight, weight, ← Finset.mul_prod_erase _ _ e.mem, mul_left_comm]

namespace Ready

variable [Bins] (h : s.Ready)
include h

lemma bins : s.BinPrices := Bins.bounds s h

lemma wp (todo) : 0 < s.weight todo := weight_pos h todo

omit [Bins] in
private lemma prod_one (todo : Finset (Axis g)) :
    1 ≤ ∏ i ∈ todo, K s.n s.j i :=
  Finset.one_le_prod₀ (fun i _ => by pmoney h only)

lemma q_le (todo) : s.q ≤ s.weight todo := by
  rw [weight]
  pmoney h only [h.bins.price_low, h.prod_one todo]

variable {todo : Finset (Axis g)} {deck : Finset (Cluster E g)}
    (d : s.Usable todo deck)
include d

lemma volume_bound : (s.pool deck).card * s.q ≤ s.weight todo * N s.n ^ (0.001:ℝ) := by
  have x := h.ratio_prod_hi todo
  rw [Finset.prod_div_distrib] at x
  have cnt : (deck.card : ℝ) ≤ ∏ i ∈ todo, (cnt g s.n i : ℝ) := by exact_mod_cast d.many
  rw [weight]
  pmoney h only [x,cnt,h.prod_one todo,pool_card (s := s) (deck := deck),
    cast_grids g s.n,h.bins.price_low]

variable {z : ℝ} (hz : Window s.n z)
include hz

lemma pool_tail (f : s.A.X) {x : ℝ} (hx : -(s.n:ℝ) ≤ x) (hf : InCap x s.n f) :
    shortfall (s.peak deck z) (s.H f) x ≤ s.weight todo / N s.n ^ 2 := by
  apply (shortfall_sup ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ (s.q / N s.n ^ 3) ?_)
  · rw [nsmul_eq_mul]
    pmoney h only [h.volume_bound d,h.wp todo]
  · intro a ha
    have small := d.isSmall ha
    exact (shortfall_mono _ _ (h.pred_lower small hf.1)).trans
      (h.regress small ⟨le_trans (anchor_mono hx) hf.1, hf.2⟩ hz)

lemma peak_le : len (s.peak deck z) ≤ s.weight todo * N s.n ^ (0.004:ℝ) := by
  apply (len_sum ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ _ (fun _ ha => h.hit_le (d.isSmall ha) hz))
  rw [nsmul_eq_mul, ← mul_assoc]
  have := N_pos s.n
  apply (mul_le_mul_of_nonneg_right (h.volume_bound d) (by positivity)).trans_eq
  rw [mul_assoc, ← rpow_add this]
  norm_num

lemma high_tail (f : s.A.X) (hf : InCap 0 1 f)
    (pred : ∀ a ∈ s.pool deck, 1 - slack s.n ≤ s.pred f a) :
    shortfall (s.peak deck z) (s.H f) 1 ≤ s.weight todo * N s.n ^ (-0.28:ℝ) := by
  apply (shortfall_sup ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ _
    (fun a ha => h.high_dev (d.isSmall ha) hf hz (pred a ha)))
  rw [nsmul_eq_mul]
  pmoney h only [h.volume_bound d,h.wp todo]

omit hz in
private lemma peak_by_bins (z : ℝ) :
    len (s.peak deck z) ≤ deck.card * (s.n * s.price z) := by
  let M (c : Cluster E g) (b : Fin s.n) :=
    ⨆ t : Fin (grids g s.n), s.hit z (s.card c b t)
  have le : s.peak deck z ≤ deck.sup (fun c => Finset.univ.sup (M c)) := by
    apply Finset.sup_le
    intro a ha
    obtain ⟨c,hc,b,t,rfl⟩ := mem_pool.mp ha
    apply Finset.le_sup_of_le hc
    apply Finset.le_sup_of_le (Finset.mem_univ b)
    exact le_iSup (fun t : Fin (grids g s.n) => s.hit z (s.card c b t)) t
  apply (len_mono le).trans
  apply (len_sum ..).trans
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ ?_
  intro c hc
  apply (len_sum ..).trans_eq
  simp [M,h.bins.bin (d.legal c hc)]

lemma peak_finish (e : todo = ∅) :
    len (s.peak deck z) ≤ s.weight todo * (exp (-z) + 1 / N s.n) := by
  have n : deck.card ≤ 1 := by simpa [e] using d.many
  have price : s.price z ≤ s.price 0 * (exp (-z) + 1 / N s.n) := by
    rw [← div_le_iff₀' h.bins.price_pos, ← sub_le_iff_le_add']
    exact (abs_le.mp (h.bins.ratio hz)).2
  apply (h.peak_by_bins d z).trans
  rw [weight,e,Finset.prod_empty,mul_one,mul_assoc]
  apply le_trans (mul_le_of_le_one_left (mul_nonneg h.np.le (len_nonneg _))
    (by exact_mod_cast n))
  exact mul_le_mul_of_nonneg_left price h.np.le

omit d in
lemma finish_gap {p : s.Panel} (good : s.Sound p) (done : p.todo = ∅)
    (pred : ∀ a ∈ s.pool p.deck, 1 - slack s.n ≤ s.pred p.test a)
    (u : ℝ) (hu : 0 ≤ u) :
    s.watch p z u ≤ exp (-z) * (1 - max (1-u) 0) + N s.n ^ (-0.2:ℝ) := by
  let U := s.peak p.deck z
  let k := max u 1
  have ku : u ≤ k := le_max_left _ _
  have ko : k ≤ u + 1 := max_le (by simp) (by simpa)
  have int := gap_mono_hcut U p.test
  have low : (∫ t in u..k, gap U (s.hcut p.test t)) ≤ shortfall U (s.H p.test) 1 := by
    rcases le_total u 1 with e|e
    · rw [show k = 1 from max_eq_right e]
      exact shortfall_integral_le _ _ e
    · rw [show k = u from max_eq_left e, intervalIntegral.integral_same]
      exact shortfall_nonneg ..
  have hi := intervalIntegral.integral_mono (μ := MeasureTheory.volume)
    ko int.intervalIntegrable intervalIntegrable_const
    (fun _ => (gap_le_len _ _).trans (h.peak_finish good.toUsable hz done))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [watch, div_le_iff₀' (h.wp p.todo),
    ← intervalIntegral.integral_add_adjacent_intervals (b := k)
      int.intervalIntegrable int.intervalIntegrable]
  apply (add_le_add (low.trans (h.high_tail good.toUsable hz _ good.cap pred)) hi).trans
  rw [show 1 - max (1 - u) 0 = u + 1 - k by
    rw [show max (1-u) 0 = k-u by unfold k; rw [← max_sub_sub_right u 1 u, sub_self, max_comm]]
    ring]
  have w := h.wp p.todo
  have err : N s.n ^ (-0.28:ℝ) + (u+1-k) * (1 / N s.n) ≤ N s.n ^ (-0.2:ℝ) := by
    have le : u+1-k ≤ 1 := by linarith
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le
      (one_div_nonneg.mpr h.Np.le)))
    pmoney h only
  linear_combination s.weight p.todo * err

end Ready
end OAI.NumberTheory.BSD.RADCOM.Find.Play

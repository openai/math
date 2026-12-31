module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels.Clearing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Integrated

/-!
### Splitting bands to choose two good packets simultaneously

Part of a shortcut proof target for Paper 3 classical RH via Paper 1 KRIN.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels

open Real Set MeasureTheory Filter Topology
set_option autoImplicit false
open Measurements.Entropy Ridge

/-- Parameters for splitting a band. -/
structure Band where
  R : Room
  m : ℕ
  N : ℕ
  s : ℝ
  M : ℝ
  hd : R.d = 1
  hm : 0 < m
  hN : 0 < N
  hs : 0 ≤ s
  dvd : 2^m ∣ N
  tax : s * log 2 ≤ m
  energy : ∀ z, |z| ≤ 3 → R.J m z 0.60 N s ≤ M * m

namespace Band

open intervalIntegral

variable (P : Band)

def tab (z t : ℝ) := P.R.mid P.m z P.N P.s t

def price (t : ℝ) := (P.tab 0 t + P.tab (u/2) (u-t)) / P.m

lemma mone : (1:ℝ) ≤ P.m := Nat.one_le_cast.mpr P.hm

lemma tab_pos (z) {t : ℝ} (ht : 0 < t) (h : t ≤ 0.60) : 0 ≤ P.tab z t := by
  rw [tab, Room.mid, ite_eq_left ht]
  apply P.R.B_nonneg P.hm (by linarith) P.hN (.inl rfl) _ P.dvd P.hs
  push_cast; linarith [log2_lo]

lemma tab_int (a b z) : IntervalIntegrable (P.tab z) volume a b :=
  P.R.integrable P.hm P.hN P.hs

lemma tab_flip : IntervalIntegrable (fun t => P.tab (u/2) (u-t)) volume 0 u := by
  simpa using (P.tab_int u 0 (u/2)).comp_sub_left u

lemma tab_bound {z : ℝ} (hz : |z| ≤ 3) :
    ∫ t in (0:ℝ)..u, P.tab z t ≤ P.M * P.m := by
  refine le_trans ?_ (P.energy z hz)
  refine integral_mono_interval le_rfl u_pos.le (by norm_num [u]) ?_ (P.tab_int ..)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using P.tab_pos _ hx.1 hx.2

lemma price_pos {t} (ht : t ∈ Ioo 0 u) : 0 ≤ P.price t := by
  have : u ≤ 0.60 := by norm_num [u]
  exact div_nonneg (add_nonneg (P.tab_pos _ ht.1 (ht.2.le.trans this))
    (P.tab_pos _ (sub_pos.mpr ht.2) ((sub_le_self _ ht.1.le).trans this))) (by positivity)

lemma price_int : IntervalIntegrable P.price volume 0 u :=
  ((P.tab_int _ _ 0).add P.tab_flip).div_const _

lemma price_bound : ∫ t in (0:ℝ)..u, P.price t ≤ 2 * P.M := by
  unfold price
  rw [intervalIntegral.integral_div, div_le_iff₀ (Nat.cast_pos.mpr P.hm),
    intervalIntegral.integral_add (P.tab_int 0 u 0) P.tab_flip, integral_comp_sub_left, sub_self,
    sub_zero, two_mul, add_mul]
  exact add_le_add (P.tab_bound (by norm_num)) (P.tab_bound (by norm_num [u]))

lemma cheap (Q : Band) (h : Q.M = P.M) :
    ∃ t ∈ Ioo 0 u, P.price t ≤ 20 * P.M + 1 ∧ Q.price t ≤ 20 * Q.M + 1 := by
  by_contra! hn
  have hi := integral_mono_on_of_le_Ioo u_pos.le
    (intervalIntegrable_const (c := 20 * P.M + 1))
    (P.price_int.add Q.price_int)
    (by
      intro t ht
      rcases le_or_gt (P.price t) (20 * P.M + 1) with hp | hp
      · linarith [hn t ht hp, P.price_pos ht]
      · linarith [Q.price_pos ht])
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add P.price_int Q.price_int,
    smul_eq_mul] at hi
  have eq : u = 1/5 := by norm_num [u]
  linarith [P.price_bound, Q.price_bound, congrArg (· * P.M) eq]

/-- Height excess over the harvest bill for full box entropy;
plus entropy surcharge. Convenient for joining since the harvest bill
adds exactly, so no need to adjust the surcharge. -/
def sale (x z : ℝ) (Y : Report) :=
  P.R.u * Y.height - P.R.p x z * (P.R.d * log P.N) + P.s * P.R.D P.m x z P.N Y

lemma single {x y : ℝ} (h : x < y) :
    ∃ U, P.R.packet P.m x y P.N U ∧ P.sale x y U ≤ P.R.B P.m x y P.N P.s + 1 := by
  obtain ⟨U, hu, hb⟩ := P.R.near_B P.hm h P.hN P.s zero_lt_one
  refine ⟨U, hu, le_trans ?_ hb⟩
  have := P.R.p_nonneg h
  unfold sale Room.F
  linear_combination P.R.p x y * P.R.ent_le P.hm h P.hN hu

lemma join {x y z : ℝ} (h : x < y) (h' : y < z) :
    ∃ Y, P.R.packet P.m x z P.N Y ∧
      P.sale x z Y ≤ P.R.B P.m x y P.N P.s + P.R.B P.m y z P.N P.s + 4 * P.m := by
  obtain ⟨U, hu, cu⟩ := P.single h
  obtain ⟨V, hv, cv⟩ := P.single h'
  obtain ⟨Y,hY,ent,ht⟩ := P.R.S.join (P.R.valid P.hm h P.hN) (P.R.freq_mono P.hm h')
    hu hv (one_div_pos.mpr P.R.hu)
  refine ⟨Y, hY, ?_⟩
  rw [log_mul (by norm_num) (Nat.cast_pos.mpr P.hN).ne'] at ent
  unfold sale Room.D at cu cv ⊢
  rw [P.hd] at cu cv ent ⊢
  have := P.hs
  have := P.R.hu
  have e : P.R.p x y + P.R.p y z = P.R.p x z := by unfold Room.p; ring
  linear_combination cu + cv + P.s * ent + P.R.u * ht + log P.N * e +
    mul_div_cancel₀ 1 P.R.hu.ne' + P.tax + 3 * P.mone

lemma parcel {t} (ht : t ∈ Ioo 0 u) (hp : P.price t ≤ 20 * P.M + 1) :
    ∃ Y, P.R.packet P.m (-(t/2)) (u-t/2) P.N Y ∧
      P.sale (-(t/2)) (u-t/2) Y ≤ (20 * P.M + 5) * P.m := by
  obtain ⟨Y,hY,hy⟩ := P.join (show -(t/2) < t/2 by linarith [ht.1])
    (show t/2 < u-t/2 by linarith [ht.2])
  rw [price, div_le_iff₀ (Nat.cast_pos.mpr P.hm), tab, tab, Room.mid, Room.mid, ite_eq_left ht.1,
    ite_eq_left (sub_pos.mpr ht.2), zero_sub, zero_add,
    show u/2 - (u-t)/2 = t/2 by ring, show u/2 + (u-t)/2 = u-t/2 by ring] at hp
  refine ⟨Y,hY,?_⟩
  linarith

lemma buy {t : ℝ} (ht : t ∈ Ioo 0 u) (hM : 0 ≤ P.M)
    (hp : P.price t ≤ 20 * P.M + 1) {a : ℝ}
    (ha : P.R.freq P.m (u-t/2) = a) :
    ∃ Y, P.R.S.pack P.R.l P.R.h P.m (low a) a P.N Y ∧
      Fit (2 * (20 * P.M + 5)) P.s P.m a (log P.N) Y.height Y.entropy := by
  let y := u-t/2
  let x := -(t/2)
  have hlen : y - x = u := by unfold y x; ring
  obtain ⟨Y,hY,hy⟩ := P.parcel ht hp
  have lo : P.R.freq P.m x = low a := by
    rw [low, ← ha, Room.freq, Room.freq, show x = u-t/2-u by unfold x; ring, exp_sub]
    ring
  refine ⟨Y, ?_, ?_⟩
  · rw [← lo, ← ha]
    exact hY
  have hxy : x < y := sub_pos.mp (hlen.symm ▸ u_pos)
  have hD := P.R.D_nonneg P.hm hxy P.hN (.inl rfl)
    (by rw [hlen,u]; push_cast; linarith [log2_lo]) P.dvd hY
  rw [Room.D, P.hd, one_mul, hlen] at hD
  refine ⟨hD, ?_⟩
  have heft : exp y * P.R.p x y = exp u - 1 := by
    rw [Room.p, P.hd, div_one, mul_sub, ← exp_add, ← exp_add, ← sub_eq_add_neg,
      hlen, add_neg_cancel, exp_zero]
  have big : 1 ≤ exp y :=
    one_le_exp_iff.mpr (by unfold y; linarith [ht.2, u_pos])
  have small : exp y ≤ 2 :=
    (exp_le_exp.mpr (show y ≤ log 2 by unfold y u; linarith [ht.1, log2_lo])).trans_eq
      (exp_log (by norm_num))
  change P.sale x y Y ≤ _ at hy
  rw [sale, Room.D, P.hd, one_mul, hlen] at hy
  change _ * exp y = _ at ha
  have := P.hs
  linear_combination (P.m * exp y) * hy + ((20 * P.M + 5) * (P.m:ℝ)^2) * small +
    (P.m * P.s * (log P.N - P.m * u - Y.entropy)) * big -
    Y.height * ha + (P.m * log P.N) * heft

end Band
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels

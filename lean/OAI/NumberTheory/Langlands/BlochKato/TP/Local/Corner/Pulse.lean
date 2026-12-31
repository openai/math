module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Corner: beam jump rates near phase

Correct log-frequency to a chart. Obtain exponents scaling
the frequencies to any desired phase representative in the limit.
Consequently, strict jump margins imply eventual actual margins.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

open Filter Topology
variable {p : ℕ} [Fact p.Prime]
variable (D : ℝ) (x : Ray p)
attribute [local instance] Ray.logFact

private def start := x.t - Real.log p / 2

private def adjust (T : Probe p) : ℝ :=
  (AddCircle.equivIco _ (start x) T.phase).val

private theorem adjusted (T : Probe p) :
    ∃ m : ℤ, T.L.d / (p:ℝ)^m = Real.exp (-adjust x T) := by
  have e : ((adjust x T - (-Real.log T.L.d) : ℝ) : Wheel p) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact AddCircle.coe_equivIco
  obtain ⟨m,k⟩ := (AddCircle.coe_eq_zero_iff _).mp e
  have pp := zero_lt_one.trans (p_one p)
  refine ⟨m,?_⟩
  rw [← Real.exp_log T.L.d_pos, ← Real.exp_log (zpow_pos pp m), ← Real.exp_sub,
    Real.log_zpow, ← zsmul_eq_mul, k]
  congr 1
  ring

def scale (T : Probe p) := (adjusted x T).choose

private theorem ratio :
    Tendsto (fun T => T.L.d / (p:ℝ) ^ scale x T) (near D x) (𝓝 x.h) := by
  have l := Real.log_pos (p_one p)
  have lt : start x < x.t := sub_lt_self _ (half_pos l)
  have mem : x.t ∈ Set.Ico (start x) (start x + Real.log p) :=
    ⟨lt.le, by unfold start; linarith only [l]⟩
  have ne : x.wheel ≠ start x := fun h => lt.ne'
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico mem ⟨le_rfl,lt_add_of_pos_right _ l⟩).mp h)
  have h := (AddCircle.continuousAt_equivIco _ _ ne).tendsto.comp (near.phase D x)
  rw [Ray.wheel, AddCircle.equivIco_coe_eq mem] at h
  have ht : Tendsto (adjust x) (near D x) (𝓝 x.t) :=
    continuous_subtype_val.continuousAt.tendsto.comp h
  exact (Real.continuous_exp.continuousAt.tendsto.comp ht.neg).congr' (Eventually.of_forall fun T => (adjusted x T).choose_spec.symm)

theorem large (j : ℤ) : ∀ᶠ T in near D x, j ≤ scale x T := by
  have p1 := p_one p
  have pp := zero_lt_one.trans p1
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(p:ℝ)^j)
  filter_upwards [near.fine D x n,
    (tendsto_order.mp (ratio D x)).2 2 (by linarith only [x.h_le_one])] with T h k
  have e := (hn.trans_le h.2.1).trans ((div_lt_iff₀ (zpow_pos pp _)).mp k)
  by_contra! l
  exact e.not_ge (mul_le_mul_of_nonneg_left (zpow_right_mono₀ p1.le l.le) (by norm_num))

private theorem thin :
    Tendsto (fun T => T.L.a / T.L.d) (near D x) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => Eventually.of_forall fun T => h.trans (div_pos T.L.pos T.L.d_pos)
  intro r hr
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / r)
  filter_upwards [near.fine D x n] with T h
  rw [div_lt_iff₀ T.L.d_pos]
  have k := mul_lt_mul_of_pos_right ((div_lt_iff₀ hr).mp hn) T.L.pos
  linarith only [k, mul_le_mul_of_nonneg_left h.2.2 hr.le]

abbrev exponent (j : ℤ) (T) := (scale x T - j).toNat

private theorem shift (j : ℤ) (c : ℝ) :
    Tendsto (fun T => (T.L.d - c*T.L.a)/((p^exponent x j T : ℕ):ℝ))
      (near D x) (𝓝 (beat j x)) := by
  have r := (ratio D x).const_mul ((p:ℝ)^j)
  have t := (thin D x).const_mul c
  have h := r.sub (r.mul t)
  rw [mul_zero,mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [large D x j] with T k
  have pp := zero_lt_one.trans (p_one p)
  rw [Nat.cast_pow, ← zpow_natCast, exponent, Int.toNat_of_nonneg (sub_nonneg.mpr k),
    zpow_sub₀ pp.ne']
  have d := T.L.d_pos
  field_simp

theorem step (j : ℤ) {l w l' w' r : ℝ}
    (start : l' < l + beat j x)
    (finish : l + w + beat j x < l' + w')
    (short : w' < beat j x - D)
    (read : r < beat j x - D) :
    ∀ᶠ T in near D x,
      T.L.Step T.Δ (p^exponent x j T) l w l' w' r := by
  filter_upwards [
    (tendsto_order.mp (shift D x j 2)).1 (l'-l) (by linarith only [start]),
    (tendsto_order.mp (shift D x j (-1))).2 (l'+w'-(l+w)) (by linarith only [finish]),
    (tendsto_order.mp (shift D x j 5)).1 (w'+D) (by linarith only [short]),
    (tendsto_order.mp (shift D x j 5)).1 (r+D) (by linarith only [read]), near.depth D x]
    with T s f w r d
  rw [neg_one_mul,sub_neg_eq_add] at f
  exact ⟨by linarith only [s],by linarith only [f],by linarith only [w,d],by linarith only [r,d]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

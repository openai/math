module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Weight
import Mathlib.Analysis.PSeries

/-!
# Taxes for row and prefix measurements

Rows have mass constant × days, prefixes have mass constant × depth.
The taxes below are large enough for summability, small enough for
slack: the pressure gain absorbs the row taxes, while `gust` absorbs
the prefix taxes along with polynomial distortion and even Amp growth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree

open Gait Amp Filter
open scoped NNReal

def rowTax (k : ℕ) : ℝ := 2 * (2 ^ k)^11
def bill (n : ℝ) := 2 * n^3

def tax (i : Title) : ℝ :=
  i.2.elim rowTax (fun n => bill (n : ℕ))

/-- Templates for measurements with the anticipated scaling. -/
def mass (a b : ℝ) (i : Title) : ℝ :=
  i.2.elim (fun k => a * days k) (fun n => b * (n : ℕ))

lemma mass_nn {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ i, 0 ≤ mass a b i
  | (_, .inl _) => mul_nonneg ha (pow_nonneg (Nat.cast_nonneg _) _)
  | (_, .inr _) => mul_nonneg hb (Nat.cast_nonneg _)

lemma rowTax_two (k) : 2 ≤ rowTax k :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num)))

lemma bill_two {n : ℕ} (hn : 0 < n) : 2 ≤ bill n :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by exact_mod_cast hn))

lemma tax_two : ∀ i, 2 ≤ tax i
  | (_, .inl k) => rowTax_two k
  | (_, .inr n) => bill_two n.2

lemma row_ratio (a : ℝ) (k) :
    a * days k / rowTax k = a/2 * (2 ^ k)⁻¹ := by
  simp only [days, dy, Nat.cast_pow, Nat.cast_ofNat, rowTax]
  generalize hx : (2:ℝ)^k = x
  have : 0 < x := hx ▸ pow_pos (by norm_num) k
  field_simp

lemma mass_summable (a b) : Summable fun i => mass a b i / tax i := by
  have h : Summable fun j => mass a b (0,j) / tax (0,j) := by
    refine Summable.sum _ ?_ ?_
    · have g := summable_geometric_of_lt_one
        (r := 2⁻¹) (by norm_num) (by norm_num)
      refine (g.mul_left (a/2)).congr fun k => ?_
      change _ = a * days k / rowTax k
      rw [row_ratio,inv_pow]
    · have g := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (b/2))
      refine (g.subtype (0 < ·)).congr ?_
      rintro ⟨n,hn⟩
      have : 0 < (n : ℝ) := by exact_mod_cast hn
      change b / 2 * (1 / (n:ℝ)^2) = b * n / (2 * (n:ℝ)^3)
      field_simp
  refine (summable_mul_of_summable_norm (f := fun _ : Fin 2 => 1) .of_finite h.norm).congr ?_
  intro i
  rw [one_mul]; rfl

lemma rowTax_pos (k) : 0 < rowTax k := lt_of_lt_of_le (by norm_num) (rowTax_two k)

private lemma far_g (r : ℝ) :
    ∀ᶠ k : ℕ in atTop, r * k ≤ Real.log (g k) := by
  have t := (Real.tendsto_exp_div_pow_atTop 2).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_ge_atTop r), eventually_gt_atTop 0] with k h hk
  change r ≤ Real.exp _ / (Real.sqrt k)^2 at h
  rw [Real.sq_sqrt (by positivity)] at h
  rw [log_g]
  exact (le_div_iff₀ (by positivity)).mp h

private lemma rowTax_far (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, rowTax k ^ p ≤ g k := by
  filter_upwards [far_g (p * (12 * Real.log 2)), eventually_ge_atTop 1] with k h hk
  apply (Real.log_le_log_iff (pow_pos (rowTax_pos _) _) (NNReal.coe_pos.mpr (g_pos _))).mp
  refine le_trans ?_ h
  rw [Real.log_pow,rowTax,Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_pow,mul_assoc (p : ℝ) _ (k : ℝ)]
  gcongr
  norm_num
  have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast hk)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith

public lemma nn_le {a : ℝ≥0} {r : ℝ} (h : (a : ℝ) ≤ r) : a ≤ r.toNNReal :=
  NNReal.coe_le_coe.mp (h.trans (le_max_left _ _))

/-- For a finitely exceptional family, get all row radii with slack.
Either the nominal radius is enough (taking care also of the
exceptions), or we can use the pressure gain. -/
lemma slackRow (p : ℕ) {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) :
    ∀ᶠ r : ℝ in atTop, ∀ k,
      w k ≤ (r * w k / rowTax k ^ p).toNNReal ∨
      P k ∧ w k / g k ≤ (r * w k / rowTax k ^ p).toNNReal := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (rowTax_far p))
  obtain ⟨s,hs⟩ := ((Set.finite_Iio N).image fun k => rowTax k ^ p).bddAbove
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop s] with r hr sr k
  rcases lt_or_ge k N with e|e
  · left
    apply nn_le
    rw [le_div_iff₀' (pow_pos (rowTax_pos _) _)]
    exact mul_le_mul_of_nonneg_right ((hs ⟨k,e,rfl⟩).trans sr) (w k).coe_nonneg
  · obtain ⟨hp,hg⟩ := hN k e
    refine Or.inr ⟨hp,nn_le ?_⟩
    rw [NNReal.coe_div]
    exact div_le_div₀ (mul_nonneg (by linarith) (w k).coe_nonneg)
      (le_mul_of_one_le_left (w k).coe_nonneg hr) (pow_pos (rowTax_pos _) _) hg

private lemma beyond :
    ∀ᶠ k : ℕ in atTop, (g k : ℝ) * w k ≤ gust (2^k) := by
  have t := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let c := Real.log 2 / 1000
  have cp : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  filter_upwards [t.eventually (eventually_ge_atTop (2/c)), far_g 5, eventually_ge_atTop 1]
    with k large hg hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bound : 2 * Real.sqrt k ≤ c * k := calc
    _ ≤ (c * Real.sqrt k) * Real.sqrt k :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀' cp).mp large) (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]
  have a := NNReal.coe_pos.mpr (g_pos k)
  have b := NNReal.coe_pos.mpr (w_pos k)
  rw [← Real.log_le_log_iff (mul_pos a b) (gust_pos _), Real.log_mul a.ne' b.ne']
  calc
    _ ≤ Real.log (g k) + 4 * k * Real.log (g k) := add_le_add le_rfl (log_w_le k)
    _ = (1 + 4 * k) * Real.log (g k) := by ring
    _ ≤ Real.log (g k) * Real.log (g k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = Real.exp (2 * Real.sqrt k) := by rw [log_g,two_mul,Real.exp_add]
    _ ≤ Real.exp (c * k) := Real.exp_le_exp.mpr bound
    _ = _ := by
      rw [gust,Real.log_exp,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_def_of_pos (by positivity),
        Real.log_pow]
      dsimp [c]
      ring_nf

private lemma find_day (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 2^k ≤ n ∧ (n:ℝ) ≤ days k ∧ bill n ≤ rowTax k := by
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (Nat.succ_le_of_lt hn) (by norm_num : 1 < 2)
  have b : n ≤ 2 ^ (k*2) := by
    rcases eq_or_ne k 0 with rfl|ne
    · norm_num at hi ⊢
      omega
    · exact hi.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have B : (n:ℝ) ≤ ((2:ℝ)^k)^2 := by rw [← pow_mul]; exact_mod_cast b
  have o : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨k,lo,B.trans ?_,?_⟩
  · rw [days,dy,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ o (by decide)
  · unfold bill rowTax
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) B 3).trans ?_) (by norm_num)
    rw [← pow_mul ((2:ℝ)^k)]
    exact pow_le_pow_right₀ o (by decide)

/-- Reach each prefix from a row short enough that the resulting
price estimate, even after polynomial distortion, fits into a
slack prefix bound. -/
lemma slackPrefix (p q : ℕ) (D : ℝ) (hd : 0 ≤ D) :
    ∀ᶠ r : ℝ in atTop, ∀ n : ℕ, 0 < n → ∃ k, n ≤ days k ∧
      bill n ^ q * (D * w k) ≤ r * gust n / bill n ^ p := by
  have h : IsBoundedUnder (· ≤ ·) atTop
      (fun k => rowTax k ^ (p+q) * w k / gust (2^k)) := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [rowTax_far (p+q), beyond] with k hk bw
    exact (div_le_one (gust_pos _)).mpr ((mul_le_mul_of_nonneg_right hk (w k).coe_nonneg).trans bw)
  obtain ⟨C,hC⟩ := h.bddAbove_range
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (D*C)] with r hr rb n hn
  obtain ⟨k,kn,dk,b⟩ := find_day n hn
  have bp : 0 < bill n := lt_of_lt_of_le (by norm_num) (bill_two hn)
  have gust_mon : gust (2^k) ≤ gust n := by unfold gust; gcongr
  refine ⟨k,dk,(le_div_iff₀ (pow_pos bp p)).mpr ?_⟩
  calc
    _ = D * (bill n ^ (p+q) * w k) := by ring
    _ ≤ D * (rowTax k ^ (p+q) * w k) := by gcongr
    _ ≤ D * (C * gust (2^k)) := by
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (gust_pos _)).mp (hC ⟨k,rfl⟩)) hd
    _ ≤ r * gust n := by rw [← mul_assoc]; exact mul_le_mul rb gust_mon (gust_pos _).le hr

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree

module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Batch
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Campaign

/-!
# Batch growth rates

Copies exp(k^.403); rounds ceil(k^.4); burst factor
twice ceil(exp(k^.4105)).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter Topology Grant

def copies (k : ℕ) := ⌈EE 0.403 k⌉₊

lemma copies_m : home.M 0.403 (fun k => ((copies k + 1 : ℕ) : ℝ)) := by
  refine (Run.M.self.add (.const 2)).lower (.of_forall fun k => ⟨by positivity,?_⟩)
  rw [Nat.cast_add,Nat.cast_one,copies]
  change _ ≤ EE 0.403 k + 2
  linarith only [Nat.ceil_lt_add_one (EE_pos 0.403 k).le]

lemma copies_inv : home.N 0.402 (fun k => ((copies k + 1 : ℕ) : ℝ)⁻¹) := by
  refine (Run.N.inv (by norm_num) (by norm_num : (0.402:ℝ) < 0.403)).lower
    (.of_forall fun k => ⟨by positivity,?_⟩)
  apply inv_anti₀ (EE_pos ..)
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))

def rounds (k : ℕ) := ⌈(k:ℝ)^(0.4:ℝ)⌉₊
def whack (k : ℕ) := ⌈EE 0.4105 k⌉₊
def burst (k j) := (2*whack k)^j
def disc (t k) (j : ℕ) := (EE t k * (2 * 16^j))⁻¹

def schedule (t : ℝ) (k : ℕ) : Batch := ⟨rounds k, whack k, burst k, disc t k⟩

lemma widths : ∀ᶠ k in home.f, 1 ≤ ((k : ℕ) : ℝ) := home.grow.eventually (eventually_ge_atTop 1)

lemma rounds_pos : ∀ᶠ k in home.f, 0 < rounds k :=
  widths.mono fun k h => Nat.ceil_pos.mpr (by
    have : 0 < (k : ℝ) := zero_lt_one.trans_le h
    positivity)

lemma rounds_le : ∀ᶠ k in home.f, (rounds k : ℝ) ≤ 2 * (k:ℝ)^(0.4:ℝ) := by
  filter_upwards [widths] with k hk
  have a := Real.one_le_rpow hk (by norm_num : (0:ℝ) ≤ 0.4)
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)

lemma whack_pos (k) : 1 ≤ whack k := Nat.ceil_pos.mpr (EE_pos ..)

lemma whack_le (k) : (whack k : ℝ) ≤ 2 * EE 0.4105 k :=
  (Nat.ceil_lt_add_one (EE_pos ..).le).le.trans (by linarith only [one_le_EE 0.4105 k])

lemma burst_pos (k j) : 1 ≤ burst k j :=
  one_le_pow₀ (by have := whack_pos k; omega)

lemma burst_step (k j) : whack k * (2 * burst k j) ≤ burst k (j+1) := by
  rw [← mul_assoc,mul_comm (whack k),burst,burst,pow_succ']

lemma disc_pos (t k j) : 0 < disc t k j := by
  unfold disc
  have := EE_pos t k
  positivity

lemma disc_half (t k j) : disc t k j ≤ 1/2 := by
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  exact (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))).trans
    (le_mul_of_one_le_left (by positivity) (one_le_EE ..))

lemma disc_step (t k j) : 16 * disc t k (j+1) ≤ disc t k j := by
  unfold disc
  rw [pow_succ,← mul_assoc (2:ℝ),←mul_assoc,mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ (by norm_num),one_mul]

lemma disc_anti (t k) : Antitone (disc t k) :=
  antitone_nat_of_succ_le fun j =>
    (le_mul_of_one_le_left (disc_pos ..).le (by norm_num)).trans (disc_step t k j)

lemma disc_n {a t : ℝ} (ha : 0 < a) (h : a < t) (j : ℕ → ℕ) :
    home.N a (fun k => disc t k (j k)) :=
  (Run.N.inv ha h).lower (.of_forall fun k =>
    ⟨(disc_pos ..).le, inv_anti₀ (EE_pos ..)
      (le_mul_of_one_le_right (EE_pos ..).le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))⟩)

variable {j : ℕ → ℕ} (h : ∀ᶠ k in home.f, j k ≤ rounds k)
include h

lemma pow16 : home.M 0.4 (fun k => 16 ^ j k) := by
  refine (Run.M.self.pow 32).lower ?_
  filter_upwards [h,rounds_le] with k hk e
  have a : (j k : ℝ) ≤ rounds k := by exact_mod_cast hk
  refine ⟨by positivity, calc
    (16:ℝ) ^ j k ≤ Real.exp 16 ^ j k := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 16]) _
    _ ≤ EE 0.4 k ^ 32 := ?_⟩
  rw [EE,←Real.exp_nat_mul, ←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by push_cast; linarith)

lemma disc_inv {t} (p : Price t) : home.M t (fun k => (disc t k (j k))⁻¹) := by
  simp only [disc,inv_inv]
  exact Run.M.self.mul ((Run.M.const _).mul ((pow16 h).weaken (by linarith [p.1])))

lemma powEE : home.M 0.8105 (fun k => EE 0.4105 k ^ j k) := by
  refine (Run.M.self.pow 2).lower ?_
  filter_upwards [h,rounds_le,widths] with k hk e l
  have a : (j k : ℝ) ≤ rounds k := by exact_mod_cast hk
  refine ⟨pow_nonneg (EE_pos ..).le _,?_⟩
  change _ ≤ EE 0.8105 k ^ 2
  unfold EE
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  rw [show (0.8105:ℝ) = 0.4+0.4105 by norm_num,Real.rpow_add (zero_lt_one.trans_le l),
    ← mul_assoc]
  gcongr
  exact a.trans e

lemma burst_m : home.M 0.8105 (fun k => (burst k (j k) : ℝ)) := by
  refine (((pow16 h).weaken (by norm_num)).mul (powEE h)).lower
    (.of_forall fun k => ⟨by positivity,?_⟩)
  rw [burst,← mul_pow]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith [whack_le k,EE_pos 0.4105 k]

lemma burst_wheel (m : ∀ k, Burst (burst k (j k))) : Wheel (fun k => (m k).val) := by
  have e := ((Run.M.const 2).mul (burst_m h)).ev
    (by norm_num) (by norm_num : (0.8105:ℝ) < 0.812)
  filter_upwards [e] with k a
  refine le_trans ?_ ((le_abs_self _).trans a)
  exact_mod_cast Nat.le_of_lt_succ (m k).isLt

omit h

def root (k : ℕ) := (k:ℝ)^(0.2:ℝ)

lemma linear_root {x} (hx : (linear home).Pays x) :
    (toLong home).Pays (fun k => x k / root k) := by
  obtain ⟨C,hx⟩ := hx
  have a : Tendsto (fun k : ℕ => C / ((k:ℝ)^(0.01:ℝ))) home.f (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp home.grow)
  refine (pays_vanishing a).pay ?_
  filter_upwards [hx,widths] with k h e
  have p := zero_lt_one.trans_le e
  rw [div_div]
  calc
    x k / (root k * long k) ≤ C * k / (root k * long k) :=
      div_le_div_of_nonneg_right h (by unfold root long; positivity)
    _ = C / ((k:ℝ)^(0.01:ℝ)) := by
      rw [root,long,←Real.rpow_add p,show (0.2:ℝ)+0.81 = 1+0.01 by norm_num,
        Real.rpow_add p,Real.rpow_one,mul_comm C,mul_div_mul_left _ _ p.ne']

lemma stretch_rate {x y} (hx : (linear home).Pays x)
    (hy : ∀ᶠ k in home.f, 0 ≤ x k ∧
      y k ^ 2 ≤ 16 * ((x k ^ 2 + 3)/rounds k + 1)) :
    (toLong home).Pays y := by
  have c : (toLong home).Pays (fun _ => 1) :=
    pays_vanishing (tendsto_const_nhds.div_atTop home.grows_long)
  refine (((linear_root (hx.add (linear_const 2))).add c).times 4).pay ?_
  filter_upwards [hy,widths] with k ⟨nn,l⟩ e
  have p := zero_lt_one.trans_le e
  have r : 0 < root k := by unfold root; positivity
  apply le_of_sq_le_sq _ (by positivity)
  refine l.trans ?_
  have a : (x k ^ 2 + 3)/rounds k ≤ ((x k + 2) / root k)^2 := by
    rw [div_pow]
    have d : root k ^ 2 ≤ (rounds k : ℝ) := by
      rw [sq,root,←Real.rpow_add p,show (0.2:ℝ)+0.2=0.4 by norm_num]
      exact Nat.le_ceil _
    gcongr
    linarith only [nn]
  linarith only [a,show 0 ≤ (x k + 2) / root k by positivity]

namespace Price

variable {t : ℝ} (p : Price t)
include p

lemma thin : 0.4031 < late t := (by norm_num : (0.4031:ℝ) < 0.404).trans p.lease.1

lemma late : 0.402 < Pit.late t := (by norm_num : (0.402:ℝ) < 0.4031).trans p.thin

lemma floor (n : ℤ) (hn : n < 0 := by decide) :
    hush.Pays (fun k => scaleOf t k n) :=
  pays_small (Run.N.yardstick (by norm_num) p.late n hn)

lemma large : ∀ᶠ k in home.f, ∀ j ≤ rounds k, scaleOf t k (-1) ≤ disc t k j := by
  have a := (Run.N.yardstick (p := home) p.lower (p.le.trans_lt p.late) (-1)).fits
    (y := fun k => disc t k (rounds k)) (disc_inv (.of_forall fun _ => le_rfl) p)
    (.of_forall fun _ => disc_pos ..)
  exact a.mono fun k h _ l => h.trans (disc_anti t k l)

lemma fits {x} (hx : home.N 0.402 x) :
    ∀ᶠ k in home.f, ∀ j ≤ rounds k, x k ≤ disc t k j :=
  ((hx.weaken p.le).fits (y := fun k => disc t k (rounds k))
    (disc_inv (.of_forall fun _ => le_rfl) p)
    (.of_forall fun _ => disc_pos ..)).mono fun k h _ l => h.trans (disc_anti t k l)

end Price


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit

module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Harvest
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Max
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Scale
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Deck
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Uniform

/-!
# Balancing at a strike

At strike t and amplification stage n there is a balanced evaluation
with normalized degree just above mass−t. Then:

* The load (expected tested rank) normalized is at least the call,
  by the lower estimate.
* The load normalized is at most expected score of any sufficiently
  high trial (at t), plus a vanishing error. This uses harvest and
  the uniform deck bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Rand OAI.NumberTheory.RankCircuits.Mean Filter Topology

namespace Rand
variable {J : Type} [Fintype J]

/-- Deviation upper bound. -/
def slack (n : ℕ) : ℝ := 4 + 6 * amp n * wave n

lemma slack_ratio : Tendsto (fun n ↦ slack n / vol n) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ 6 / (wave n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop wave_top
  rw [← add_zero (0 : ℝ)]
  refine ((const_div_vol 4).add h).congr fun n ↦ ?_
  rw [slack, add_div, vol_eq, amp]
  push_cast
  have : (0:ℝ) < wave n := Nat.cast_pos.mpr (wave_pos n)
  congr 1
  field_simp

def fee (a : J → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  (1 + total a n / vol n) * (L / wave n)

lemma fee_nonneg (a : J → ℝ) {L : ℝ} (hL : 0 ≤ L) (n) : 0 ≤ fee a L n := by
  have := vol_pos n
  unfold fee total
  positivity

lemma fee_zero {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) (L) :
    Tendsto (fee a L) atTop (𝓝 0) := by
  simpa using! ((total_ratio ha).const_add 1).mul
    ((tendsto_const_nhds (x := L)).div_atTop wave_top)

end Rand

namespace Grid

variable {C : Sheet} [C.Linear KB] [C.Length] {V : C.Ob}
  {I Λ J : Type} [Fintype I] [Fintype J]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
  (F : J → C.Cut) (a : J → ℝ)

/-- A centrally balanced layer at the strike t. -/
structure Center (t : ℝ) (n : ℕ) (H : Twist) (Y : Ω (Batch a n) → C.Cut) : Prop where
  lower : (mass a - t) * vol n + 4 ≤ H.deg
  upper : (H.deg : ℝ) ≤ (mass a - t) * vol n + slack n
  bal : g.Balance A (amp n • x) (fun i : Batch a n ↦ F i.1) H Y (fee a (len V.full) n)

/-- Batch load normalized. -/
def RL (n : ℕ) (H : Twist) :=
  g.load A (amp n • x) (fun i : Batch a n ↦ F i.1) H / vol n

local notation "D" => Deg.addCuts (g.delta A x) F a
local notation "P" T:max => Deg.addCuts (Trial.degree g T) F a

omit [C.Linear KB] in
private lemma score_addCuts (d : Deg C.Cut ℝ) (t Z) :
    (d.addCuts F a).score t Z =
      d.deg Z + (mass a - t) * len Z - ∑ j, a j * gap Z (F j) := by
  simp only [Deg.score, Deg.addCuts_deg, gap_eq, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, mass]
  ring

omit [C.Linear KB] in
private lemma batch_le (ha : ∀ j, 0 ≤ a j) (n Z) :
    ∑ i : Batch a n, gap Z (F i.1) ≤ vol n * ∑ j, a j * gap Z (F j) := by
  rw [sum_batch _ _ (fun j ↦ gap Z (F j)), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm (vol n)]
  exact mul_le_mul_of_nonneg_right (count_le (ha j) n) (gap_nonneg ..)

omit [C.Linear KB] in
private lemma le_batch (n Z) :
    vol n * ∑ j, a j * gap Z (F j) ≤
      (∑ i : Batch a n, gap Z (F i.1)) + Fintype.card J * len Z := by
  rw [sum_batch _ _ (fun j ↦ gap Z (F j)), Finset.mul_sum,
    show Fintype.card J * len Z = ∑ _ : J, len Z by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm (vol n)]
  refine (mul_le_mul_of_nonneg_right (lt_count (a j) n).le (gap_nonneg ..)).trans ?_
  rw [add_mul, one_mul, gap_eq]
  exact add_le_add le_rfl (sub_le_self _ (Cut.len_nonneg _))

variable [C.Complete]

lemma trial_bdd (T : Trial A x) (t) {ι : Type} {Z : ι → C.Cut} (h : ∀ i, Z i ≤ V.full) :
    Bounded (fun i ↦ (P T).score t (Z i)) := by
  simp only [score_addCuts]
  exact ((g.bdd_pay A x _ _ h).add ((bdd_len h).const_mul _)).sub
    (.sum fun _ _ ↦ (bdd_gap h).const_mul _)

variable [C.Reg] [Fintype Λ] [CodeFacts]

lemma center (t n) : ∃ H Y, g.Center A x F a t n H Y := by
  obtain ⟨H,Y,l,u,b⟩ := g.balance A (amp n • x) (fun i : Batch a n ↦ F i.1)
    ((mass a - t) * vol n + 4) _ _ (amp_pos n) (wave_pos n)
  exact ⟨H,Y,l, by rwa [slack, ← add_assoc], by rw [fee, vol_eq]; exact b⟩

lemma le_RL [Clamp] (ha : ∀ j, 0 ≤ a j) {t n} {H : Twist}
    (lo : (mass a - t) * vol n ≤ H.deg) :
    (D).H t ≤ g.RL A x F a n H := by
  apply (Clamp.addCuts (g.delta_fullOn A x) F ha).H_le_iff.mpr
  intro Z hz
  have l := (g.lower_nsmul A x (amp n) ..).mpr
    (deg_lower (show (g.delta A x).Reg Z from hz))
  rw [← vol_eq] at l
  rw [RL, le_div_iff₀' (vol_pos n), score_addCuts, mul_sub, mul_add,
    ← mul_assoc (vol n) (_ - _), mul_comm (vol n) (_ - _)]
  exact le_trans (sub_le_sub (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right lo (Cut.len_nonneg _))) (batch_le F a ha n Z))
    (g.le_load _ _ _ H l)

omit [CodeFacts] in
lemma nsmul_sites (m : ℕ) [NeZero m] (K : Finset Γ) :
    ∃ T : Finset Γ, (T : Set Γ) = (m • ·) ⁻¹' K ∧ T.card = m^2 * K.card := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  exact ⟨Γ.zpull m K, by ext; simp [Γ.mem_zpull hm], by simp [Γ.card_zpull hm]⟩

lemma eventually_RL_le (ha : ∀ j, 0 ≤ a j) {t} (T : Trial A x)
    (ht : mass a - t ≤ T.H.deg) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ⦃H Y⦄, g.Center A x F a t n H Y →
      g.RL A x F a n H ≤ 𝖤 (fun b ↦ (P T).score t (Y b)) + ε := by
  obtain ⟨K,hK⟩ := g.pay_uniform A x T.H T.J (half_pos hε)
  let G := Twist.std (T.H.deg + 2)
  have hp : A.Rich x G.deg := by intro i; rw [Twist.deg_std]; have := T.rich i; omega
  let c := G.deg + mass a + t + K.card
  let w n := slack n + (2 + Fintype.card J)
  let err := fee a (len V.full)
  have lim : Tendsto (fun n ↦ w n / vol n) atTop (𝓝 0) := by
    unfold w
    simp only [add_div (slack _)]
    simpa using slack_ratio.add (const_div_vol (2 + Fintype.card J))
  have lim' : Tendsto (fun n ↦ w n * len V.full / vol n + c * err n) atTop (𝓝 0) := by
    simp only [mul_div_right_comm (w _) _ (vol _)]
    simpa [err] using (lim.mul_const (len V.full)).add ((fee_zero ha (len V.full)).const_mul c)
  filter_upwards [lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2)),
    lim'.eventually (ge_mem_nhds (half_pos hε))] with n hw he H Y hy
  have v := vol_pos n
  rw [div_le_iff₀ v] at hw
  rw [← le_sub_iff_add_le, div_le_iff₀ v] at he
  let U := G.up (amp n)
  have du : (U.deg : ℝ) = G.deg * vol n := by simp [U, vol_eq]
  have high : (H.deg : ℝ) + 2 ≤ U.deg + (Fintype.card (Batch a n) : ℝ) := by
    rw [du, Twist.deg_std, Int.cast_add, Int.cast_ofNat]
    unfold w at hw
    linarith only [hy.upper, hw, mul_le_mul_of_nonneg_right ht v.le,
      Nat.cast_nonneg (α := ℝ) (Fintype.card J),
      Nat.cast_nonneg (α := ℝ) (Fintype.card (Batch a n))]
  obtain ⟨K',eK,k⟩ := nsmul_sites (amp n) K
  rw [RL, div_le_iff₀' v]
  refine (hy.bal.load_le high K').trans ?_
  let s b := (P T).score t (Y b)
  calc
    _ ≤ 𝖤 (fun b ↦ vol n * (s b + ε/2) + w n * len V.full) + vol n * c * err n := by
      apply add_le_add
      · refine law.mono
          (((g.bdd_pay _ _ _ _ hy.bal.le).add ((bdd_len hy.bal.le).const_mul _)).sub
            (.sum fun _ _ ↦ bdd_gap hy.bal.le))
          ((((g.trial_bdd A x F a T t hy.bal.le).add (.const _)).const_mul _).add (.const _))
          fun b ↦ ?_
        have pay : g.pay A (amp n • x) U K' (Y b) ≤
            vol n * ((T.degree g).deg (Y b) + ε/2) := by
          rw [eK, vol_eq]
          exact g.pay_up_le A x (amp n) hp fun _ e ↦ hK _ e _
        have l := mul_le_mul_of_nonneg_left (len_mono (hy.bal.le b))
          (by unfold w slack; positivity : 0 ≤ w n)
        dsimp only [s]
        rw [score_addCuts]
        unfold w at l ⊢
        linarith only [pay, le_batch F a n (Y b), l,
          mul_le_mul_of_nonneg_right hy.upper (Cut.len_nonneg (Y b))]
      · refine mul_le_mul_of_nonneg_right ?_ (fee_nonneg _ (Cut.len_nonneg _) _)
        have l := total_le ha n
        unfold Rand.total at l
        rw [du, k, Nat.cast_mul, Nat.cast_pow, ← vol_eq]
        unfold c
        linarith only [hy.lower, l]
    _ ≤ _ := by
      rw [law.add, law.const_mul, law.add, law.const, law.const]
      unfold s
      linarith only [he]

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11

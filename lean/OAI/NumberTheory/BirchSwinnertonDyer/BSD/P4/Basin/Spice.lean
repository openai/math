module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Raft

/-!
# Choosing thresholds for strict expansion
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory Subobject Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Canister Filling P3.Paired Soundings Shore

variable (B : Basin) (Y : Primary)

structure Spicy (p : Nat.Primes) (s : Soundings) : Prop where
  tall (i) : Real.log (p : ℕ) ≤ s.β p i
  bite (k i) (x : ℝ) (hx : 0 ≤ x) :
    (B.delta Y k i).Allows p x (1200 * x - s.β p i)

/-- As for the smaller factors in `Chases.threshold`, `Chases.zippy`
(including that calculation with exp(9)). -/
lemma eventually_spicy : ∀ᶠ s in atTop, ∀ p, B.Spicy Y p s := by
  obtain ⟨_, h⟩ := (eventually_pierHigh 0).exists
  have d k := B.delta_chases Y h k
  choose e poly bound using fun k p => (d k).zone p
  have ev : ∀ᶠ s : Soundings in atTop, ∀ k, e k ≤ s.β :=
    eventually_all.mpr fun k => eventually_ge _ (poly k)
  filter_upwards [ev, eventually_ge_const (fun p => Real.log (p : ℕ))] with s hs ls p
  refine ⟨ls p, fun k i x hx => (bound k p i x).mono le_rfl ?_⟩
  rw [bow.positive (d k).le hx]
  refine sub_le_sub (mul_le_mul_of_nonneg_right ?_ hx) (hs k p i)
  rw [show (9 : ℝ) = (18 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _)

variable {B Y} {p : Nat.Primes} {s : Soundings} {S : Finset Nat.Primes}

lemma e_spicy (b : B.Spicy Y p s) (S : Finset Nat.Primes) :
    ∃ e : ℤ → ℝ, Poly (↑) e ∧ (p ∈ S → e = 1) ∧ (∀ i, e i ≤ 1) ∧
    ∀ k i t, 0 ≤ t →
      (B.delta Y k i).Allows p (Splice.depth p (s.depth S i p) t)
        (Splice.depth p (s.depth S (k.dst i) p) (1200 * t + 2 + e i)) := by
  have l := Local.log_pos p
  by_cases hp : p ∈ S
  · refine ⟨1, Poly.const .., fun _ => rfl, fun _ => le_rfl, fun k i t ht => ?_⟩
    rw [s.depth_mem hp, s.depth_mem hp, Pi.one_apply]
    unfold Splice.depth
    exact (b.bite _ _ _ (add_nonneg (s.nonneg ..) (mul_nonneg ht l.le))).mono le_rfl
      (by linarith [s.slow p _ _ (tag_near k i), b.tall i])
  · refine ⟨fun i => -2 - s.β p i * (Real.log (p : ℕ))⁻¹,
      (Poly.const ..).sub ((s.poly p).mul (Poly.const ..)), fun h => (hp h).elim,
      fun i => sub_le_self _ (mul_nonneg (s.nonneg ..) (by positivity)) |>.trans (by norm_num),
      fun k i t ht => ?_⟩
    rw [s.depth_nonmem hp, s.depth_nonmem hp, Splice.depth, Splice.depth, zero_add, zero_add]
    apply (b.bite _ _ _ (mul_nonneg ht l.le)).mono le_rfl
    rw [← add_sub_assoc]
    rw [sub_mul, mul_assoc (s.β p i), inv_mul_cancel₀ l.ne']
    linarith

lemma spicy_plan (b : B.Spicy Y p s) {x : Raft (B.pair Y) p} (c : s.Chart S x)
    {r : Radius p} {j : ℕ}
    (reach : ∀ n, Shift (B.pair Y) (r.high n) (r.high (n + j)))
    (film : ∀ i, (x.slot.lane i).Film) (tall : ∀ i, (x.slot.lane i).height ≤ r.q) :
    ∃ T : Canister.Plan r j x.slot, p ∈ S → T.e = 1 := by
  obtain ⟨e, h, hs, m, v⟩ := e_spicy b S
  refine ⟨⟨film, tall, e, h, fun n k i =>
    ⟨m i, (c.takes (reach n)) k i, fun t ht => ?_⟩⟩, hs⟩
  erw [riff_map]
  apply (x.m i).move_depth _ ((reach n).reaches k i)
  rw [c.l, c.l]
  exact v k i t ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

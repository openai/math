module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Bin
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Chaining an exponential tail bound for joins

Metric entropy estimate in a form suited to the flag means argument.
`m S` will stand for the mean of the join of flags indexed by S.
Each flag has a position `x i` in the d-fold product torus. Close flags
should cost little to join, with exponential tail in multiples of the
scale (which is a fourth root of a distance).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Chain

open Real
open Finset hiding card

variable {ι : Type} {d : ℕ} {R : ℝ}

def Covers (x : ι → Fin d → Tor) (s : Finset ι) (r : ℝ) : Prop :=
  ∀ i, ∃ j ∈ s, ∀ l, dist (x i l) (x j l) ≤ r

lemma classify {n : ℕ} (hn : 0 < n) (hR : 0 < R) (z : ι → ℝ)
    (hz : ∀ i, |z i| ≤ R/4) :
    ∃ f : ι → Fin n, ∀ i j, f i = f j → |z i - z j| ≤ R/n := by
  let r := R / n
  have hr : 0 < r := by unfold r; positivity
  let y i := (z i + R/4) / r
  have hy (i) : 0 ≤ y i := div_nonneg (by linarith [(abs_le.mp (hz i)).1]) hr.le
  have hy' (i) : y i < n := by
    refine (div_lt_iff₀ hr).mpr ?_
    rw [show n * r = R by unfold r; field_simp]
    linarith [(abs_le.mp (hz i)).2]
  refine ⟨fun i => ⟨⌊y i⌋₊, (Nat.floor_lt (hy i)).mpr (hy' i)⟩, fun i j h => ?_⟩
  have H : ⌊y i⌋₊ = ⌊y j⌋₊ := congrArg Fin.val h
  have hi := Nat.floor_le (hy i)
  have hi' := Nat.lt_floor_add_one (y i)
  rw [H] at hi hi'
  have : |y i - y j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (hy j), Nat.lt_floor_add_one (y j)]
  unfold y at this
  rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hr,
    div_le_iff₀ hr, one_mul] at this
  exact this

lemma net [Nonempty ι] (x : ι → Fin d → Tor) (hR : 0 < R)
    (hx : ∀ i j l, dist (x i l) (x j l) ≤ R/4) (n : ℕ) (hn : 0 < n) :
    ∃ s : Finset ι, s.Nonempty ∧ s.card ≤ n^(2*d) ∧ Covers x s (R/n) := by
  classical
  let i₀ := Classical.ofNonempty (α := ι)
  choose z hz hz' using fun l t i => exists_short (x i l t - x i₀ l t)
  choose f hf using fun l t => classify hn hR (z l t) (fun i => by
    rw [hz' l t i, ← dist_eq_norm]
    exact (dist_le_pi_dist ..).trans (hx i i₀ l))
  let g i l t := f l t i
  let s := univ.image (Function.invFun g)
  have hs i : Function.invFun g (g i) ∈ s := mem_image_of_mem _ (mem_univ _)
  refine ⟨s, ⟨_, hs i₀⟩, card_image_le.trans ?_, fun i => ⟨_, hs i, fun l => ?_⟩⟩
  · simp [pow_mul]
  · refine (dist_pi_le_iff (by positivity)).mpr (fun t => ?_)
    set j := Function.invFun g (g i)
    have h : g i = g j := Function.apply_invFun_apply.symm
    have he : x i l t - x j l t = ((z l t i - z l t j : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, hz, hz, sub_sub_sub_cancel_right]
    rw [dist_eq_norm, he]
    exact QuotientAddGroup.norm_mk_le_norm.trans (hf l t i j (congrFun (congrFun h l) t))

lemma count (d k : ℕ) : ((16:ℝ)^k)^(2*d) ≤ exp (8*d*k) := by
  calc
    _ = (2:ℝ) ^ (8*d*k) := by
      rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ exp 1 ^ (8*d*k) := by
      gcongr
      linarith [add_one_le_exp (1:ℝ)]
    _ = _ := by rw [← exp_nat_mul]; push_cast; rw [mul_one]

variable [Fintype ι] [Nonempty ι] {B : ℝ}

/-- Chaining. For each cover at resolution R/16^k, assume a bound
on the cost of adjoining any s, or more precisely the increase in
the mean of the join if s were substituted for that cover. -/
lemma bound (x : ι → Fin d → Tor) (hd : 0 < d) (hR : 0 < R)
    (hx : ∀ i j l, dist (x i l) (x j l) ≤ R/4) (hB : 0 ≤ B)
    (m : Finset ι → ℝ) (base : ∀ i, m {i} ≤ 0)
    (step : ∀ (k : ℕ) (u : ℝ), 0 ≤ u → ∀ s t : Finset ι, s.Nonempty → t.Nonempty →
      Covers x t (R/16^k) → m s ≤ m t + B/2^k * (u + s.card * exp (-u))) :
    m univ ≤ 36*d*B := by
  have H (k : ℕ) (s : Finset ι) (hs : s.Nonempty) (hc : s.card ≤ (16^k)^(2*d)) :
      m s ≤ 36*d*B - B/2^k * (18*d*(k+2)) := by
    induction k generalizing s with
    | zero =>
      simp only [pow_zero, one_pow] at hc
      obtain ⟨i, rfl⟩ := card_eq_one.mp (hc.antisymm (card_pos.mpr hs))
      exact (base i).trans (le_of_eq (by push_cast; ring))
    | succ k ih =>
      obtain ⟨t, ht, hct, cover⟩ := net x hR hx (16^k) (by positivity)
      push_cast at cover
      let u : ℝ := 8*d*k.succ
      have hcard : s.card ≤ exp u := le_trans (by exact_mod_cast hc) (count d k.succ)
      have he : s.card * exp (-u) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans (by rw [← exp_add]; simp)
      have hcost : u + s.card * exp (-u) ≤ 9*d*k.succ := by
        have : (1:ℝ) ≤ d*k.succ := by exact_mod_cast Nat.mul_pos hd (Nat.succ_pos k)
        unfold u
        linarith only [he, this]
      refine (step k u (by unfold u; positivity) s t hs ht cover).trans ?_
      refine (add_le_add (ih _ ht hct) (mul_le_mul_of_nonneg_left hcost (by positivity))).trans ?_
      exact le_of_eq (by rw [pow_succ]; push_cast; ring)
  refine (H (Fintype.card ι) _ univ_nonempty ?_).trans (sub_le_self _ (by positivity))
  rw [card_univ, ← pow_mul, mul_comm, pow_mul]
  exact (Nat.lt_pow_self (one_lt_pow₀ (by decide) (by positivity))).le

/-- Recast chaining for a call estimate on pairs. -/
lemma bound_of_call (x : ι → Fin d → Tor) (hd : 0 < d) (hR : 0 < R)
    (hx : ∀ i j l, dist (x i l) (x j l) ≤ R/4) (hB : 0 ≤ B)
    (m : Finset ι → ℝ) (base : ∀ i, m {i} ≤ 0)
    (call : ι → ι → ℝ → ℝ)
    (join : ∀ (s t : Finset ι), s.Nonempty → t.Nonempty →
      ∀ f : ι → ι, (∀ i, f i ∈ t) → ∀ v, 0 ≤ v →
      m s ≤ m t + v + ∑ i ∈ s, call i (f i) v)
    (tail : ∀ (i j : ι) (r u : ℝ), 0 < r → 0 ≤ u → (∀ l, dist (x i l) (x j l) ≤ r) →
      call i j (B*√√r*u) ≤ B*√√r * exp (-u)) :
    m univ ≤ 36*d*(B*√√R) := by
  apply bound x hd hR hx (by positivity) m base
  intro k u hu s t hs ht cover
  choose f hf hf' using cover
  have heq : B*√√(R/16^k) = B*√√R/2^k := by
    rw [sqrt_div hR.le, sqrt_div (sqrt_nonneg _),
      show (16:ℝ)^k = ((2^k)^2)^2 by
        rw [show (16:ℝ) = (2^2)^2 by norm_num, pow_right_comm _ 2 k, pow_right_comm _ 2 k],
      sqrt_sq (by positivity), sqrt_sq (by positivity), mul_div_assoc]
  rw [← heq]
  refine (join _ _ hs ht f hf (B*√√(R/16^k)*u) (by positivity)).trans ?_
  refine (add_le_add le_rfl (sum_le_sum fun i _ => tail i _ _ _ (by positivity) hu (hf' i))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Chain

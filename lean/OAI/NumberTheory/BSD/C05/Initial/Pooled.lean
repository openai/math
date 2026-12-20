module

public import OAI.NumberTheory.BSD.C05.Sep.Pooled
public import OAI.NumberTheory.BSD.C05.Sep.Bits
public import OAI.NumberTheory.BSD.C05.Initial.PermForm
public import OAI.NumberTheory.BSD.C05.Frame.Opening
import OAI.NumberTheory.BSD.C05.Flags.Width
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR hiding charge
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.Sep
open Finset hiding pair_comm
open scoped BigOperators

variable {L : Type*} [RankLat L]

theorem OAI.NumberTheory.HeckeWeil.AR.InCap.size_le_sqrt_total_mul {K : ℝ} {x : F L}
    (hx : InCap (-K) K x) (hK : 0 ≤ K) :
    size x ≤ √(total L) * K := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hK)
  rw [mul_pow, Real.sq_sqrt (total_nonneg L)]
  have h := pair_mono_diff hx.1 hx.2
  rw [pair_self, pair_anchor, pair_anchor, pair_anchor_left, len_anchor, rate_F] at h
  linarith only [h]

variable {ι P : Type} [Fintype ι] [Fintype P]

namespace OAI.NumberTheory.ShaFiniteness.Blocks

variable (b : Blocks L ι) (n : ℕ) (π : ι → Equiv.Perm P) (x y : F L)

open EllipticRank.Inv.Palette in
theorem pooled_le_expect [DecidableEq P] :
    b.pooled n π x ≤ n * 𝔼 z, b.width x (charge π z) := by
  rw [pooled_eq]
  refine le_trans (expect_le_expect fun z _ => b.width_sum_le x univ (fun t => charge π (z t))) ?_
  rw [expect_sum_comm]
  simp_rw [fun (i : Fin n) =>
    expect_coord (X := fun _ : Fin n => P ⊕ P → Bool) i (fun z => b.width x (charge π z))]
  simp

theorem pooled_zero : b.pooled n π 0 = 0 := by simp [pooled]

theorem pooled_nonneg : 0 ≤ b.pooled n π x := by
  classical
  rw [pooled_eq]
  exact expect_nonneg fun _ _ => b.width_nonneg ..

variable [Nonempty P]

theorem expect_sq_size_flag_sum_charge [DecidableEq P] :
    𝔼 z : Fin n → P ⊕ P → Bool, size (b.flag (∑ t, charge π (z t))) ^ 2 = n * total L := by
  simp only [size_flag_sq, expect_sum_comm, ← mul_expect, expect_sum_charge_sq, ← sum_mul, b.mass]
  rw [mul_comm]

theorem expect_size_flag_sum_charge_le [DecidableEq P] :
    𝔼 z : Fin n → P ⊕ P → Bool, size (b.flag (∑ t, charge π (z t))) ≤ √(n * total L) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [mul_one, one_pow, Fintype.expect_const, expect_sq_size_flag_sum_charge] using
    expect_mul_sq_le_sq_mul_sq univ
      (fun z : Fin n → P ⊕ P → Bool => size (b.flag (∑ t, charge π (z t)))) (fun _ => 1)

theorem abs_pooled_sub_le :
    |b.pooled n π x - b.pooled n π y| ≤ 2 * √(n * total L) * dist x y := by
  classical
  rw [pooled_eq, pooled_eq, ← expect_sub_distrib]
  refine (abs_expect_le ..).trans ?_
  refine le_trans (expect_le_expect fun z _ => b.abs_width_sub_left x y (∑ t, charge π (z t))) ?_
  rw [← expect_mul, ← mul_expect]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.expect_size_flag_sum_charge_le n π) zero_le_two) dist_nonneg

theorem pooled_le : b.pooled n π x ≤ 2 * √(n * total L) * size x := by
  simpa only [pooled_zero, sub_zero, dist_origin] using
    (le_abs_self _).trans (b.abs_pooled_sub_le n π x 0)

theorem pooled_le_of_inCap {K : ℝ} (hK : 0 ≤ K) (hx : InCap (-(K * √n)) (K * √n) x) :
    b.pooled n π x ≤ 2 * K * n * total L := by
  refine (b.pooled_le n π x).trans ((mul_le_mul_of_nonneg_left
    (hx.size_le_sqrt_total_mul (mul_nonneg hK (Real.sqrt_nonneg _))) (by positivity)).trans_eq ?_)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_mul hn]
  calc
    _ = 2 * K * √n ^ 2 * √(total L) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hn, Real.sq_sqrt (total_nonneg L)]

theorem expect_width_charge_lower [DecidableEq P] (htot : total L = 1) (hn : 0 < n)
    {δ : ℝ} (hp : 3 * δ * n ≤ b.pooled n π x)
    (h : dist x y ≤ δ * √n) :
    δ ≤ 𝔼 z, b.width y (charge π z) := by
  have hm := (le_abs_self _).trans (b.abs_pooled_sub_le n π x y)
  rw [htot, mul_one] at hm
  have est : b.pooled n π x - b.pooled n π y ≤ 2 * δ * n := by
    refine hm.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
    calc
      _ = 2 * δ * √n ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hn)
  exact le_trans (by linarith only [hp, est]) (b.pooled_le_expect n π y)

end OAI.NumberTheory.ShaFiniteness.Blocks

namespace OAI.NumberTheory.BSD.GFrame

open ShaFiniteness.Stage.Obj (Bits)

omit [Fintype ι] in
private theorem factor (π : ι → Equiv.Perm P) (s : P ⊕ P → Bool) :
    ∃ (y : Bits P) (d : Bits P → ℝ), charge π s = fun i => d (y ∘ π i) := by
  let enc : Bool → ZMod 2 := fun b => if b then 1 else 0
  let dec : ZMod 2 → Bool := fun j => decide (j = 1)
  have inv (b) : dec (enc b) = b := by cases b <;> simp [enc, dec]
  refine ⟨fun p => enc (s (.inr p)), fun t =>
    (∑ p, sign (s (.inl p)) * sign (dec (t p))) / √(Fintype.card P), ?_⟩
  ext i
  simp only [charge, Function.comp_apply, inv]

theorem Opening.of_pooled [Nonempty P] {b : Blocks L ι} {ok : F L → Prop}
    {π : ι → Equiv.Perm P} {c : Pair P → ι → ℝ} {X} {n : ℕ} {δ C : ℝ}
    (htot : total L = 1) (hn : 0 < n)
    (hc : ∀ z, ∃ a, ∀ i, c z i = permBilin (π i) z.1 z.2 + a)
    (hp : 3 * δ * n ≤ b.pooled n π X)
    (hq : ∀ {κ : Type} [Fintype κ] [LinearOrder κ] (y : Bits P) (r : Bits P → κ),
      let Y := (b.coarsen fun i => r (y ∘ π i)).grF X
      ok Y ∧ dist X Y ≤ C) :
    Opening ok b.flag c X (√n) δ C := by
  classical
  have he (s) (Y) : pair (b.flag (c (signPair s))) Y + pair (b.flag (-c (signPair s))) Y =
      -b.width Y (charge π s) := by
    obtain ⟨a, ha⟩ := hc (signPair s)
    have h : c (signPair s) = charge π s + fun _ => a := funext ha
    rw [← b.width_add_const Y (charge π s) a, ← h, Blocks.width,
      pair_comm _ Y, pair_comm _ Y]
    ring
  constructor
  · intro s
    obtain ⟨y, d, hd⟩ := factor π s
    let e := Fintype.equivFin (Bits P)
    let p (i : ι) := e (y ∘ π i)
    have fac : charge π s = (d ∘ e.symm) ∘ p := by
      ext i
      simp [hd, p]
    exact ⟨(b.coarsen p).grF X, (hq y e).1, (hq y e).2, by
      rw [he, fac, ← b.width_coarsen _ p, ((b.coarsen p).fits_grF X).width_eq_zero, neg_zero]⟩
  · intro Y _ h
    simp only [he, expect_neg_distrib, neg_le_neg_iff]
    exact b.expect_width_charge_lower n π X Y htot hn hp h

end OAI.NumberTheory.BSD.GFrame

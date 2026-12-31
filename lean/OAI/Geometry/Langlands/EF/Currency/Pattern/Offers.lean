module

public import OAI.Geometry.Langlands.EF.Currency.Batch
public import OAI.Geometry.Langlands.EF.World
import OAI.Geometry.Langlands.EF.Template.Lemmas
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Obtain a fixed batch from template principle

Turn the fee test into a length comparison with a finite set
of offers: each picks at most one coin and one filler.
Choose a packet sufficiently large that its records can be
indexed in m bits (m the number of copies).
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

namespace Pattern

open Template

variable {V D J : Type} (p : Pattern V D J)

open Classical in
private def offer (c : Option J × (V × V)) : Links V J → ℕ
  | .inl j => if some j = c.1 then p.cash else 0
  | .inr i => if i = c.2 then ⌈p.budget / p.fee i⌉₊ else 0

private lemma offer_coins [Finite J] (c) : ∑ᶠ j, p.offer c (.inl j) ≤ p.cash := by
  classical
  let := Fintype.ofFinite J
  rcases c with ⟨_|j, i⟩ <;>
    simp [offer, finsum_eq_sum_of_fintype]

private lemma offer_charge [Finite V] (c) :
    p.charge (p.offer c) ≤ p.budget + p.fees := by
  classical
  rw [charge, finsum_eq_single _ c.2]
  · simp only [offer, ite_eq_left]
    have t := Nat.ceil_lt_add_one (div_nonneg p.nonneg (p.pos c.2).le)
    have t' : p.fee c.2 ≤ p.fees := FS.single_le_sum (fun i => (p.pos i).le) _
    calc
      _ ≤ (_ + 1) * p.fee c.2 :=
        mul_le_mul_of_nonneg_right t.le (p.pos _).le
      _ ≤ _ := by rw [add_mul, div_mul_cancel₀ _ (p.pos _).ne', one_mul]; gcongr
  · intro i hi
    simp [offer, hi]

private lemma budget_covered [Finite V] [Finite J]
    (d) (j : Option J) (i : V × V) (hi : d i.1 i.2 = p.fee i) :
    p.budget + p.tip d j ≤ length p.supply (p.offer (j,i)) d := by
  classical
  rw [length, FS.sum_sum_type, add_comm]
  apply add_le_add
  · cases j with
    | none => simp [offer, tip]
    | some j =>
      rw [finsum_eq_single _ j]
      · simp [offer, supply, tip]
      · intro j' hj; simp [offer, hj]
  · rw [finsum_eq_single _ i]
    · simp only [offer, supply, Sum.elim_inr, ends, hi, ite_eq_left]
      exact (div_le_iff₀ (p.pos i)).mp (Nat.le_ceil _)
    · intro i' hi'; simp [offer, hi']

private lemma length_smul {E : Type} [Finite E]
    (f : E → Bool → V) (y : E → ℕ) (a : ℝ) (d : V → V → ℝ) :
    length f y (fun x z => a * d x z) = a * length f y d := by
  rw [length, length, FS.mul_sum]
  exact finsum_congr fun _ => mul_left_comm ..

variable [Finite V] [Finite J]

private lemma lengthTest [Finite D] [Nonempty V] (W : World) (test : p.Test W.Has) :
    LengthTest p.demand p.supply (@W.Has) p.want p.offer := by
  intro d hd
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => d i.1 i.2 / p.fee i)
  let r := d i.1 i.2 / p.fee i
  have h x y : d x y ≤ r * p.fee (x,y) := (div_le_iff₀ (p.pos _)).mp (hi (x,y))
  by_cases hr : 0 < r
  · have hr' := inv_pos.mpr hr
    obtain ⟨j, hj⟩ := test _ (W.smul hd hr'.le) (fun x y => (inv_mul_le_iff₀ hr).mpr (h x y))
    refine ⟨(j,i), (mul_le_mul_iff_right₀ hr').mp ?_⟩
    rw [← length_smul, ← length_smul]
    refine hj.trans (p.budget_covered _ j i ?_)
    exact (inv_mul_eq_iff_eq_mul₀ hr.ne').mpr (div_mul_cancel₀ _ (p.pos _).ne').symm
  · have z x y : d x y = 0 :=
      le_antisymm ((h x y).trans
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hr) (p.pos _).le)) (hd.nonneg x y)
    exact ⟨(none,i), by simp [length, z]⟩

private lemma fit_of_bounds {U P m : ℕ} {k : ℤ} {z : Links V J → ℕ}
    {ε : ℝ} (hε : 0 < ε) (hp : U * p.fees ≤ ε*P)
    (b : Bounds (Set.range Sum.inr) p.offer U P 1 m k z) :
    p.Fit U ε m (splitOffset k) z := by
  have w e : z e ≤ m * U := (b.width e).trans (mul_comm ..).le
  rcases b.exp.lt_or_eq with low | high
  · obtain ⟨f, hy, hc⟩ := b.good low
    simp only [Nat.div_one, ← finsum_eq_sum_of_fintype] at hy hc
    refine ⟨w, ?_, ?_⟩
    · refine (FS.sum_le (fun j => hc (.inl j) (by simp))).trans ?_
      rw [FS.sum_comm]
      refine (FS.sum_le (fun i => p.offer_coins (f i))).trans ?_
      rw [FS.sum_const, Nat.card_fin, smul_eq_mul]
    · apply le_add_of_le_of_nonneg _ (by positivity)
      refine (p.charge_le_add (y := fun e => ∑ᶠ i, p.offer (f i) e) (fun _ => hy _)).trans ?_
      rw [charge_sum]
      refine (add_le_add (FS.sum_le fun i => p.offer_charge (f i)) le_rfl).trans ?_
      rw [FS.sum_const, Nat.card_fin, nsmul_eq_mul, base]
      exact le_of_eq (by ring)
  · refine ⟨w, ?_, ?_⟩
    · simp [show ∀ j, z (.inl j) = 0 from fun _ => b.bad high _ (by simp)]
    · rw [level_splitOffset, high]
      apply le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) p.base_nonneg)
      refine (p.charge_le (fun _ => w _)).trans ?_
      rw [Nat.cast_mul, mul_assoc, Nat.cast_mul, ← mul_assoc ε, mul_comm (ε*_)]
      gcongr

open Filter in
private lemma choose_m (P U k c : ℕ) (hc : 0 < c) :
    ∃ m, 0 < m ∧ c ∣ m ∧ (2*(P*m)+1) * (U*m+1)^k ≤ 2^m := by
  let d := 2 + 2*k
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt d one_lt_two).eventually
      (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let m := c * (a + 2*P + U + 1)
  have hm : a + 2*P + U + 1 ≤ m := Nat.le_mul_of_pos_left _ hc
  have h (x : ℕ) (hx : x < m) : x*m+1 ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right hx (by omega)
  refine ⟨m, by omega, dvd_mul_right .., ?_⟩
  rw [← mul_assoc]
  refine (Nat.mul_le_mul (h (2*P) (by omega))
    (Nat.pow_le_pow_left (h U (by omega)) _)).trans ?_
  rw [← pow_mul, ← pow_add]
  have ht : (m:ℝ)^d / 2^m ≤ 1 := ha m (by omega)
  exact_mod_cast (div_le_one (by positivity)).mp ht

theorem obtain_batch [Finite D] [Nonempty V] (W : World)
    (test : p.Test W.Has) (tpl : TemplatePrinciple (@W.Has)) :
    ∃ U, ∀ ε : ℝ, 0 < ε → ∃ m, 0 < m ∧ Nonempty (p.Batch U ε m) := by
  obtain ⟨i, ht⟩ := Finite.exists_max (fun i => ∑ᶠ e, p.offer i e)
  let U := 2 * (∑ᶠ e, p.want e) + (∑ᶠ e, p.offer i e) + 2
  refine ⟨U, fun ε hε => ?_⟩
  obtain ⟨P, hP⟩ := exists_nat_gt (U * p.fees / ε)
  have hP' := (div_nonneg (mul_nonneg (Nat.cast_nonneg U) p.fees_nonneg) hε.le).trans_lt hP
  obtain ⟨c, hc, t⟩ := tpl _ _ (Set.range Sum.inr)
    (Set.range_nonempty _)
    (fun _ eq u v => eq _ (Set.mem_range_self (u,v)))
    _ _ (p.lengthTest W test) _ ht P 1 (by exact_mod_cast hP') zero_lt_one
  obtain ⟨m, hm, hmc, bound⟩ := choose_m P U (Nat.card (Links V J)) c hc
  obtain ⟨s, bs⟩ := t m hm hmc (scale m p.want) (fun _ => le_rfl)
  refine ⟨m, hm, batch_of_packet s (fun r hr =>
    p.fit_of_bounds hε ((div_lt_iff₀' hε).mp hP).le (bs r hr)) ?_⟩
  exact le_trans (s.card_le (fun r hr => ⟨(bs r hr).exp, (bs r hr).width⟩)) bound

end Pattern

end OAI.Geometry.Langlands.EF.Currency

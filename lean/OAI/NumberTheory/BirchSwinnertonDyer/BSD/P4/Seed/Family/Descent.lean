module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Family
open Filter Topology BSD.Bound

variable {I : Type} {R : I → Type*} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)]
variable {u : I → ℝ} {L : ∀ i, Lab (R i)} (F : Family L u)
variable (T : ∀ i, Trial (L i) (ramp u i)) (B : ∀ i, Recovery (L i))

include F in
private theorem kappa_np (hb : NP u (fun i => (T i).b)) :
    NP u (fun i => (T i).kappa) := by
  have hd : NP u (fun i _ => (L i).d) := by
    simp only [F.base]
    exact NP.const _
  have hn : NP u (fun _ n => n+1) := NP.idx.add (NP.const 1)
  exact hn.add ((((NP.const 4).mul hb.accumulate).comp hn).mul hd)

private theorem rank_prep (hb : NP u (fun i => (T i).b)) (ht : F.Good (fun i => (T i).x)) :
    ∀ᶠ n in atTop, ∀ i,
      (L i).r (prep (T i).x (n+1) - prep (T i).x n) ≤ 7*Real.exp (-ramp u i n) := by
  let a := fun i n => exps (T i).b (n+1)
  let δ := fun i n => prep (T i).x (n+1) - prep (T i).x n
  have hgood : F.Good (fun i n => (L i).dil (a i n) (δ i n)) :=
    ((ht.prepare.shift 1).sub ht.prepare).dilate
      (hb.accumulate.comp (NP.idx.add (NP.const 1)))
  have hsmall (i : I) (n : ℕ) :
      ((L i).test atTwo (deep (ramp u i n))).ρ.Bound (a i n) (δ i n)
        (4*Real.exp (-ramp u i n)) := by
    have ask : Ask (ramp u i n) atTwo (deep (ramp u i n)) := by
      refine ⟨?_, le_rfl⟩
      change ((2 : ℕ) : ℝ) ≤ _
      norm_num
      linarith [ramp_nn u i n]
    have mono : ramp u i n ≤ ramp u i (n+1) := ramp_mono u i (Nat.le_succ n)
    refine (prep_diff (T i).clears ((T i).pass ask) ((T i).pass (ask.mono mono))).weaken ?_
    linarith [Real.exp_le_exp.mpr (neg_le_neg mono)]
  filter_upwards [F.loss hgood (fun i n => (hsmall i n).clears)] with n hn
  intro i
  change (L i).r (δ i n) ≤ _
  rw [← (L i).r_dil (a i n)]
  exact (hn i).trans ((add_le_add (hsmall i n).le le_rfl).trans (by linarith))

/-- Descent for a family at u, given trials and recoveries (good in
the bumped parameter). -/
theorem descend (hb : NP u (fun i => (T i).b))
    (ht : F.Good (fun i => (T i).x)) (hr : F.Good (fun i => (B i).x)) :
    ∃ y : ∀ i, R i, F.Good (fun i _ => y i) ∧
      ∀ i, y i ∈ (L i).A ∧ (L i).Holds (y i) 1 ∧
        ∀ p m, ((L i).test p m).Pass 0 (y i) 1 0 := by
  have hκ := kappa_np F T hb
  let S := fun i => (T i).pair (B i)
  have hg : F.Good (fun i => (S i).G) :=
    good_G S ht.prepare (F.reindex hr hκ).prepare
  have step : ∀ᶠ n in atTop, ∀ i,
      (L i).r ((S i).G (n+1) - (S i).G n) ≤ 28*Real.exp (-ramp u i n) := by
    filter_upwards [rank_prep F T hb ht] with n hn
    intro i
    exact ((S i).rank_G_diff _ _).trans
      ((mul_le_mul_of_nonneg_left (hn i) (by norm_num)).trans (by linarith))
  obtain ⟨y, hy, tail⟩ := complete_tail (by norm_num) hg step
  refine ⟨y, hy, fun i => ?_⟩
  have hv := ramp_top u i
  have hk := hκ.pointwise i
  refine (T i).limit (B i) hv ?_ (tail i).1 ?_
    (F.den_small (hy.sub hg) i _ (tail i).2)
  · filter_upwards [hk.eventually_le_exp_mul hv zero_lt_one] with n hn
    rw [one_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hn
    exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
  · have hu := (hk.tendsto_mul_exp_neg hv).const_mul (2*28)
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) ((L i).nonneg _)) ?_
    filter_upwards [(tail i).2] with n hn
    rw [mul_left_comm (2*28)]
    exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

/-! ## Assembling the recoveries by CRT -/

private theorem cop_prod (p : Nat.Primes) (s : Finset Nat.Primes) (h : p ∉ s) :
    (p : ℕ).Coprime (∏ q ∈ s, (q : ℕ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    rw [Finset.mem_insert, not_or] at h
    exact ((Nat.coprime_primes p.2 q.2).mpr (fun e => h.1 (Subtype.ext e))).mul_right
      (ih h.2)

private theorem coefficient (u : I → ℝ) (p : Nat.Primes) (s : Finset Nat.Primes)
    (h : p ∉ s) : ∃ b : ℕ → ℕ, NM u (fun _ n => b n) ∧
      (∀ n, b n ≡ 1 [MOD (p : ℕ)^n]) ∧
      (∀ n, ∀ q ∈ s, b n ≡ 0 [MOD (q : ℕ)^n]) := by
  let z := ∏ q ∈ s, (q : ℕ)
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => q.2.ne_zero)
  let b := fun n => Nat.chineseRemainder ((cop_prod p s h).pow n n) 1 0
  refine ⟨fun n => b n, (NP.idx.pow_base (p*z)).of_le ?_,
    fun n => (b n).2.1, fun n q hq => ?_⟩
  · intro _ n
    rw [mul_pow]
    exact (Nat.chineseRemainder_lt_mul _ _ _ (pow_ne_zero _ p.2.ne_zero) (pow_ne_zero _ hz)).le
  · exact (b n).2.2.of_dvd (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hq) _)

section
variable {S : Type*} [Ring S] [Algebra ℚ S] (M : Lab S) {x y : S} {b : ℕ}

private theorem mix_flag (hx : M.Holds x 1) (hy : M.Holds y 1) (b : ℕ) :
    M.Holds (x + b • (y-x)) 1 := by
  constructor
  · rw [mul_add, mul_smul_comm, mul_sub, hy.head, hx.head, sub_self, smul_zero, add_zero]
  · rw [add_mul, smul_mul_assoc, sub_mul, hy.tail, hx.tail, sub_self, smul_zero, add_zero]

private theorem mix_benchmark {p : Nat.Primes} {m c : ℕ}
    (hx : x ∈ M.A) (hy : y ∈ M.A)
    (hb : b ≡ c [MOD (p : ℕ)^m])
    (ht : (M.test p m).Pass 0 (x + c • (y-x)) 1 0) :
    (M.test p m).Pass 0 (x + b • (y-x)) 1 0 := by
  have h := M.A.sub_mem hy hx
  have hρ : (M.test p m).ρ.Bound 0 ((x + b • (y-x)) - (x + c • (y-x))) 0 := by
    rw [add_sub_add_left_eq_sub]
    exact Gauge.bound_zero_iff.mpr
      ⟨M.A.sub_mem (nsmul_mem h _) (nsmul_mem h _), M.residue _ _ h hb⟩
  simpa only [add_zero] using M.pass_move hρ ht

end

/-- Integral recoveries on a set of primes. Empty set only asserts
availability of integral flag-respecting maps. -/
def Ready (s : Set Nat.Primes) : Prop :=
  ∃ x : ∀ i, ℕ → R i, F.Good x ∧
    (∀ i n, x i n ∈ (L i).A) ∧
    (∀ i n, (L i).Holds (x i n) 1) ∧
    (∀ i n, ∀ p ∈ s, ∀ m ≤ n, ((L i).test p m).Pass 0 (x i n) 1 0)

private theorem ready_many (h₀ : F.Ready ∅) (s : Finset Nat.Primes)
    (h : ∀ p ∈ s, F.Ready {p}) : F.Ready (s : Set Nat.Primes) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | @insert p s hp ih =>
    obtain ⟨x, gx, ix, fx, tx⟩ := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    obtain ⟨y, gy, iy, fy, ty⟩ := h p (Finset.mem_insert_self ..)
    obtain ⟨b, hb, hb₁, hb₀⟩ := coefficient u p s hp
    refine ⟨fun i n => x i n + b n • (y i n - x i n),
      gx.add (F.nsmul (gy.sub gx) hb), ?_,
      fun i n => mix_flag _ (fx i n) (fy i n) _, ?_⟩
    · intro i n
      exact (L i).A.add_mem (ix i n) (nsmul_mem ((L i).A.sub_mem (iy i n) (ix i n)) _)
    · intro i n q hq m hm
      rcases Finset.mem_insert.mp hq with e|hq
      · subst q
        refine mix_benchmark _ (ix i n) (iy i n) ((hb₁ n).of_dvd (pow_dvd_pow _ hm)) ?_
        rw [one_smul, add_sub_cancel]
        exact ty i n p rfl m hm
      · refine mix_benchmark _ (ix i n) (iy i n) ((hb₀ n q hq).of_dvd (pow_dvd_pow _ hm)) ?_
        rw [zero_smul, add_zero]
        exact tx i n q hq m hm

/-- Descent using only one-prime recoveries. -/
theorem descend_local (hb : NP u (fun i => (T i).b))
    (ht : F.Good (fun i => (T i).x)) (h₀ : F.Ready ∅)
    (h : ∀ p ∈ bad F.d, F.Ready {p}) :
    ∃ y : ∀ i, R i, F.Good (fun i _ => y i) ∧
      ∀ i, y i ∈ (L i).A ∧ (L i).Holds (y i) 1 ∧
        ∀ p m, ((L i).test p m).Pass 0 (y i) 1 0 := by
  obtain ⟨x, gx, ix, fx, tx⟩ := ready_many F h₀ _ h
  let U : ∀ i, Recovery (L i) := fun i =>
    { x := x i
      clears := fun n => ((L i).zero_clears _).mpr (ix i n)
      flag := fx i
      pass := fun {n p m} hp => by
        rw [F.base] at hp
        exact tx i n p hp m }
  exact descend F T U hb ht gx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Family

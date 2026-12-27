module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor

/-!
# Stopping the searches
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open Filter Topology

def Upper (P : Page) (d : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ -2*(n:ℝ) * P.g 1 n < d + (1:ℝ)

def Enough (P : Page) (ε : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧
    P.v 1 n < (q:ℝ)^n ∧ P.v 1 n * q < ε * (1-q)

variable {P : Page} (h : P.Moments 1)
include h

lemma pos {n} (hn : 0 < n) : 0 < P.v 1 n := by
  obtain ⟨_,_,r⟩ := h.decay
  exact (r _ hn).1

lemma climb :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ ∀ᶠ n in atTop, P.v 1 n < (q:ℝ)^n := by
  obtain ⟨θ,⟨p,t⟩,r⟩ := h.decay
  obtain ⟨q,a,b⟩ := exists_rat_btwn t
  have qp := p.trans a
  refine ⟨q,qp,b,?_⟩
  let M := P.v 1 1 / θ
  have le (n) (hn : 1 ≤ n) : P.v 1 n ≤ M * θ^n := by
    induction n, hn using Nat.le_induction with
    | base => simp [M,p.ne']
    | succ n hn ih =>
      rw [pow_succ,← mul_assoc,mul_comm _ θ]
      exact (r n hn).2.trans (mul_le_mul_of_nonneg_left ih p.le)
  have lim : Tendsto (fun n : ℕ => M * (θ/q)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p.le qp.le)
      ((div_lt_one qp).mpr a)).const_mul M
  filter_upwards [eventually_ge_atTop 1,lim.eventually (gt_mem_nhds zero_lt_one)] with n hn e
  apply (le n hn).trans_lt
  rw [← div_lt_one (pow_pos qp n),mul_div_assoc,← div_pow]
  exact e

lemma zero_limit : Tendsto (P.v 1) atTop (𝓝 0) := by
  obtain ⟨q,p,t,r⟩ := climb h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one p.le t)
    ((eventually_gt_atTop 0).mono fun _ hn => (pos h hn).le) (r.mono fun _ hn => hn.le)

lemma upper_true : Upper P P.r := by
  have e := (zero_limit h).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨n,p,b⟩ := ((eventually_gt_atTop 0).and e).exists
  refine ⟨n,p,?_⟩
  change P.v 1 n < 1/2 at b
  unfold Page.v at b
  linarith

lemma upper_ok {d} (c : Upper P d) : P.r ≤ d := by
  obtain ⟨n,p,b⟩ := c
  have v := pos h p
  unfold Page.v at v
  apply Nat.le_of_lt_succ
  exact_mod_cast (show (P.r : ℝ) < d+1 by linarith)

lemma enough_exists {ε : ℝ} (a : 0 < ε) : ∃ n, Enough P ε n := by
  obtain ⟨q,p,t,r⟩ := climb h
  have lim : Tendsto (fun n => P.v 1 n * q) atTop (𝓝 0) := by
    simpa using (zero_limit h).mul_const (q:ℝ)
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_gt_atTop 0,r,
    lim.eventually (gt_mem_nhds (mul_pos a (sub_pos.mpr t)))] with n b c d
  exact ⟨b,q,p,t,c,d⟩

lemma enough_ok {ε n} (c : Enough P ε n) :
    |P.T 1 n - Real.log P.B| ≤ ε := by
  obtain ⟨p,q,a,b,v,e⟩ := c
  rw [abs_of_nonneg (sub_nonneg.mpr (h.below n))]
  refine (h.error _ _ p ⟨a.le,b⟩ v.le).trans ?_
  rw [← mul_div_assoc]
  have u : P.v 1 n / (n+1) ≤ P.v 1 n :=
    div_le_self (pos h p).le (by simp)
  rw [div_le_iff₀ (sub_pos.mpr b)]
  exact le_trans (mul_le_mul_of_nonneg_right u a.le) e.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus

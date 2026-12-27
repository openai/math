module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Probe

/-!
# Phases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open Set Filter Topology

variable (p : Nat.Primes) {x y : ℝ}

lemma prime_gt_one : (1 : ℝ) < p := by exact_mod_cast p.property.one_lt

lemma prime_pos : (0 : ℝ) < p := by exact_mod_cast p.property.pos

lemma log_prime_pos : 0 < Real.log (p : ℝ) := Real.log_pos (prime_gt_one p)

scoped instance : Fact (0 < Real.log (p : ℝ)) := ⟨log_prime_pos p⟩

lemma phase_mul (hx : 0 < x) (hy : 0 < y) :
    phase p (x*y) = phase p x + phase p y := by
  unfold phase
  rw [Real.log_mul hx.ne' hy.ne', neg_add, AddCircle.coe_add]

lemma phase_div (hx : 0 < x) (hy : 0 < y) :
    phase p (x/y) = phase p x - phase p y := by
  unfold phase
  rw [Real.log_div hx.ne' hy.ne', ← AddCircle.coe_sub]
  congr 1
  abel

lemma phase_one : phase p 1 = 0 := by simp [phase]

lemma phase_prime : phase p p = 0 := by
  unfold phase
  rw [AddCircle.coe_neg, AddCircle.coe_period, neg_zero]

lemma phase_prime_mul (hx : 0 < x) : phase p (p*x) = phase p x := by
  rw [phase_mul p (prime_pos p) hx, phase_prime, zero_add]

lemma phase_div_prime (hx : 0 < x) : phase p (x/p) = phase p x := by
  rw [phase_div p hx (prime_pos p), phase_prime, sub_zero]

lemma phase_zpow_mul (k : ℤ) (hx : 0 < x) : phase p ((p:ℝ)^k*x) = phase p x := by
  have hp : phase p ((p : ℝ)^k) = 0 := by
    rw [phase, AddCircle.coe_eq_zero_iff]
    exact ⟨-k, by rw [neg_smul, zsmul_eq_mul, Real.log_zpow]⟩
  rw [phase_mul p (zpow_pos (prime_pos p) k) hx, hp, zero_add]

lemma phase_exp_neg (t : ℝ) : phase p (Real.exp (-t)) = (t : Phase p) := by
  simp [phase]

lemma phase_eq_iff (hx : 0 < x) (hy : 0 < y) :
    phase p x = phase p y ↔ ∃ k : ℤ, x = (p:ℝ)^k*y := by
  constructor
  · unfold phase
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    rintro ⟨k,h⟩
    refine ⟨k, Real.log_injOn_pos hx (mul_pos (zpow_pos (prime_pos p) k) hy) ?_⟩
    rw [Real.log_mul (zpow_pos (prime_pos p) k).ne' hy.ne', Real.log_zpow, ← zsmul_eq_mul, h]
    abel
  · rintro ⟨k,rfl⟩
    exact phase_zpow_mul p k hy

lemma Phase.exists_between {p : Nat.Primes} (q : Phase p) {a : ℝ} (ha : 0 < a) :
    ∃ x ∈ Ico a (p*a), phase p x = q := by
  obtain ⟨s,⟨hs,hs'⟩,e⟩ := (AddCircle.coe_image_Ico_eq _ (Real.log a)).ge (mem_univ (-q))
  rw [add_comm, ← Real.log_mul (prime_pos p).ne' ha.ne'] at hs'
  refine ⟨_, ⟨(Real.log_le_iff_le_exp ha).mp hs,
    (Real.lt_log_iff_exp_lt (mul_pos (prime_pos p) ha)).mp hs'⟩, ?_⟩
  unfold phase
  rw [Real.log_exp, AddCircle.coe_neg, e, neg_neg]

lemma continuousAt_phase (hx : 0 < x) : ContinuousAt (phase p) x :=
  (AddCircle.continuous_mk' _).continuousAt.comp (Real.continuousAt_log hx.ne').neg

lemma isOpen_phase {s : Set ℝ} (hs : IsOpen s) (hs' : s ⊆ Ioi 0) :
    IsOpen (phase p '' s) := by
  let T := (fun t : ℝ ↦ Real.exp (-t)) ⁻¹' s
  let f (t : ℝ) := (t : Phase p)
  suffices phase p '' s = f '' T from this.symm ▸
    QuotientAddGroup.isOpenMap_coe T (hs.preimage continuous_id.neg.rexp)
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨-Real.log x, ?_, rfl⟩
    simpa only [T, mem_preimage, neg_neg, Real.exp_log (hs' hx)] using hx
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨_, ht, phase_exp_neg p t⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

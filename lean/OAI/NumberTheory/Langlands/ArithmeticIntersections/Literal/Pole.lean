module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Stages
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Roots

/-!
# Projection of a box to the disk

Choose one pole for each cut. Clearing denominators gives a monic equation
whose fibers over the disk are contained in the box.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial BLine Study
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma exists_disk_gen (d : Disk (Cp p)) : ∃ x ∈ algField p, ‖x‖ = d.r := by
  obtain ⟨z,hz⟩ := d.strict
  obtain ⟨x,hx,hd⟩ := exists_alg z d.pos
  exact ⟨x,hx,(Ultra.norm_eq (by rwa [dist_comm, hz])).trans hz⟩

def gen (d : Disk (Cp p)) := (exists_disk_gen d).choose
lemma gen_alg (d : Disk (Cp p)) : gen d ∈ algField p := (exists_disk_gen d).choose_spec.1
@[simp] lemma norm_gen (d : Disk (Cp p)) : ‖gen d‖ = d.r := (exists_disk_gen d).choose_spec.2
lemma gen_ne (d : Disk (Cp p)) : gen d ≠ 0 := norm_pos_iff.mp (by rw [norm_gen]; exact d.pos)

namespace Pole

def outside (d : Disk (Cp p)) (z : Cp p) := (z - d.c) / gen d
def inside (d : Disk (Cp p)) (z : Cp p) := gen d / (z - d.c)

lemma norm_outside (d : Disk (Cp p)) (z : Cp p) :
    ‖outside d z‖ = dist z d.c / d.r := by rw [outside, norm_div, norm_gen, dist_eq_norm]

lemma norm_inside (d : Disk (Cp p)) (z : Cp p) :
    ‖inside d z‖ = d.r / dist z d.c := by rw [inside, norm_div, norm_gen, dist_eq_norm]

lemma outside_le (d : Disk (Cp p)) (z : Cp p) :
    ‖outside d z‖ ≤ 1 ↔ dist z d.c ≤ d.r := by rw [norm_outside, div_le_one d.pos]

lemma inside_le {d : Disk (Cp p)} {z} (h : d.r ≤ dist z d.c) : ‖inside d z‖ ≤ 1 := by
  rwa [norm_inside, div_le_one (d.pos.trans_le h)]

variable (b : Box (Cp p)) {c z : Cp p}

def T (c z : Cp p) :=
  outside b.outer z + ((∑ d ∈ b.holes, inside d z) + c)

def factors (s : Finset (Disk (Cp p))) : (Cp p)[X] :=
  ∏ d ∈ s, (X - C d.c)

def correction (c : Cp p) :=
  (∑ d ∈ b.holes, C (gen d) * factors (b.holes.erase d)) + C c * factors b.holes

def num (c : Cp p) :=
  (X - C b.outer.c) * factors b.holes + C (gen b.outer) * correction b c

def den :=
  C (gen b.outer) * factors b.holes

def eqn (c : Cp p) :=
  (num b c).map C - C X * (den b).map C

lemma base_eqn (c t : Cp p) :
    baseEval (eqn b c) t = num b c - C t * den b := by
  ext
  simp [eqn, baseEval, coeff_C_mul]

lemma factors_degree (s : Finset (Disk (Cp p))) : (factors s).natDegree = s.card := by
  rw [factors, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

lemma num_monic (c : Cp p) :
    (num b c).Monic ∧ (num b c).natDegree = 1 + b.holes.card := by
  have hc : (correction b c).natDegree ≤ b.holes.card := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_sum_le_of_forall_le
      intro d hd
      apply (natDegree_C_mul_le _ _).trans
      rw [factors_degree]
      exact Finset.card_le_card (Finset.erase_subset _ _)
    · exact (natDegree_C_mul_le _ _).trans_eq (factors_degree _)
  have hm : (factors b.holes).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hl := monic_X_sub_C b.outer.c
  have hg := hl.natDegree_mul hm
  rw [natDegree_X_sub_C, factors_degree] at hg
  have h := ((natDegree_C_mul_le (gen b.outer) (correction b c)).trans hc).trans_lt
    (lt_of_lt_of_eq (Nat.lt_add_of_pos_left zero_lt_one) hg.symm)
  exact ⟨(hl.mul hm).add_of_left (degree_lt_degree (by exact h)),
    (natDegree_add_eq_left_of_natDegree_lt h).trans hg⟩

lemma monic (c : Cp p) : (eqn b c).Monic ∧ 0 < (eqn b c).natDegree := by
  obtain ⟨hm,hg⟩ := num_monic b c
  have h : (C X * (den b).map C).natDegree < ((num b c).map C).natDegree := by
    rw [hm.natDegree_map, hg]
    exact ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
      ((natDegree_C_mul_le _ _).trans_eq (factors_degree _)))).trans_lt (Nat.lt_add_of_pos_left zero_lt_one)
  rw [eqn, natDegree_sub_eq_left_of_natDegree_lt h]
  exact ⟨(hm.map _).sub_of_left (degree_lt_degree h), (Nat.zero_le _).trans_lt h⟩

def Safe (z : Cp p) := ∀ d ∈ b.holes, z ≠ d.c

lemma safe (hz : pt z ∈ b.set) : Safe b z :=
  fun d hd => dist_pos.mp (d.pos.trans_le (hz.2 d hd))

lemma T_le (hc : ‖c‖ ≤ 1) (hz : pt z ∈ b.set) : ‖T b c z‖ ≤ 1 :=
  Ultra.add ((outside_le ..).mpr hz.1)
    (Ultra.add (Ultra.sum zero_le_one (fun d hd => inside_le (hz.2 d hd))) hc)

lemma of_T_le (hc : ‖c‖ ≤ 1) (hs : Safe b z) (ht : ‖T b c z‖ ≤ 1) : pt z ∈ b.set := by
  have out : dist z b.outer.c ≤ b.outer.r := by
    by_contra! hn
    have hi d (hd : d ∈ b.holes) : ‖inside d z‖ ≤ 1 := by
      obtain ⟨h₁,h₂⟩ := b.inside d hd
      apply inside_le
      by_contra! h
      exact not_le.mpr hn (Ultra.trans (h.le.trans h₂) h₁)
    have h := Ultra.sub ht (Ultra.add (Ultra.sum zero_le_one hi) hc)
    rw [T, add_sub_cancel_right, outside_le] at h
    exact not_le.mpr hn h
  refine ⟨out, fun d hd => ?_⟩
  change d.r ≤ dist z d.c
  by_contra! hn
  have hi e (he : e ∈ b.holes.erase d) : ‖inside e z‖ ≤ 1 := by
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
    apply inside_le
    by_contra! h
    refine (dist_triangle_max e.c z d.c).not_gt (max_lt ?_ ?_)
    · rw [dist_comm e.c z]
      exact h.trans_le (b.sep e he d hd hne)
    · rw [dist_comm e.c]
      exact hn.trans_le (b.sep d hd e he (Ne.symm hne))
  have hs' := Ultra.sub (Ultra.sub ht ((outside_le ..).mpr out)) hc
  rw [T, add_sub_cancel_left, add_sub_cancel_right,
    ← Finset.add_sum_erase _ _ hd] at hs'
  have h := Ultra.sub hs' (Ultra.sum zero_le_one hi)
  rw [add_sub_cancel_right, norm_inside, div_le_one (dist_pos.mpr (hs d hd))] at h
  exact not_le.mpr hn h

lemma factors_ne {s : Finset (Disk (Cp p))} (h : ∀ d ∈ s, z ≠ d.c) :
    (factors s).eval z ≠ 0 := by
  simpa [factors, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using h

lemma factors_erase {d} (hd : d ∈ b.holes) :
    factors b.holes = (X - C d.c) * factors (b.holes.erase d) :=
  (Finset.mul_prod_erase _ _ hd).symm

lemma den_ne (hs : Safe b z) : (den b).eval z ≠ 0 := by
  rw [den, eval_mul, eval_C]
  exact mul_ne_zero (gen_ne _) (factors_ne hs)

lemma num_eval (hs : Safe b z) (c : Cp p) :
    (num b c).eval z = T b c z * (den b).eval z := by
  have hc : (correction b c).eval z =
      ((∑ d ∈ b.holes, inside d z) + c) * (factors b.holes).eval z := by
    rw [correction, eval_add, eval_finsetSum, eval_mul, eval_C, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [eval_mul, eval_C, factors_erase b hd, eval_mul, eval_sub, eval_X, eval_C,
      inside, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (hs d hd))]
  rw [num, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_C, hc,
    T, den, eval_mul, eval_C, add_mul (outside _ _)]
  congr 1
  · rw [outside, ← mul_assoc, div_mul_cancel₀ _ (gen_ne _)]
  · ring

lemma factors_zero {s : Finset (Disk (Cp p))} {d} (hd : d ∈ s) :
    (factors s).eval d.c = 0 := by
  rw [factors, eval_prod]
  exact Finset.prod_eq_zero hd (by simp)

lemma pole {d} (hd : d ∈ b.holes) (c : Cp p) :
    (num b c).eval d.c ≠ 0 ∧ (den b).eval d.c = 0 ∧
    (derivative (den b)).eval d.c ≠ 0 := by
  have ne : (factors (b.holes.erase d)).eval d.c ≠ 0 := by
    apply factors_ne
    intro e he
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
    exact dist_pos.mp (d.pos.trans_le (b.sep d hd e he hne.symm))
  refine ⟨?_, by rw [den, eval_mul, factors_zero hd, mul_zero], ?_⟩
  · rw [num, eval_add, eval_mul, factors_zero hd, mul_zero, zero_add, eval_mul, eval_C]
    refine mul_ne_zero (gen_ne _) ?_
    rw [correction, eval_add, eval_mul, factors_zero hd, mul_zero, add_zero, eval_finsetSum,
      Finset.sum_eq_single_of_mem d hd]
    · rw [eval_mul, eval_C]
      exact mul_ne_zero (gen_ne _) ne
    · intro e _ hne
      rw [eval_mul, factors_zero (Finset.mem_erase.mpr ⟨hne.symm,hd⟩), mul_zero]
  · rw [den, factors_erase b hd]
    simpa [derivative_mul] using mul_ne_zero (gen_ne b.outer) ne

lemma fiber (hc : ‖c‖ ≤ 1) {t : Cp p} (ht : ‖t‖ ≤ 1) :
    (baseEval (eqn b c) t).eval z = 0 ↔ pt z ∈ b.set ∧ T b c z = t := by
  rw [base_eqn, eval_sub, eval_mul, eval_C, sub_eq_zero]
  constructor
  · intro h
    have hs : Safe b z := by
      rintro d hd rfl
      obtain ⟨hne,hz,-⟩ := pole b hd c
      rw [hz, mul_zero] at h
      exact hne h
    rw [num_eval b hs] at h
    have he := mul_right_cancel₀ (den_ne b hs) h
    exact ⟨of_T_le b hc hs (by rwa [he]),he⟩
  · rintro ⟨hz,rfl⟩
    exact num_eval b (safe b hz) _

def wronsk (c : Cp p) :=
  derivative (num b c) * den b - num b c * derivative (den b)

lemma wronsk_ne (c : Cp p) : wronsk b c ≠ 0 := by
  rcases Finset.eq_empty_or_nonempty b.holes with h|⟨d,hd⟩
  · simpa [wronsk, num, den, correction, factors, h, derivative_mul] using gen_ne b.outer
  intro hz
  obtain ⟨hn,he,hne⟩ := pole b hd c
  have : (wronsk b c).eval d.c = 0 := by rw [hz, eval_zero]
  rw [wronsk, eval_sub, eval_mul, he, mul_zero, sub_eq_zero, eval_mul] at this
  exact mul_ne_zero hn hne this.symm

lemma wronsk_eq (hz : pt z ∈ b.set) (c : Cp p) :
    (wronsk b c).eval z =
      (derivative (baseEval (eqn b c) (T b c z))).eval z * (den b).eval z := by
  rw [wronsk, base_eqn, map_sub, derivative_C_mul]
  simp only [eval_sub, eval_mul, eval_C, num_eval b (safe b hz)]
  ring

end Pole

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.DFT

/-!
Padé fit (at infinity). Algebraic identities used in reading poles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open FP Hankel Matrix Polynomial

def den (d : ℕ) (ν : ℕ → ℂ) (k : ℕ) :=
  if k = d then (1:ℂ) else
    -∑ j ∈ Finset.range d, invN d (fun i j => ν (i+j)) k j * ν (j+d)

/-- Nonnegative Laurent coefficients of q times strictly-negative series ν. -/
def high (d : ℕ) (q ν : ℕ → ℂ) (j : ℕ) :=
  ∑ k ∈ Finset.range (d+1), if j < k then q k * ν (k-1-j) else 0

def num (d : ℕ) (ν : ℕ → ℂ) := high d (den d ν) ν

/-- Negative Laurent coefficients of q times strictly-negative series ν. -/
def low (d : ℕ) (q ν : ℕ → ℂ) (j : ℕ) :=
  ∑ k ∈ Finset.range (d+1), q k * ν (j+k)

/-- Truncation as a polynomial (so `cut` is evaluation). -/
def pack (k : ℕ) (q : ℕ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range k, C (q j) * X^j

def topPoly (d : ℕ) (ν : ℕ → ℂ) := pack d (num d ν)
def botPoly (d : ℕ) (ν : ℕ → ℂ) := pack (d+1) (den d ν)

section
variable {α : Type} [Code α] {d i : α → ℕ} {ν : α → ℕ → ℂ}

@[fun_prop] lemma fc_den (hd : F d) (hν : FC (fun x : α × ℕ => ν x.1 x.2)) (hi : F i) :
    FC (fun x => den (d x) (ν x) (i x)) := by
  unfold den
  with_reducible_and_instances fun_prop

@[fun_prop] lemma fc_num (hd : F d) (hν : FC (fun x : α × ℕ => ν x.1 x.2)) (hi : F i) :
    FC (fun x => num (d x) (ν x) (i x)) := by
  unfold num high
  with_reducible_and_instances fun_prop

end

lemma eval_pack (k : ℕ) (q : ℕ → ℂ) (z : ℂ) :
    (pack k q).eval z = cut k q z := by
  simp [pack,eval_finsetSum,cut]

private lemma degree_pack (k : ℕ) (q : ℕ → ℂ) : (pack k q).degree < k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,Finset.sum_range_succ, ← pack]
    have h : (k : WithBot ℕ) < ↑(k+1) := by exact_mod_cast Nat.lt_succ_self _
    exact (degree_add_le ..).trans_lt (max_lt (ih.trans h)
      ((degree_C_mul_X_pow_le ..).trans_lt h))

lemma botPoly_sum (d : ℕ) (ν : ℕ → ℂ) :
    botPoly d ν = pack d (den d ν) + X^d := by
  rw [botPoly,pack,Finset.sum_range_succ, ← pack, den]
  simp

lemma botPoly_monic (d : ℕ) (ν : ℕ → ℂ) : (botPoly d ν).Monic := by
  rw [botPoly_sum,add_comm]
  exact monic_X_pow_add (degree_pack ..)

lemma botPoly_degree (d : ℕ) (ν : ℕ → ℂ) : (botPoly d ν).natDegree = d := by
  apply natDegree_eq_of_degree_eq_some
  rw [botPoly_sum,degree_add_eq_right_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact degree_pack ..

variable {d : ℕ}

lemma low_zero {ν : ℕ → ℂ} (h : (minor d ν).det ≠ 0) (i : Fin d) :
    low d (den d ν) ν i.val = 0 := by
  let v (i : Fin d) := ν (i.val+d)
  let A := minor d ν
  let x := A⁻¹ *ᵥ v
  have hx (j : Fin d) : den d ν j.val = -(x j) := by
    simp [den,(ne_of_lt j.isLt), ← Fin.sum_univ_eq_sum_range, invN]
    rfl
  have he : A *ᵥ x = v := by
    unfold x
    rw [mulVec_mulVec,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h),one_mulVec]
  rw [low,Finset.sum_range_succ, show den d ν d = 1 by simp [den],
    one_mul, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hx, neg_mul, Finset.sum_neg_distrib]
  have he' : ∑ j, x j * ν (i.val+j.val) = ν (i.val+d) := by
    simp_rw [mul_comm (x _)]
    exact congrFun he i
  rw [he', neg_add_cancel]

lemma low_sub (q ν μ : ℕ → ℂ) (j : ℕ) (d : ℕ) :
    low d q (ν - μ) j = low d q ν j - low d q μ j := by
  simp [low,mul_sub,Finset.sum_sub_distrib]

lemma high_sub (q ν μ : ℕ → ℂ) (j : ℕ) (d : ℕ) :
    high d q (ν - μ) j = high d q ν j - high d q μ j := by
  rw [high,high,high, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_sub]

variable {l : Fin d → ℂ}

lemma weight_vandermonde (m : Fin d → ℂ) (hl : Function.Injective l)
    (q : ℕ → ℂ) (i : Fin d) :
    m i * cut (d+1) q (l i) = ∑ j : Fin d, (vandermonde l).transpose⁻¹ i j *
      low d q (seq m l) j.val := by
  let V := (vandermonde l).transpose
  let w (i : Fin d) := m i * cut (d+1) q (l i)
  have hV : IsUnit V.det := by
    unfold V
    rw [det_transpose,isUnit_iff_ne_zero,det_vandermonde_ne_zero_iff]
    exact hl
  have he : V *ᵥ w = fun j => low d q (seq m l) j.val := by
    ext j
    simp only [mulVec,dotProduct,V,w,transpose_apply,vandermonde_apply,cut,
      low,Hankel.seq, Finset.mul_sum,pow_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  change w i = (V⁻¹ *ᵥ (fun j => low d q (seq m l) j.val)) i
  rw [← he, mulVec_mulVec, V.nonsing_inv_mul hV, one_mulVec]

lemma exact_roots {m : Fin d → ℂ} (hm : ∀ i, m i ≠ 0) (hl : Function.Injective l)
    (i : Fin d) : (botPoly d (seq m l)).eval (l i) = 0 := by
  rw [botPoly,eval_pack]
  have h := weight_vandermonde m hl (den d (seq m l)) i
  simp only [low_zero (minor_ne hm hl), mul_zero, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (hm i)

def principal (m l : Fin d → ℂ) (z : ℂ) := ∑ i, m i / (z - l i)

/-- The Taylor-tail identity at a pole is now a Laurent principal-part identity. -/
lemma rational_error (m : Fin d → ℂ) (q : ℕ → ℂ) (z : ℂ) (hz : ∀ i, z ≠ l i) :
    cut (d+1) q z * principal m l z - cut d (high d q (seq m l)) z =
     ∑ i, m i * cut (d+1) q (l i) / (z-l i) := by
  have eval_high (ν : ℕ → ℂ) :
      cut d (high d q ν) z =
        ∑ k ∈ Finset.range (d+1),
          ∑ j ∈ Finset.range k, q k * ν (k-1-j) * z^j := by
    simp only [cut,high, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (by simp)
    rw [Finset.mem_range] at hk
    ext
    simp
    omega
  rw [eval_high]
  unfold cut
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [Hankel.seq, principal, Finset.mul_sum, Finset.sum_div,
    Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : ∑ j ∈ Finset.range k, q k * (m i * l i ^ (k-1-j)) * z^j =
      (q k * m i) * ∑ j ∈ Finset.range k, z^j * l i ^ (k-1-j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  have h := sub_ne_zero.mpr (hz i)
  rw [mul_div_assoc',div_sub' h, mul_comm (z - l i) (_ * _),
    mul_assoc (q k * m i), geom_sum₂_mul]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

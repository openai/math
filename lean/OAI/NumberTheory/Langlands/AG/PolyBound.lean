module

public import OAI.NumberTheory.Langlands.AG.ByList
public import OAI.NumberTheory.Langlands.AG.Bears
public import OAI.NumberTheory.Langlands.VClosed.VClosed

/-! # Polynomial bounds for norm lists -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Polynomial

lemma coeff_dvd {R : Type*} [CommRing R] (hv : VClosed R)
    {d : R} {p : Polynomial R} (m : p.Monic) (h : ∀ a, p.eval a = 0 → d ∣ a) :
    ∀ i, d ^ (p.natDegree - i) ∣ p.coeff i := by
  have := hv.domain
  induction hn : p.natDegree generalizing p with
  | zero => simp
  | succ n ih =>
    have hd : p.degree ≠ 0 := by rw [degree_eq_natDegree m.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨a, ha⟩ := hv.root p m hd
    have da := h a ha
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr ha
    have mq : q.Monic := by
      have e := m.leadingCoeff
      rwa [leadingCoeff_mul, (monic_X_sub_C a).leadingCoeff, one_mul] at e
    rw [(monic_X_sub_C a).natDegree_mul mq, natDegree_X_sub_C] at hn
    specialize ih mq (fun x hx => h x (by rw [eval_mul, hx, mul_zero])) (by omega)
    intro i
    rw [sub_mul, coeff_sub, coeff_C_mul]
    apply dvd_sub
    · cases i with
      | zero => rw [coeff_X_mul_zero]; exact dvd_zero _
      | succ j => rw [coeff_X_mul, Nat.succ_sub_succ]; exact ih j
    · refine dvd_trans ?_ (mul_dvd_mul da (ih i))
      rw [← pow_succ']
      exact pow_dvd_pow _ (by omega)

lemma coeff_unit {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {d : R} (hd : d ≠ 0)
    {p : Polynomial R} (m : p.Monic) (he : p.eval d = 0)
    (h : ∀ i, d ^ (p.natDegree - i) ∣ p.coeff i) :
    ∃ i < p.natDegree, ∃ a, IsUnit a ∧ p.coeff i = d ^ (p.natDegree - i) * a := by
  choose a ha using h
  rw [eval_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, one_mul] at he
  have e : (∑ i ∈ Finset.range p.natDegree, a i) + 1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero p.natDegree hd)
    rw [add_mul, Finset.sum_mul, one_mul, zero_mul, ← he]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ha, mul_comm (_ ^ _) (a i), mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
  by_contra hn
  have : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [add_comm, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact neg_mem (sum_mem (fun i hi => show ¬ IsUnit (a i) from
      fun u => hn ⟨i, Finset.mem_range.mp hi, _, u, ha i⟩))
  exact this isUnit_one

namespace ValEnv

variable {k : Type} [Field k] {A : ValEnv k}

lemma Bears.dvd {x y : A.R} {r} (hx : A.Bears x r) (h : x ∣ y) (hy : y ≠ 0) :
    r ≤ A.val (A.ι y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨s, hs⟩ := Bears.exists_val (right_ne_zero_of_mul hy)
  rw [(hx.mul hs).2]
  exact le_add_of_nonneg_right hs.nonneg

lemma minVal_coeff [IsAlgClosed A.K] {ι : Type} (p : ι → Polynomial A.R)
    (n : ι → ℕ) (hn : ∀ i, (p i).natDegree = n i)
    (m : ∀ i, (p i).Monic)
    {d : A.R} {r : ℝ} (hd : A.Bears d r)
    (bounds : ∀ i a, (p i).eval a = 0 → a ≠ 0 → r ≤ A.val (A.ι a))
    (eq : ∃ i, (p i).eval d = 0)
    (e : ∀ i, Fin (n i) → ℕ) (N : ℕ) (he : ∀ i j, (n i - j.val) * e i j = N) :
    VHeight.MinVal A (fun ij : Σ i, Fin (n i) => (p ij.1).coeff ij.2 ^ e ij.1 ij.2) (N * r) := by
  have dvd (i) := coeff_dvd (VClosed.of_frac A.K) (m i) (d := d) fun a h =>
    A.dvd_of_val_le hd.1 (by rw [hd.2]; exact bounds i a h)
  constructor
  · rintro ⟨i, j⟩
    refine (hd.pow N).dvd ?_
    rw [← he i j, pow_mul]
    have h := dvd i j
    rw [hn i] at h
    exact pow_dvd_pow_of_dvd h _
  · obtain ⟨i, hi⟩ := eq
    obtain ⟨j, hj, a, u, w⟩ := coeff_unit hd.1 (m i) hi (dvd i)
    rw [hn i] at hj w
    let j' : Fin (n i) := ⟨j, hj⟩
    have b : A.Bears ((p i).coeff j ^ e i j') (N * r) := by
      rw [w, mul_pow, ← pow_mul, he i j']
      simpa only [add_zero] using (hd.pow N).mul (Bears.unit (u.pow (e i j')))
    exact ⟨⟨i, j'⟩, b.1, b.2.symm⟩

end ValEnv

end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.WindGram
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.Sound.WindBound

/-!
# Backward recurrences

Via Cayley-Hamilton on both carriers. With a common integral characteristic
polynomial and controlled determinant, the denominator is a q-power.

This file takes a power trace lemma as input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Wind

open Matrix Rotor TimeGroup

variable {p : ℕ} [Fact p.Prime]

def TracePrinciple (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (t : ℕ → ℤ), (∀ j, (A ^ j).trace = ↑(t j)) →
    ∃ c : ℕ → ℤ, (∀ i, A.charpoly.coeff i = ↑(c i)) ∧
      ∀ B : Matrix J J ℤ_[p], (∀ j, (B ^ j).trace = ↑(t j)) →
        ∀ i, B.charpoly.coeff i = ↑(c i)

private def weight (c : ℕ → ℤ) (i : ℕ) : ℤ := c 0 * c i

section
variable {A J : Type} [CommRing A] [Fintype J] [DecidableEq J]

private theorem relation [Nontrivial A] (M : Matrix J J A) (c : ℕ → ℤ)
    (hc : ∀ i, M.charpoly.coeff i = ↑(c i)) :
    ∑ i : Fin (Fintype.card J + 1), (weight c i.val : A) • M ^ i.val = 0 := by
  have h := aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range, charpoly_natDegree_eq_dim, ← Fin.sum_univ_eq_sum_range] at h
  simp only [weight, Int.cast_mul, ← hc, ← smul_smul, ← Finset.smul_sum, h, smul_zero]

omit [Fintype J] [DecidableEq J] in
private theorem move {m d : ℕ} (c : ℕ → ℤ) (z : Fin (m+1) → Matrix J J A)
    (hd : weight c 0 = ↑d) (h : ∑ i, (weight c i.val : A) • z i = 0) :
    d • z 0 = ∑ i : Fin m, (-weight c (i.val+1)) • z i.succ := by
  rw [Fin.sum_univ_succ] at h
  simp only [Int.cast_smul_eq_zsmul, Fin.val_zero, hd, natCast_zsmul, Fin.val_succ] at h
  simp only [neg_smul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h

private theorem tr {D I : Type} [Fintype D] [Fintype I] {M : Matrix (D × I) (D × I) A}
    {B : Matrix I I ℤ} (h : sumDiag M = B.map Int.cast) :
    M.trace = ↑B.trace := by
  have e : M.trace = (sumDiag M).trace := by
    simp only [Matrix.trace, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  rw [e, h]
  simp [Matrix.trace]
end

variable {K D I : Type} [Group K] [TopologicalSpace K]

private theorem constant {J : Type} [Fintype J] [DecidableEq J]
    {R : Rotor K p J} (h : R.Sound) (L : Refraction R.U)
    (m : ℕ) (hr : 2 * R.rate = m) {q : ℕ}
    {w : TimeGroup K} (hw : scale w = ↑q) {c : ℕ → ℤ}
    (hc : ∀ i, (R.X w).charpoly.coeff i = ↑(c i)) :
    weight c 0 = (↑(q^(m * Fintype.card J)) : ℤ) := by
  have e : (R.X w).det ^ 2 = (q : ℝ)^(m * Fintype.card J) := by
    rw [h.X_time, det_smul, mul_pow, h.det_U L, mul_one, ← hw,
      pow_right_comm, pow_mul]
    congr 1
    unfold scale
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
    rw [← hr, ← mul_assoc]
  rw [det_eq_sign_charpoly_coeff, mul_pow, pow_right_comm, hc] at e
  norm_num at e
  rw [weight, ← sq]
  exact_mod_cast e

variable [GalCompact K] [Stabilizers K]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def frob (q : Nat.Primes) (g : AbsGal ℚ) :=
  g * (place q).aFrob * g⁻¹

structure Counted (R : Rotor K p (D × I)) (l : LieQuotient K)
    (q : Nat.Primes) (t : ℕ → Matrix I I ℤ) : Prop where
  wind : ∃ w : TimeGroup K, ∀ j, Hit l q j (w ^ j)
  arch (j z) : Hit l q j z → sumDiag (R.X z) = (t j).map Int.cast
  padic (j g) : sumDiag (R.P (frob q g ^ j)) = (t j).map Int.cast
  unram : R.Unram (place q)

variable {R : Rotor K p (D × I)} {l : LieQuotient K} {q : Nat.Primes}
  {t : ℕ → Matrix I I ℤ}

private structure Forecast (R : Rotor K p (D × I)) (l : LieQuotient K) (q : Nat.Primes)
    (w : TimeGroup K) (c : ℕ → ℤ) : Prop where
  hit (j) : Hit l q j (w ^ j)
  arch (i) : (R.X w).charpoly.coeff i = ↑(c i)
  padic (g i) : (R.P (frob q g)).charpoly.coeff i = ↑(c i)

private theorem Counted.forecast (hp : TracePrinciple p) (h : R.Sound)
    (ht : Counted R l q t) :
    ∃ w c, Forecast R l q w c := by
  obtain ⟨w,hw⟩ := ht.wind
  obtain ⟨c,hx,hp⟩ := hp _ (R.X w) (fun j => (t j).trace)
    (fun j => by rw [← h.X_pow]; exact tr (ht.arch _ _ (hw j)))
  exact ⟨w,c,hw,hx,fun g => hp _ (fun j => by rw [← h.P_pow]; exact tr (ht.padic j g))⟩

theorem counted_blow (hp : TracePrinciple p) [Nonempty D] [Nonempty I]
    (h : R.Sound) (L : Refraction R.U) (m : ℕ) (hr : 2 * R.rate = m)
    (hl : R.Lesser l) (S : Finset Nat.Primes)
    (hc : ∀ q ∉ S, ∃ t, Counted R l q t) :
    ∃ W : Wind I, W.Blow R l S := by
  choose! t ht using hc
  choose! w c hf using fun q hq => (ht q hq).forecast hp h
  obtain ⟨C,hC⟩ := h.growth_bound
  let W : Wind I := {
    trace := t
    n := Fintype.card (D × I)
    pos := Fintype.card_pos
    k := m * Fintype.card (D × I)
    coef := fun q i => -weight (c q) (i.val + 1)
    C := C
  }
  have sc q (hq : q ∉ S) : scale (w q) = q.val := by simpa using ((hf q hq).hit 1).1
  have k q hq := constant h L m hr (sc q hq) (hf q hq).arch
  refine ⟨W,hl,?_,?_,?_,fun q hq => (ht q hq).unram⟩
  · intro q hq
    have h2 : 2 ≤ (q.val : ℝ) := by exact_mod_cast q.property.two_le
    have h1 : 1 ≤ (q.val : ℝ) := by linarith
    constructor
    · intro i
      have hb := (hC (w q) _ h2 (by rw [sc q hq]; exact h1) (sc q hq).le).2 i
      dsimp only at hb
      rw [(hf q hq).arch, (hf q hq).arch] at hb
      simp only [W, weight, abs_neg]
      exact_mod_cast hb
    · intro j a b
      have hit := (hf q hq).hit j
      have hd : 2 ≤ (q.val : ℝ) ^ (j+1) := by
        simpa using le_trans h2 (le_self_pow₀ h1 (show j+1 ≠ 0 by omega))
      have hb := (hC (w q ^ j) _ hd (hit.1 ▸ one_le_pow₀ h1)
        (hit.1.le.trans (pow_le_pow_right₀ h1 (Nat.le_succ _)))).1 a b
      rw [(ht q hq).arch _ _ hit, map_apply, ← pow_mul, mul_comm] at hb
      dsimp only [W]
      exact_mod_cast hb
  · intro q hq
    refine ⟨(ht q hq).arch, fun z hz => ?_⟩
    refine move (c q) (fun i => R.X (z i)) (k q hq) ?_
    apply h.pass_wind L (w q) z
    · intro i j hij
      rw [sc q hq]
      exact ⟨(hz i j hij).1, (tr ((ht q hq).arch _ _ (hz i j hij))).trans
        (tr ((ht q hq).arch _ _ ((hf q hq).hit _))).symm⟩
    · exact relation _ _ (hf q hq).arch
  · intro q hq g
    refine ⟨fun j => (ht q hq).padic j g, ?_⟩
    have e := move (c q) (fun i => R.P (frob q g) ^ i.val)
      (k q hq) (relation _ _ ((hf q hq).padic g))
    rw [Fin.val_zero, pow_zero] at e
    simp_rw [h.P_pow]
    exact e

end OAI.NumberTheory.Langlands.BlochKato.TP.Wind

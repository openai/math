module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal

/-!
# Basic properties of prime-power and pole sums
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type}

section

variable {q : ι → ℕ} {t : ι → ℕ → ℂ} {m : ℂ → ℝ}

lemma time_eq (q : ι → ℕ) (i : ι × ℕ) :
    time q i = (i.2+1 : ℝ) * Real.log (q i.1) := by
  simp [time, size, Real.log_pow]

lemma atom_eq (q : ι → ℕ) (t : ι → ℕ → ℂ) (i : ι × ℕ) :
    atom q t i = time q i * amp q t i := by
  rw [atom, amp, time_eq]
  push_cast
  simp only [← mul_div_assoc]
  congr 1
  rw [eq_div_iff (by exact_mod_cast i.2.succ_ne_zero)]
  ring

namespace Band
variable (h : Band q)
include h

lemma q_pos (v) : 0 < q v := (by decide : 0 < 2).trans_le (h.two_le _)

lemma size_ge (i : ι × ℕ) : 2 ≤ size q i :=
  (h.two_le _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

lemma size_pos (i : ι × ℕ) : 0 < size q i :=
  lt_of_lt_of_le (by decide) (h.size_ge _)

lemma time_pos (i : ι × ℕ) : 0 < time q i :=
  Real.log_pos (by exact_mod_cast h.size_ge i)

lemma exp_time (i : ι × ℕ) : Real.exp (time q i) = size q i :=
  Real.exp_log (by exact_mod_cast h.size_pos _)

lemma finite_size (n : ℕ) : {i | size q i = n}.Finite := by
  obtain ⟨d,hd⟩ := h.thin
  by_contra hinf
  obtain ⟨s,hs,fin,hc⟩ := (Set.Infinite.exists_subset_ncard_eq hinf (d+1))
  have hle := hd n fin.toFinset (fun _ hi => hs (fin.mem_toFinset.mp hi))
  rw [← Set.ncard_eq_toFinset_card _ fin, hc] at hle
  omega

lemma finite_time (x : ℝ) : {i | time q i ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊Real.exp x⌋₊).preimage' (f := size q) (fun n _ => h.finite_size n)).subset ?_
  intro i hi
  exact Nat.le_floor ((h.exp_time i).symm.le.trans (Real.exp_le_exp.mpr hi))

lemma finite_q (x : ℝ) : {v | (q v : ℝ) ≤ x}.Finite :=
  ((h.finite_time (Real.log x)).image Prod.fst).subset (fun v hv => by
    refine ⟨(v,0), ?_, rfl⟩
    simpa [time_eq] using Real.log_le_log (by exact_mod_cast h.q_pos v) hv)

lemma finite_response {φ : ℝ → ℂ} (c : HasCompactSupport φ) (a : ι × ℕ → ℂ) :
    (Function.support fun i => a i * φ (time q i)).Finite := by
  obtain ⟨x,hx⟩ := c.bddAbove
  exact (h.finite_time x).subset fun _ hi => hx (subset_tsupport _
    (right_ne_zero_of_mul hi))

end Band

variable {ι' : Type} (e : ι' ≃ ι)

lemma Band.reindex (h : Band q) : Band (q ∘ e) where
  two_le v := h.two_le _
  thin := by
    obtain ⟨d,hd⟩ := h.thin
    refine ⟨d, fun n s hs => ?_⟩
    let emb := (e.prodCongr (Equiv.refl ℕ)).toEmbedding
    rw [← Finset.card_map (f := emb)]
    exact hd n _ (by simpa only [Finset.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] using! hs)

lemma Carrier.reindex (h : Carrier q t) : Carrier (q ∘ e) (t ∘ e) where
  toBand := h.toBand.reindex e
  weil :=
    let ⟨C, hC⟩ := h.weil
    ⟨C, fun i => hC (e i.1, i.2)⟩

lemma Radio.reindex (h : Radio q t m) : Radio (q ∘ e) (t ∘ e) m where
  toCarrier := h.toCarrier.reindex e
  finite := h.finite
  weak_left := h.weak_left
  loud := h.loud
  play φ c hc s p := by
    have hp := h.play φ c hc s p
    rw [← finsum_comp_equiv (e.prodCongr (Equiv.refl ℕ))] at hp
    exact hp

lemma Beacon.reindex (h : Beacon q t m) : Beacon (q ∘ e) (t ∘ e) m :=
  ⟨h.toRadio.reindex e, h.left⟩

lemma sum_abs_le_mass {m : ℂ → ℝ} {s : Finset ℂ} {E : Set ℂ}
    (hs : (s : Set ℂ) ⊆ E) (h : (E ∩ Function.support m).Finite) :
    ∑ z ∈ s, |m z| ≤ ∑ᶠ z ∈ E, |m z| := by
  classical
  rw [finsum_mem_eq_sum_of_subset (t := s ∪ h.toFinset)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => abs_nonneg _)
  · rintro z ⟨hz,hz'⟩
    exact Finset.mem_union_right _ (h.mem_toFinset.mpr ⟨hz, abs_ne_zero.mp hz'⟩)
  · rw [Finset.coe_union, h.coe_toFinset]
    exact union_subset hs inter_subset_left

open Real in
lemma Radio.disk (h : Radio q t m) :
    ∃ C : ℝ, 0 < C ∧ ∀ y R : ℝ, 1 + log (2+|y|) ≤ R →
      ∀ s : Finset ℂ, (∀ z ∈ s, dist z (Complex.I*y) ≤ R) →
      ∑ z ∈ s, |m z| ≤ C * R^2 := by
  obtain ⟨d,c,hc,u⟩ := h.loud
  have c0 : 0 < c := by linarith
  let M := c * (Real.exp 1 * 2 * d.factorial)
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le hc
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num)) (by norm_num))
      (by exact_mod_cast d.factorial_pos))
  have m0 : 0 < M := by linarith
  refine ⟨c*M*(M+1), by positivity, ?_⟩
  intro y R hR s hs
  have hl : 0 ≤ log (2+|y|) := log_nonneg (by linarith [abs_nonneg y])
  have r : 0 < R := by linarith
  have hu := u y (M*R) (by
    rw [show M*R = c * (Real.exp 1 * (2*R) * d.factorial) by dsimp [M]; ring]
    apply mul_le_mul_of_nonneg_left _ c0.le
    have ha := (div_le_iff₀ (by positivity)).mp
      (Real.pow_div_factorial_le_exp (1 + log (2 + log (2+|y|)))
        (by have := log_nonneg (show 1 ≤ 2 + log (2+|y|) by linarith); linarith) d)
    rw [Real.exp_add, Real.exp_log (by linarith)] at ha
    exact ha.trans (by gcongr; linarith))
  refine le_trans (sum_abs_le_mass
    (fun z hz => (hs z hz).trans (le_mul_of_one_le_left r.le hm))
    (h.finite _ (isCompact_closedBall _ _))) (hu.trans ?_)
  rw [show c*M*(M+1) * R^2 = c * (M*R) * (M*R + R) by ring]
  gcongr
  linarith

end

section

open Polynomial

variable {P : Polynomial ℂ} {q d : ℕ}

lemma trailing_zero (h : P.coeff 0 = 1) : P.natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr (.inr (by rw [h]; exact one_ne_zero))

lemma card_reciprocalRoots (h : P.coeff 0 = 1) :
    (reciprocalRoots P).card = P.natDegree := by
  rw [reciprocalRoots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    reverse_natDegree, trailing_zero h, Nat.sub_zero]

lemma reverse_monic (h : P.coeff 0 = 1) : P.reverse.Monic := by
  rw [Monic, reverse_leadingCoeff, trailingCoeff, trailing_zero h, h]

lemma eval_reciprocalRoots (h : P.coeff 0 = 1) (z : ℂ) :
    P.eval z = ((reciprocalRoots P).map fun a => 1 - a*z).prod := by
  by_cases hz : z = 0
  · simp [hz, ← coeff_zero_eq_eval_zero, h]
  let := invertibleOfNonzero hz
  have he : P.reverse.eval (⅟z) * z^P.natDegree = P.eval z :=
    eval₂_reverse_mul_pow (.id ℂ) z P
  have hpow : ((reciprocalRoots P).map fun _ => z).prod = z^P.natDegree := by
    simp [Multiset.map_const',card_reciprocalRoots h]
  rw [← he,(IsAlgClosed.splits _).eval_eq_prod_roots,
    (reverse_monic h).leadingCoeff, one_mul, ← hpow, reciprocalRoots,
    ← Multiset.prod_map_mul]
  simp_rw [sub_mul, invOf_mul_self]

lemma WellTuned.norm_jet (h : WellTuned P q d) (j : ℕ) :
    ‖jet P j‖ ≤ d * Real.sqrt q ^ j := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  calc
    _ ≤ ((reciprocalRoots P).map fun _ => Real.sqrt q ^ j).sum := by
      apply Multiset.sum_map_le_sum_map
      intro a ha
      simp only [Function.comp_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ ha) _
    _ = (reciprocalRoots P).card * Real.sqrt q ^ j := by simp [Multiset.map_const']
    _ ≤ d * Real.sqrt q ^ j := by gcongr; exact h.degree

end

lemma sqrt_size (q : ι → ℕ) (i : ι × ℕ) :
    Real.sqrt (size q i) = Real.sqrt (q i.1) ^ (i.2+1) := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),pow_right_comm,
    Real.sq_sqrt (by positivity),size,Nat.cast_pow]

lemma Band.carrier (hb : Band (q (K := K))) {d : ℕ} {D : EulerProduct K}
    (h : ∀ v, WellTuned (D v) (q v) d) : Carrier q (tones D) :=
  ⟨hb,d,fun i => by rw [sqrt_size]; exact (h _).norm_jet _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

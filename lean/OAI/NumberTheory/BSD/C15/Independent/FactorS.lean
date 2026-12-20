module
public import OAI.NumberTheory.BSD.AG.Unary.Monomial

noncomputable section

namespace OAI.NumberTheory.BSD.C15.Independent

open RankCircuits RankCircuits.EC ShaFiniteness

variable (E : Geo)

/-- A monomial of arbitrary Y exponent. -/
private def monom (i j k : ℕ) : Pt → ℂ := sigmaS ^ i * xS E ^ j * yS E ^ k

private theorem monom_rec (i j k : ℕ) :
    monom E i (j+3) k =
      monom E i j (k+2) - (E.a : ℂ) • monom E (i+4) (j+1) k -
        (E.b : ℂ) • monom E (i+6) j k := by
  funext P
  simp only [monom, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    pow_add, yS_sq]
  ring

variable (K : Amb)

/-- A budget measured in powers of slack. -/
private structure Cheap (r b : ℕ) (R : Pt → ℂ) : Prop where
  mem : R ∈ Sects E 1 r
  cov : Covariant (fun g => E.auto g) K R
  bound : ∀ w P, feeS E 1 r w R P ≤ E.slack w ^ b

namespace Cheap

private theorem zero (r b) : Cheap E K r b 0 where
  mem := Submodule.zero_mem _
  cov := by intro g hg P; simp
  bound w P := by
    rw [(feeS_eq_zero ..).mpr rfl]
    exact pow_nonneg (zero_le_one.trans (E.one_le_slack w)) _

private theorem of_monom (r b i j k : ℕ) (hr : i + j*2 + k*3 = r) (hb : 2*r ≤ b) :
    Cheap E K r b (monom E i j k) := by
  have hr' : i*1 + j*2 + k*3 = r := by simpa
  rw [← hr']
  constructor
  · exact Sects.mul (Sects.mul (Sects.pow (Sects_sigmaS E) i)
      (Sects.pow (Sects_xS E) j)) (Sects.pow (Sects_yS E) k)
  · intro g hg P
    simp only [monom, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow,
      covariant_sigmaS E K g hg, covariant_xS E K g hg, covariant_yS E K g hg]
  · intro w P
    rw [monom, feeS_mul, feeS_mul, feeS_pow, feeS_pow, feeS_pow]
    apply le_trans (b := E.slack w ^ (i + j + 5*k))
    · rw [pow_add, pow_add, pow_mul]
      have hn := zero_le_one.trans (E.one_le_slack w)
      exact mul_le_mul (mul_le_mul
        (pow_le_pow_left₀ (feeS_nonneg ..) (by rw [feeS_sigmaS]; exact E.delta_le ..) _)
        (pow_le_pow_left₀ (feeS_nonneg ..) (feeS_xS ..) _)
        (pow_nonneg (feeS_nonneg ..) _) (pow_nonneg hn _))
        (pow_le_pow_left₀ (feeS_nonneg ..) (feeS_yS ..) _)
        (pow_nonneg (feeS_nonneg ..) _) (by positivity)
    · exact pow_le_pow_right₀ (E.one_le_slack w) (by omega)

variable {E K} {r b b' : ℕ} {R R' : Pt → ℂ}

private theorem mono (h : Cheap E K r b R) (hb : b ≤ b') :
    Cheap E K r b' R :=
  ⟨h.mem, h.cov,
    fun w P => (h.bound w P).trans (pow_le_pow_right₀ (E.one_le_slack w) hb)⟩

private theorem sub (h : Cheap E K r b R) (h' : Cheap E K r b R') :
    Cheap E K r (b+1) (R - R') where
  mem := Submodule.sub_mem _ h.mem h'.mem
  cov := by
    intro g hg P
    simp only [Pi.sub_apply, map_sub, h.cov g hg, h'.cov g hg]
  bound w P := by
    rw [pow_succ', feeS_le_iff, mul_div_assoc, Pi.sub_apply]
    exact (w.v_sub _ _).trans (mul_le_mul (E.slack_basic w).2
      (max_le ((feeS_le_iff ..).mp (h.bound w P)) ((feeS_le_iff ..).mp (h'.bound w P)))
      (le_max_of_le_left (w.v.nonneg _)) (zero_le_one.trans (E.one_le_slack w)))

private theorem ismul (h : Cheap E K r b R) (a : ℤ)
    (ha : ∀ w : World, w.v (a : ℂ) ≤ E.slack w) :
    Cheap E K r (b+1) ((a : ℂ) • R) where
  mem := Submodule.smul_mem _ _ h.mem
  cov := by
    intro g hg P
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_intCast, h.cov g hg]
  bound w P := by
    rw [feeS_smul, pow_succ']
    exact mul_le_mul (ha w) (h.bound w P) (feeS_nonneg ..) (zero_le_one.trans (E.one_le_slack w))

end Cheap

/-- A factorization with both entries within budget. -/
private def Factored (r : ℕ) (U V : Pt → ℂ) (b : ℕ) (f : Pt → ℂ) : Prop :=
  ∃ R T, Cheap E K r b R ∧ Cheap E K r b T ∧ f = U*R + V*T

namespace Factored

variable {E K} {r s m b b' : ℕ} {U V f f' : Pt → ℂ}

private theorem mono (h : Factored E K r U V b f) (hb : b ≤ b') :
    Factored E K r U V b' f := by
  obtain ⟨R, T, hr, ht, rfl⟩ := h
  exact ⟨R, T, hr.mono hb, ht.mono hb, rfl⟩

private theorem sub (h : Factored E K r U V b f) (h' : Factored E K r U V b' f') :
    Factored E K r U V (max b b' + 1) (f-f') := by
  obtain ⟨R, T, hr, ht, rfl⟩ := h.mono (le_max_left b b')
  obtain ⟨R', T', hr', ht', rfl⟩ := h'.mono (le_max_right b b')
  exact ⟨_, _, hr.sub hr', ht.sub ht', by ring⟩

private theorem ismul (h : Factored E K r U V b f) (a : ℤ)
    (ha : ∀ w : World, w.v (a : ℂ) ≤ E.slack w) :
    Factored E K r U V (b+1) ((a : ℂ) • f) := by
  obtain ⟨R, T, hr, ht, rfl⟩ := h
  exact ⟨_, _, hr.ismul a ha, ht.ismul a ha, by rw [smul_add, mul_smul_comm, mul_smul_comm]⟩

variable {i j k : ℕ}

private theorem left (hn : i + j*2 + k*3 = s+r) (hi : s ≤ i) (hb : 2*r ≤ b) :
    Factored E K r (sigmaS ^ s) V b (monom E i j k) :=
  ⟨_, _, Cheap.of_monom E K _ _ (i-s) j k (by omega) hb, Cheap.zero .., by
    simp only [monom, mul_zero, add_zero, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]⟩

private theorem xcase (hs : 2*m < r) (hn : i + j*2 + k*3 = 2*m+r) (hk : k ≤ 1)
    (hb : 2*r ≤ b) :
    Factored E K r (sigmaS ^ (2*m)) (xS E ^ m) b (monom E i j k) := by
  by_cases hi : 2*m ≤ i
  · exact left hn hi hb
  have hj : m ≤ j := by omega
  refine ⟨_, _, Cheap.zero .., Cheap.of_monom E K _ _ i (j-m) k (by omega) hb, ?_⟩
  nth_rw 1 [← Nat.add_sub_of_le hj]
  rw [monom, monom, pow_add]
  ring

private theorem ycase (hs : 3*m < r) (hn : i + j*2 + k*3 = 3*m+r) :
    Factored E K r (sigmaS ^ (3*m)) (yS E ^ m) (2*r+2*j) (monom E i j k) := by
  induction j using Nat.strong_induction_on generalizing i k with
  | h j ih =>
    by_cases hj : j < 3
    · by_cases hi : 3*m ≤ i
      · exact left hn hi (by omega)
      have hk : m ≤ k := by omega
      refine ⟨_, _, Cheap.zero .., Cheap.of_monom E K _ _ i j (k-m) (by omega) (by omega), ?_⟩
      nth_rw 1 [← Nat.add_sub_of_le hk]
      rw [monom, monom, pow_add]
      ring
    · obtain ⟨j, rfl⟩ : ∃ t, j = t + 3 := ⟨j-3, by omega⟩
      rw [monom_rec]
      have h₁ := ih j (by omega) (i := i) (k := k+2) (by omega)
      have h₂ := ih (j+1) (by omega) (i := i+4) (k := k) (by omega)
      have h₃ := ih j (by omega) (i := i+6) (k := k) (by omega)
      exact ((h₁.sub (h₂.ismul _ (fun w => (E.v_coeff w).1))).sub
        (h₃.ismul _ (fun w => (E.v_coeff w).2))).mono (by omega)

variable (E K)

private theorem basis {n : ℕ} (hn : n = s+r) (hs : s < r)
    (hv : (s = 2*m ∧ V = xS E ^ m) ∨ (s = 3*m ∧ V = yS E ^ m))
    (i : Weight n) :
    Factored E K r (sigmaS ^ s) V (3*n) (basisS E n i).val := by
  rw [basisS_apply]
  obtain ⟨hi, hi'⟩ := mem_weights.mp i.property
  have hw := weight_eq hi'
  have hm : n - i.val + xpow i * 2 + ypow i * 3 = s+r := by omega
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact xcase hs hm (by unfold ypow; omega) (by omega)
  · exact (ycase hs hm).mono (by omega)

end Factored

variable {n r : ℕ}

/-- Norm estimate on reassembling a factor. -/
private theorem reassemble (hn : 0 < n)
    (f : Sects E 1 n) (hf : Covariant (fun g => E.auto g) K f)
    (R : Weight n → Pt → ℂ) (hr : ∀ i, Cheap E K r (3*n) (R i)) :
    let u := ∑ i, (basisS E n).repr f i • R i
    u ∈ Sects E 1 r ∧ Covariant (fun g => E.auto g) K u ∧
    ∀ (w : World) (A : ℝ), (∀ P, feeS E 1 n w f P ≤ A) →
      ∀ P, feeS E 1 r w u P ≤ E.slack w ^ (10*n) * A := by
  refine ⟨Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hr i).mem), ?_, ?_⟩
  · intro g hg P
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, (hr i).cov g hg,
      hg _ ((basisS_covariant_iff ..).mp hf i)]
  · intro w A h P
    have ha := (feeS_nonneg ..).trans (h P)
    have hs := E.one_le_slack w
    have hb : 0 ≤ E.slack w ^ (7*n+2) * A :=
      mul_nonneg (pow_nonneg (zero_le_one.trans hs) _) ha
    refine le_trans (feeS_sum _ _ _ _ _ _ _ hb (fun i _ => ?_)) ?_
    · rw [feeS_smul]
      rw [show 7*n+2 = (4*n+2) + 3*n by omega, pow_add, mul_right_comm]
      exact mul_le_mul (basisS_coeff_bound E n w f h i) ((hr i).bound w P)
        (feeS_nonneg ..) (mul_nonneg (pow_nonneg (zero_le_one.trans hs) _) ha)
    · have hw : w.loss n ≤ E.slack w ^ n := by
        cases w with
        | fin => exact one_le_pow₀ hs
        | inf =>
          rw [World.loss_inf, E.slack_inf]
          exact (show (n : ℝ) ≤ (2:ℝ)^n by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le).trans
            (pow_le_pow_left₀ (by norm_num) (le_max_left ..) _)
      rw [Finset.card_univ, Fintype.card_coe, card_weights hn]
      refine le_trans (mul_le_mul_of_nonneg_right hw hb) ?_
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by omega)) ha

/-- Controlled factorization through a powered coordinate pencil. -/
public theorem factorS {s m : ℕ} {V : Pt → ℂ} (hn : n = s+r) (hs : s < r)
    (hv : (s = 2*m ∧ V = xS E ^ m) ∨ (s = 3*m ∧ V = yS E ^ m))
    {f : Pt → ℂ} (hf : f ∈ Sects E 1 n) (hf' : Covariant (fun g => E.auto g) K f) :
    ∃ R ∈ Sects E 1 r, ∃ T ∈ Sects E 1 r,
      Covariant (fun g => E.auto g) K R ∧ Covariant (fun g => E.auto g) K T ∧
      f = sigmaS ^ s * R + V * T ∧
      ∀ (w : World) (A : ℝ), (∀ P, feeS E 1 n w f P ≤ A) → ∀ P,
        feeS E 1 r w R P ≤ E.slack w ^ (10*n) * A ∧
        feeS E 1 r w T P ≤ E.slack w ^ (10*n) * A := by
  have hb := Factored.basis E K hn hs hv
  unfold Factored at hb
  choose R T hr ht h using hb
  obtain ⟨hr, hr', hr''⟩ := reassemble E K (by omega) ⟨f,hf⟩ hf' R hr
  obtain ⟨ht, ht', ht''⟩ := reassemble E K (by omega) ⟨f,hf⟩ hf' T ht
  refine ⟨_, hr, _, ht, hr', ht', ?_, fun w A ha P => ⟨hr'' w A ha P, ht'' w A ha P⟩⟩
  refine (congrArg Subtype.val ((basisS E n).sum_repr ⟨f,hf⟩)).symm.trans ?_
  rw [Submodule.coe_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [Submodule.coe_smul_of_tower, h, smul_add,
    mul_smul_comm, mul_smul_comm])

end OAI.NumberTheory.BSD.C15.Independent

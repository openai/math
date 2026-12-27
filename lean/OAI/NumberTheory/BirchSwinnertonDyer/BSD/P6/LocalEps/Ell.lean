module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ULog

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common Filter Topology

variable (p : Nat.Primes) {R S : Type} [NormedCommRing R]
 [NormedAlgebra ℚ_[p] R] [CompleteSpace R]
 [NormedCommRing S] [NormedAlgebra ℚ_[p] S]

def gammaLog := ulog p (1 + q p : ℚ_[p])

def ell (w : R) := (gammaLog p)⁻¹ • ulog p (1+w)

lemma map_ell (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) {w}
    (hw : ‖w‖ < 1) : σ (ell p w) = ell p (σ w) := by
  simp only [ell, map_smul, map_ulog p σ hσ (isLogUnit_of_near
    (show ‖(1+w)-1‖ < 1 by simpa)), map_add, map_one]

omit [CompleteSpace R] in
@[simp]
lemma ell_zero : ell p (0:R) = 0 := by simp [ell, ulog_one]

lemma q_ge : 3 ≤ q p := by
  have := p.2.two_le
  unfold q; split <;> omega

lemma norm_q : ‖(q p : ℚ_[p])‖ = (q p : ℝ)⁻¹ := by
  unfold q
  split
  · rw [show (4:ℕ) = p.val ^ 2 by simp_all]
    rw [Nat.cast_pow, norm_pow, Padic.norm_p, Nat.cast_pow, inv_pow]
  · exact Padic.norm_p

lemma norm_q_lt : ‖(q p : ℚ_[p])‖ < 1/2 := by
  rw [norm_q, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast q_ge p)

lemma norm_gammaLog : ‖gammaLog p‖ = (q p : ℝ)⁻¹ := by
  rw [gammaLog, ulog_norm p (by simpa using norm_q_lt p), add_sub_cancel_left, norm_q]

lemma gammaLog_ne : gammaLog p ≠ 0 := by
  rw [← norm_pos_iff, norm_gammaLog]
  have : 0 < q p := by linarith [q_ge p]
  positivity

def divLog (w : R) := ∑' k : ℕ, (((-1)^k : ℚ_[p]) / (k+1)) • w^k

omit [CompleteSpace R] in
private lemma term {r} {w : R} (hw : ‖w‖ ≤ r) {k : ℕ} (hk : k ≠ 0) :
    ‖(((-1)^k : ℚ_[p]) / (k+1)) • w^k‖ ≤ ((k:ℝ)+1) * r^k := by
  rw [norm_smul, div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine mul_le_mul ?_ ((norm_pow_le' _ (by omega)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hw k)) (norm_nonneg _) (by positivity)
  simpa using norm_natCast_padic_inv_le (p:=p) (k+1)

lemma divLog_hasSum {w : R} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (((-1)^k : ℚ_[p]) / (k+1)) • w^k) (divLog p w) := by
  apply Summable.hasSum
  have hw' : ‖‖w‖‖ < 1 := by simpa using hw
  have h : Summable (fun k : ℕ => ((k:ℝ)+1)*‖w‖^k) := by
    simpa [add_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hw').add
        (summable_geometric_of_norm_lt_one hw')
  exact h.of_norm_bounded_eventually_nat
    ((eventually_gt_atTop 0).mono (fun _ hk => term p le_rfl hk.ne'))

lemma divLog_mul {w : R} (hw : ‖w‖ < 1) :
    divLog p w * w = ulog p (1+w) := by
  apply ((divLog_hasSum p hw).mul_right w).unique
  simpa [pow_succ, smul_mul_assoc] using hasSum_ulog p (x:=1+w) (by simpa)

lemma map_divLog (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w} (hw : ‖w‖ < 1) : σ (divLog p w) = divLog p (σ w) := by
  symm
  apply HasSum.tsum_eq
  simpa [Function.comp_def] using ((divLog_hasSum p hw).map σ hσ)

omit [CompleteSpace R] in
lemma divLog_zero : divLog p (0:R) = 1 := by
  rw [divLog, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

lemma isUnit_divLog [IsUltrametricDist R] {w : R} (hw : ‖w‖ < 1/2) :
    IsUnit (divLog p w) := by
  have hs := divLog_hasSum p (show ‖w‖ < 1 by linarith)
  have : ‖divLog p w - 1‖ ≤ 2 * ‖w‖ := by
    rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one, one_smul, add_sub_cancel_left]
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro k
    refine (term p le_rfl (by omega)).trans (le_trans
      (mul_le_mul_of_nonneg_right (show _ ≤ (2:ℝ)^(k+1) by
        exact_mod_cast Nat.lt_two_pow_self) (by positivity)) ?_)
    rw [← mul_pow, pow_succ]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) (by linarith))
  rw [norm_sub_rev] at this
  simpa using isUnit_one_sub_of_norm_lt_one (this.trans_lt (by linarith))

lemma ell_lead (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w} (hw : ‖w‖ < 1) (hw' : σ w = 0) :
    ∃ u, ell p w = w * u ∧ σ u = algebraMap ℚ_[p] S (gammaLog p)⁻¹ := by
  refine ⟨(gammaLog p)⁻¹ • divLog p w, ?_, ?_⟩
  · rw [mul_comm, smul_mul_assoc, divLog_mul p hw, ell]
  · simp [map_divLog p σ hσ hw,hw',divLog_zero,Algebra.algebraMap_eq_smul_one]

lemma norm_chiQp_one (g : Gp p) : ‖chiQp p g‖ = 1 := by
  rw [chiQp_apply]
  exact PadicInt.isUnit_iff.mp (Units.isUnit _)

private lemma pow_sq {n : ℕ} (h : Nat.Coprime 2 n) : n^2 ≡ 1 [MOD 8] := by
  change n^2 % 8 = 1
  rw [Nat.pow_mod]
  have odd : ¬2 ∣ n := Nat.prime_two.coprime_iff_not_dvd.mp h
  have : n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 := by omega
  rcases this with h | h | h | h <;> rw [h]

private lemma norm_tame (g : Gp p) :
    ‖chiQp p g ^ tame p - 1‖ ≤ ‖(tame p : ℚ_[p])‖ * ‖(q p : ℚ_[p])‖ := by
  refine closure_minimal ?_ (isClosed_le
    ((((continuous_chiQp p).pow _).sub continuous_const).norm) continuous_const) (chiNat_dense p g)
  rintro g ⟨n,hn⟩
  have h : p.val.Coprime n := Padic.norm_natCast_eq_one_iff.mp (hn ▸ norm_chiQp_one p g)
  simp only [_root_.Set.mem_ofPred_eq, Pi.sub_apply, Pi.pow_apply, hn]
  suffices hh : ∃ m : ℕ, n^(tame p) ≡ 1 [MOD m] ∧
      ‖(m : ℚ_[p])‖ ≤ ‖(tame p : ℚ_[p])‖ * ‖(q p : ℚ_[p])‖ by
    obtain ⟨m,hm,hb⟩ := hh
    obtain ⟨z,hz⟩ := hm.symm.dvd
    rw [show (n:ℚ_[p])^(tame p) - 1 = (m : ℚ_[p]) * z by exact_mod_cast hz, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)).trans hb

  unfold tame q
  split
  · rename_i h2
    refine ⟨8,pow_sq (h2 ▸ h),?_⟩
    rw [show 8 = (2:ℕ)*4 by rfl, Nat.cast_mul, norm_mul]
  · have he : p.val.Coprime (p.val-1) := p.2.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by have := p.2.two_le; omega) (by have := p.2.two_le; omega))
    refine ⟨p.val,by simpa [Nat.totient_prime p.2] using Nat.ModEq.pow_totient h.symm,?_⟩
    rw [Padic.norm_natCast_eq_one_iff.mpr he, one_mul]

lemma powerLog_exists_impl : Nonempty (PowerLog p) := by
  have hχ (g) : IsLogUnit (chiQp p g) := isLogUnit_of_norm_one (norm_chiQp_one p g)
  have ht : (tame p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (tame_pos p).ne'
  have hn (g) : ‖(tame p : ℚ_[p])‖ * ‖ulog p (chiQp p g)‖ =
      ‖chiQp p g ^ tame p - 1‖ := by
    rw [← norm_mul, ← nsmul_eq_mul, ← ulog_pow p (hχ g)]
    refine ulog_norm p ((norm_tame p g).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt (norm_q_lt p)))
    simpa using Padic.norm_int_le_one (p:=p) (tame p)
  have hq := gammaLog_ne p
  refine ⟨⟨fun g => ⟨ulog p (chiQp p g) / gammaLog p, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hq), norm_gammaLog, ← norm_q]
    rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr ht), hn]
    exact norm_tame p g
  · refine Continuous.subtype_mk ((continuous_iff_continuousAt.mpr ?_).div_const _) _
    exact fun g => ((hχ g).continuousAt_ulog p).comp (continuous_chiQp p).continuousAt
  · intro g h; apply Subtype.ext
    dsimp only
    rw [map_mul, ulog_mul p (hχ g) (hχ h), add_div]; rfl
  · apply Subtype.ext
    dsimp only
    rw [chi_gamma, ← gammaLog, div_self hq]; rfl
  · intro g
    conv_rhs => rw [mem_H', ← sub_eq_zero, ← norm_eq_zero, ← hn]
    erw [Subtype.ext_iff]
    simp [ht,hq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

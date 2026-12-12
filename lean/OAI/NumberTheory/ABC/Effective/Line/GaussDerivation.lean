module

public import OAI.NumberTheory.ABC.Effective.Line.TranslatedGaussNorm
import OAI.NumberTheory.ABC.Witt.Determinant
import OAI.NumberTheory.ABC.Effective.Line.Tangent
import OAI.NumberTheory.ABC.Witt.TranslateBounds

/-!
# Tangent action and recovering a large term

Two estimates:

* `μ_tangent` and `μ_free`: tangent operator costs are bounded by
  the negatives of the corresponding log radii. Translate the
  problem into one on the increment polynomial, reducing to
  operators on the increment variables.
* `μ_recover`: whenever the enlargement to slot level `k`
  increases the log norm of a low degree polynomial, some tangent in
  that slot retains the enlarged norm.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Gauss

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

/-! ## Tangent action -/

/-- Operator log norm bound for a derivation with respect to a log Gauss norm:
enough to test on the variables. -/
lemma mvGauss_derivation_le {A : Type*} [CommRing A] (v : LogValuation A Γ)
    (w : σ → Γ) (δ : Derivation A (MvPolynomial σ A) (MvPolynomial σ A)) (c : Γ)
    (hw : ∀ i, v.mvGauss w (δ (X i)) ≤ ↑(w i) + ↑c) (f : MvPolynomial σ A) :
    v.mvGauss w (δ f) ≤ v.mvGauss w f + ↑c := by
  let P (g) := v.mvGauss w (δ g) ≤ v.mvGauss w g + ↑c
  have hm (m : σ →₀ ℕ) (a : A) : P (monomial m a) := by
    refine induction_on_monomial (motive := P) ?_ ?_ _ _
    · intro x
      have hx : δ (C x) = 0 := δ.map_algebraMap x
      simp [P, hx]
    · intro g i hg
      unfold P
      rw [δ.leibniz]
      refine ((v.mvGauss w).map_add _ _).trans (max_le ?_ ?_)
      · rw [smul_eq_mul, LogValuation.map_mul, LogValuation.map_mul, v.mvGauss_X, add_assoc]
        exact add_le_add le_rfl (hw i)
      · rw [smul_eq_mul, LogValuation.map_mul, mul_comm g, LogValuation.map_mul, add_assoc]
        exact add_le_add le_rfl hg
  conv_lhs => rw [as_sum f, map_sum]
  apply LogValuation.map_sum_le
  intro m _
  refine (hm _ _).trans (add_le_add ?_ le_rfl)
  rw [LogValuation.mvGauss_monomial]
  exact v.le_mvGauss w f m

variable [Fact p.Prime] [NeZero s] (v : LogValuation (WP σ s K) Γ) (b : Γ)

private lemma tangent_aux (hv : BaseGeneric v)
    (i : σ) (k : Fin s) (n : ℕ) (c : Γ)
    (hc : ∀ (x : σ × Fin s) (m : σ × Fin s →₀ ℕ),
      Finsupp.weight (wtNat p) m + p ^ k.val = wtNat p x →
      Finsupp.weight (radius p b n) m ≤ radius p b n x + c)
    (f : WP σ s K) :
    μ p v b n (D p i k f) ≤ μ p v b n f + ↑c := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  apply mvGauss_derivation_le
  intro x
  have he : D (R := WP σ s K) p i k (X x) =
      map C (D p i k (X x : WP σ s K)) := by
    rw [D_apply, D_apply, map_invDeriv, map_X]
  rw [he, LogValuation.mvGauss_map]
  refine trivial_mvGauss_le v hv ?_
  intro m hm
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  apply hc
  have hX : Homog (wt p) ((p : ℝ) ^ x.2.val) (X x : WP σ s K) := Homog.X rfl
  have hm' := hX.invDeriv (Finsupp.single (i, k) 1) m hm
  rw [Finsupp.weight_single, one_smul, eq_sub_iff_add_eq] at hm'
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, cast_weight_wtNat]
  simpa [wt, wtNat] using hm'

lemma μ_tangent (hv : BaseGeneric v) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b s (D p i k f) ≤ μ p v b s f + ↑(p ^ k.val • b) := by
  apply tangent_aux p v b hv
  intro x m he
  rw [weight_radius, radius, ite_eq_left x.2.isLt, ← he, smul_neg, add_nsmul, neg_add,
    add_assoc, neg_add_cancel, add_zero]

lemma μ_free (hv : BaseGeneric v) (hb : 0 ≤ b) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b k.val (D p i k f) ≤ μ p v b k.val f := by
  refine (tangent_aux p v b hv i k k.val 0 ?_ f).trans (by simp)
  intro x m he
  have hk : p ^ k.val ≤ p ^ x.2.val := (Nat.le_add_left _ _).trans_eq he
  have hk' := (pow_right_strictMono₀ (Fact.out (p := p.Prime)).one_lt).le_iff_le.mp hk
  conv_rhs => rw [radius, ite_eq_right (not_lt.mpr hk'), add_zero]
  exact weight_radius_nonpos p hb k.val m

/-! ## Recovery -/

omit [Fact p.Prime] in
private lemma le_mvGauss_pderiv [CharP K p] (hv : BaseGeneric v)
    (g : WP σ s (WP σ s K)) (x : σ × Fin s) {m : σ × Fin s →₀ ℕ}
    (w : σ × Fin s → Γ) (hne : m x ≠ 0) (hlt : m x < p) (hx : w x = 0) :
    v (coeff m g) + ↑(Finsupp.weight w m) ≤
      v.mvGauss w (pderiv x g) := by
  have h := v.le_mvGauss w (pderiv x g) (m - Finsupp.single x 1)
  have he := Finsupp.sub_add_single_one_cancel hne
  have ew := Finsupp.weight_sub_single_add (w := w) hne
  rw [hx, add_zero] at ew
  rw [coeff_pderiv, he, ew, v.map_mul, ← Nat.cast_add_one] at h
  have en := DFunLike.congr_fun he x
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at en
  have hn : (m x : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hd => hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
  have hz : v (m x) = 0 := by simpa using hv.C_eq hn
  rwa [en, hz, add_zero] at h

private lemma recover_aux [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {g : WP σ s (WP σ s K)} {d : ℝ}
    (hg : Deg (wt p) d g) (hd : d < (p : ℝ) ^ (k.val + 1))
    (h : v.mvGauss (radius p b s) g < v.mvGauss (radius p b k.val) g) :
    ∃ i, v.mvGauss (radius p b k.val) g ≤
      v.mvGauss (radius p b k.val) (D p i k g) := by
  classical
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hvar : ∀ x ∈ g.vars, x.2 ≤ k := by
    intro x hx
    have hlt : (p : ℝ) ^ x.2.val < _ :=
      (hg.le_of_mem_vars (wt_nonneg p) hx).trans_lt hd
    exact Fin.le_def.mpr (Nat.lt_succ_iff.mp ((pow_right_strictMono₀ hp).lt_iff_lt.mp hlt))
  have hpderiv (i : σ) : D p i k g = pderiv (i, k) g := by
    apply derivation_eq_of_forall_mem_vars
    rintro ⟨i', j⟩ hx
    rw [D_X p _ _ _ _ (hvar _ hx), pderiv_X, Pi.single_apply]
  obtain ⟨m, hm, he⟩ := v.exists_mem_eq_mvGauss (radius p b k.val)
    (p := g) (by rintro rfl; simp at h)
  obtain ⟨i, hi⟩ : ∃ i, m (i, k) ≠ 0 := by
    by_contra! hn
    have ew : Finsupp.weight (radius p b k.val) m = Finsupp.weight (radius p b s) m := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      apply Finsupp.sum_congr
      rintro ⟨i, j⟩ hj
      have hjk : j < k := (hvar _ ((mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩)).lt_of_ne (by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hj) (hn i))
      rw [radius, radius, ite_eq_left (Fin.lt_def.mp hjk), ite_eq_left j.isLt]
    rw [ew] at he
    exact h.not_ge (he.ge.trans (v.le_mvGauss _ _ m))
  refine ⟨i, ?_⟩
  rw [← he, hpderiv]
  refine le_mvGauss_pderiv p v hv g (i, k) _ hi ?_ (by simp [radius])
  have hlt := (ABC.Witt.nsmul_le_weight (wt_nonneg p) m (i, k)).trans_lt
    ((hg m hm).trans_lt hd)
  rw [wt, nsmul_eq_mul, pow_succ'] at hlt
  have e : (m (i, k) : ℝ) < p :=
    lt_of_mul_lt_mul_right hlt (by positivity)
  exact_mod_cast e

lemma μ_recover [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {f : WP σ s K} {L : ℕ} (hL : L < p)
    (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f)
    (h : μ p v b s f < μ p v b k.val f) :
    ∃ i, μ p v b k.val f ≤ μ p v b k.val (D p i k f) := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  refine recover_aux p v b hv k (degree_translate p hd) ?_ h
  rw [pow_succ']
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hL) (by positivity)

end OAI.NumberTheory.ABC.Effective.Line.Gauss

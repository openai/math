module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof.Balance

/-! Lattice rounding on one field. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real NumberField Filter

namespace BSD.P2.Collision
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

variable {F : Level}

lemma round_arch (F : Level) : ∃ C : ℝ, 0 < C ∧ ∀ x : IPlace F → F,
    ∃ z : 𝓞 F, ∀ v : IPlace F, (gauge F (.infinite v)).av (z - x v) ≤ C := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun v : InfinitePlace F => ∑ i, v (Count.basis F i) + 1)).bddAbove
  refine ⟨max c 1,zero_lt_one.trans_le (le_max_right ..),fun x => ?_⟩
  obtain ⟨z,hz⟩ := BalanceProof.arch (fun v => x (IPlace.equivInfinite.symm v))
  refine ⟨z,fun v => ?_⟩
  rw [gauge_norm]
  have h := hz (IPlace.equivInfinite v)
  rw [Equiv.symm_apply_apply] at h
  exact (v.norm_eq _).trans_le (h.trans ((hc (Set.mem_range_self _)).trans (le_max_left ..)))


lemma gauge_int (z : 𝓞 F) (v : FPlace F) :
    (gauge F (.finite v)).av z ≤ 1 := by
  rw [gauge_av]
  exact AbsPlace.abs_le_one (AbsPlace.not_isArch_of_res (Level.res_above _))
    (z.2.map (IsScalarTower.toAlgHom ℤ F Qbar))

variable {p : Pole}

private lemma lattice_scale (hp : p.Valid F) (hw : 0 < p.width) (A : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∃ a : F, a ≠ 0 ∧ ∀ v : Place F,
      (gauge F v).av a ≤ exp (K * p.down F v - A * (gauge F v).H) := by
  let d := Pole.H + |p|
  have hd : d.Valid F := Pole.Valid.H.add (hp.sup hp.neg)
  have hdw : 0 < d.width := by
    simpa [d] using add_pos_of_pos_of_nonneg zero_lt_one
      (Pole.width_nonneg (abs_nonneg p))
  let r := p.width / d.width
  have hr : 0 < r := div_pos hw hdw
  let b := p - r • d
  have hb := BalanceProof.balance_spec (hp.sub (hd.smul r))
    (by simp [r, div_mul_cancel₀ _ hdw.ne'])
  let a (k) : F := ⟨balance F b k, hb.mem k⟩
  obtain ⟨err,-,-,he⟩ := hb.error
  let s := (d.finite_support_down F).toFinset
  have hd₀ : 0 ≤ d := add_nonneg Pole.H_nonneg (abs_nonneg p)
  have large : ∀ᶠ K : ℕ in atTop, ∀ v ∈ s,
      err.down F v + A * (gauge F v).H ≤ K * (r * d.down F v) := by
    refine (eventually_all_finset _).mpr fun v hv => ?_
    have hv : 0 < d.down F v := (Pole.down_nonneg hd₀ _).lt_of_ne'
      ((Set.Finite.mem_toFinset _).mp hv)
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const' (mul_pos hr hv)).eventually (eventually_ge_atTop _)
  filter_upwards [large] with K hK
  have ne : a K ≠ 0 := fun h => hb.nonzero K (congrArg Subtype.val h)
  refine ⟨_,ne,fun v => ?_⟩
  by_cases hv : v ∈ s
  · apply (log_le_iff_le_exp ((gauge F v).av.pos ne)).mp
    have hh : log ((gauge F v).av (a K)) - K * b.down F v ≤ err.down F v := by
      rw [gauge_av,Pole.down_eq,Pole.down_eq]
      rw [← Pole.growth_inl]
      exact ((le_abs_self _).trans (he K)) (.inl (F.above v))
    rw [Pole.down_sub,Pole.down_smul] at hh
    linarith [hK v hv]
  have hz : d.down F v = 0 := by_contra fun h => hv ((Set.Finite.mem_toFinset _).mpr h)
  obtain ⟨hz₁,hz₂⟩ : (gauge F v).H = 0 ∧ p.down F v = 0 := by
    have H : (gauge F v).H + |p.down F v| = 0 := by
      rw [← down_H,Pole.down_eq,Pole.down_eq, ← Pole.abs_apply, ← Pole.add_apply,
        ← Pole.down_eq]
      exact hz
    simpa using (add_eq_zero_iff_of_nonneg (gauge F v).H_nn (abs_nonneg _)).mp H
  have hf : ¬(F.above v).IsArch := by
    intro ha
    rw [← down_H,Pole.down_eq,Pole.H_inl,_root_.ite_eq_left ha] at hz₁
    simp at hz₁
  have hzb : b.down F v ≤ 0 := by rw [Pole.down_sub,Pole.down_smul,hz,hz₂]; simp
  rw [hz₁,hz₂,mul_zero,mul_zero,sub_self,exp_zero,gauge_av]
  rw [Pole.down_eq] at hzb
  exact (hb.finite K _ hf).1 hzb


lemma lattice_round (hp : p.Valid F) (hw : 0 < p.width) :
    ∀ᶠ K : ℕ in atTop, ∀ x : Place F → F, (∀ v, x (.finite v) = 0) →
      ∃ y : F, ∀ v : Place F, (gauge F v).av (y - x v) ≤ exp (K * p.down F v) := by
  obtain ⟨C,hC,h⟩ := round_arch F
  filter_upwards [lattice_scale hp hw (log C)] with K hK x hx
  obtain ⟨a,ha,ha'⟩ := hK
  obtain ⟨z,hz⟩ := h (fun v => x (.infinite v) / a)
  refine ⟨a*z,fun v => ?_⟩
  have h' : (gauge F v).av (z - x v / a) ≤ exp (log C * (gauge F v).H) := by
    cases v with
    | finite v => simpa [hx] using gauge_int z v
    | infinite v => simpa [exp_log hC] using hz v
  simpa [← exp_add, ← map_mul,mul_sub,mul_div_cancel₀ _ ha] using
    mul_le_mul (ha' v) h' ((gauge F v).av.nonneg _) (exp_pos _).le


open Polynomial

lemma round_poly (hp : p.Valid F) (hw : 0 < p.width) :
    ∀ᶠ K : ℕ in atTop, ∀ n k (z : F[X]) (x : Place F → F[X]),
      z.natDegree ≤ n → (∀ v, (x v).natDegree ≤ n) → (∀ v, x (.finite v) = 0) →
      (∀ v i, i < k → (gauge F v).av ((z-x v).coeff i) ≤ exp (K * p.down F v)) →
      ∃ y : F[X], y.natDegree ≤ n ∧ X ^ k ∣ z-y ∧
        ∀ v i, (gauge F v).av ((y-x v).coeff i) ≤ exp (K * p.down F v) := by
  filter_upwards [lattice_round hp hw] with K h n k z x hz hx h0 hk
  choose a ha using fun i => h (fun v => (x v).coeff i) (by simp [h0])
  let y := ∑ i ∈ Finset.range (n+1), monomial i (if i < k then z.coeff i else a i)
  have hy (i) : y.coeff i = if i ≤ n then (if i < k then z.coeff i else a i) else 0 := by
    simp [y,finsetSum_coeff, coeff_monomial]
  have dy : y.natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (hy _).trans (_root_.ite_eq_right hi.not_ge)
  refine ⟨y,dy, X_pow_dvd_iff.mpr fun i hi => ?_,fun v i => ?_⟩
  · rw [coeff_sub,sub_eq_zero,hy,_root_.ite_eq_left hi]
    split
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (hz.trans_lt (by omega))
  · rcases le_or_gt i n with hi|hi
    · rw [coeff_sub,hy,_root_.ite_eq_left hi]
      split
      · rw [← coeff_sub]
        exact hk v i ‹_›
      · exact ha i v
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le ..).trans_lt
        ((max_le dy (hx v)).trans_lt hi)),map_zero]
      exact (exp_pos _).le

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer

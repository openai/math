module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-! # Euler shape and tone control -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ToneImpl

open BSD BSD.Common Polynomial BSD.Sonar Sonar
open scoped ComplexConjugate

theorem map_rev {K : Type} [Field K] (φ : K →+* ℂ) (P : Polynomial K) :
    P.reverse.map φ = (P.map φ).reverse := by
  ext
  rw [coeff_map, coeff_reverse, coeff_reverse, natDegree_map, coeff_map]

variable {K : Type} [Field K] [NumberField K]

section Internal

variable [Places K] (A : AV K)

theorem degree (v : FPlace K) :
    (A.spec.euler v.toPrime).natDegree = (A.euler v).natDegree := by
  rw [A.spec_euler, ofCovariant_degree _ _ (A.euler_constant_ne v)]

theorem good (v : FinitePrime K) :
    A.spec.Good v ↔ (A.spec.euler v).natDegree = 2 * A.spec.dim := by
  obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
  rw [good_spec, A.goodAt_iff_degree, A.spec_dim]
  rw [show FPlace.equivPrime v = v.toPrime from rfl, degree]

theorem normalized (v : FPlace K) {x : ℂ} (hx : ‖x‖ = (Real.sqrt v.q)⁻¹) :
    ‖(v.q : ℂ) * x‖ = Real.sqrt (q v.toPrime) := by
  have h : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
  rw [norm_mul, Complex.norm_natCast, hx, show q v.toPrime = v.q from v.q_eq.symm]
  field_simp
  rw [Real.sq_sqrt h.le]

theorem shapeAux : A.spec.CountShape := by
  constructor
  · intro ℓ _ H
    obtain ⟨e, -⟩ := H.eval_aux A
    rw [← Subspace.dual_finrank_eq, ← e.toLinearEquiv.finrank_eq, GS.finrank_VpC, A.spec_dim]
  · intro v
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
    rw [A.spec_euler, show FPlace.equivPrime v = v.toPrime from rfl,
      ofCovariant_apply, comp_C_mul_X_coeff, coeff_zero_reverse, pow_zero, mul_one]
    exact A.eulerCompatible.good.monic v
  · intro v
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
    rw [show FPlace.equivPrime v = v.toPrime from rfl, degree, A.spec_dim]
    exact A.euler_degree v
  · intro v
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨P, hP⟩ := A.eulerCompatible.rational v
    refine ⟨P.reverse.comp (C (v.q : ℚ) * X), ?_⟩
    rw [A.spec_euler, show FPlace.equivPrime v = v.toPrime from rfl,
      ofCovariant_apply, hP, map_comp, Polynomial.map_mul, map_C, map_X,
      map_natCast (algebraMap ℚ ℂ), map_rev]
  · intro v
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
    rw [show FPlace.equivPrime v = v.toPrime from rfl, A.spec_euler_roots]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    refine ⟨A.eulerCompatible.root_integral v hx, ?_⟩
    rcases A.eulerCompatible.weight v hx with h | h
    · exact .inl (normalized v h)
    · right
      rw [norm_mul, Complex.norm_natCast, h, mul_inv_cancel₀]
      exact_mod_cast v.q_pos.ne'
  · exact good A
  · intro v hv
    refine ⟨(good A v).mp hv, ?_⟩
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
    rw [good_spec] at hv
    rw [show FPlace.equivPrime v = v.toPrime from rfl, A.spec_euler_roots]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact normalized v (A.weight_good v hv hx)

theorem projAux {b : A.spec.Coeff} {D : EulerProduct K}
    (hb : IsIdempotentElem b) (hD : IsProj A.spec b D)
    (v : FinitePrime K) :
    (D v).coeff 0 = 1 ∧ D v ∣ A.spec.euler v := by
  obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
  rw [show FPlace.equivPrime v = v.toPrime from rfl, A.spec_euler,
    (isProj_iff A b hb D).mp hD, ofCovariant_apply, ofCovariant_apply]
  have hb' := hb.map (coeffEquiv A.toGS)
  obtain ⟨P, hP⟩ := A.eulerCompatible.proj_dvd hb' v
  rw [comp_C_mul_X_coeff, pow_zero, mul_one, coeff_zero_reverse, hP,
    reverse_mul_of_domain, mul_comp]
  exact ⟨(A.eulerCompatible.proj_good hb').monic v, dvd_mul_right ..⟩

theorem proj_one_aux (D : EulerProduct K) :
    IsProj A.spec 1 D ↔ D = A.spec.euler := by
  rw [isProj_iff A 1 .one, map_one, A.eulerCompatible.proj_one, A.spec_euler]

end Internal

public section

variable {A : Points K}

theorem shape (h : A.IsAV) : A.CountShape :=
  letI := Places.canonical K
  shapeAux h.av

theorem wellTuned (h : A.IsAV) (v) : WellTuned (A.euler v) (q v) (2 * A.dim) := by
  have s := shape h
  refine ⟨s.coeff v, ?_, ?_⟩
  · exact (card_roots' _).trans ((reverse_natDegree_le _).trans (s.degree v))
  · intro z hm
    rcases (s.root v z hm).2 with hz | hz
    · exact hz.le
    let := Places.canonical K
    obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
    rw [hz, show q (FPlace.equivPrime w) = w.q from w.q_eq.symm, Real.one_le_sqrt]
    exact_mod_cast w.one_lt_q.le

theorem wellTuned_proj (h : A.IsAV) {e : A.Coeff} {D : EulerProduct K}
    (he : IsIdempotentElem e) (hD : IsProj A e D)
    (v) : WellTuned (D v) (q v) (2 * A.dim) := by
  let := Places.canonical K
  have W := wellTuned h v
  have dv : (D v).coeff 0 = 1 ∧ D v ∣ A.euler v := projAux h.av he hD v
  have hz : A.euler v ≠ 0 := by
    intro hz
    have := W.coeff
    rw [hz, coeff_zero] at this
    exact zero_ne_one this
  have hle : (D v).reverse.roots ≤ (A.euler v).reverse.roots := by
    apply roots.le_of_dvd (mt reverse_eq_zero.mp hz)
    obtain ⟨P, hP⟩ := dv.2
    rw [hP, reverse_mul_of_domain]
    exact dvd_mul_right ..
  exact ⟨dv.1, (Multiset.card_le_card hle).trans W.degree,
    fun z hz => W.norm_le z (Multiset.mem_of_le hle hz)⟩

theorem map_conj (h : A.IsAV) (v) :
    (A.euler v).map (starRingEnd ℂ) = A.euler v := by
  obtain ⟨P, hP⟩ := (shape h).rational v
  rw [hP, map_map, Subsingleton.elim ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)]

theorem conj_tones (h : A.IsAV) (v j) :
    conj (tones A.euler v j) = tones A.euler v j := by
  unfold tones jet reciprocalRoots
  conv_rhs =>
    rw [← map_conj h v, ← map_rev, (IsAlgClosed.splits _).roots_map]
  simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow]

theorem proj_one (h : A.IsAV) (D : EulerProduct K) :
    IsProj A 1 D ↔ D = A.euler :=
  letI := Places.canonical K
  proj_one_aux h.av D

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ToneImpl

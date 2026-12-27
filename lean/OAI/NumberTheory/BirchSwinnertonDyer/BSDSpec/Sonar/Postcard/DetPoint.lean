module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good


set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

open Polynomial
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [Places K]

open GS in
private lemma prod_ff {k : Type} [Field k] [Finite k] (B : GS k) [B.IsAV] (d : AVWeil B) :
    let P := (d.mixedPoly 1 1).map (algebraMap ℚ ℂ)
    P.roots.prod = ((Nat.card k : ℂ) ^ B.dim)⁻¹ ∧ P.roots.card = 2 * B.dim := by
  obtain ⟨p, _⟩ := exists_aux_prime k
  have hd := (d.isRealization_Vp p).finrank
  have h := d.det (d.isRealization_Vp p) (B.ffGeo_mul_arith p)
  rw [LinearMap.det_eq_sign_charpoly_coeff, hd, d.finiteFactor.charpoly] at h
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
  have e : (d.mixedPoly 1 1).coeff 0 = ((Nat.card k : ℚ) ^ B.dim)⁻¹ := by
    apply (algebraMap ℚ ℚ_[p]).injective
    rwa [← coeff_map, map_inv₀, map_pow, map_natCast]
  dsimp only
  set P := (d.mixedPoly 1 1).map (algebraMap ℚ ℂ)
  have D : P.natDegree = 2 * B.dim := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      ← d.finiteFactor.finrank p, hd]
  have sp := IsAlgClosed.splits P
  refine ⟨?_, sp.natDegree_eq_card_roots.symm.trans D⟩
  have ec := sp.coeff_zero_eq_prod_roots_of_monic (d.finiteFactor.monic.map _)
  rw [D, pow_mul, neg_one_sq, one_pow, one_mul] at ec
  rw [← ec]
  rw [coeff_map, e, map_inv₀, map_pow, map_natCast]

open AV.AVEulerImpl in
private lemma prod_special (A : AV K) (v : FPlace K) (hv : A.spec.Good v.toPrime) :
    let s := (A.spec.euler v.toPrime).reverse.roots
    s.prod = (v.q : ℂ) ^ A.spec.dim ∧ s.card = 2 * A.spec.dim := by
  dsimp only
  rw [A.spec_euler_roots, A.spec_dim]
  have := ((good_spec A v).mp hv).isAV
  obtain ⟨d⟩ := (A.locAV v).special.nonempty_avWeil
  obtain ⟨prod, card⟩ := prod_ff _ d
  rw [← (good_factor A v d).euler, (A.locAV v).dim_special, dim_loc] at prod card
  rw [v.card_localRes] at prod
  have h : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  rw [Multiset.card_map, card]
  refine ⟨?_, rfl⟩
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    Multiset.map_id', prod, card, mul_comm 2, pow_mul, sq, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ h), mul_one]

theorem det_point {A : Points K} (ha : A.IsAV)
    (v : FPlace K) (hv : A.Good v.toPrime) (j : ℕ) (hj : 0 < j) :
    ((A.euler v.toPrime).reverse.roots.map (fun z ↦ 1 - z^j)).prod = (A.count v.toPrime j : ℂ) := by
  let s := (A.euler v.toPrime).reverse.roots
  have hf := congrArg conj (ha.counted.formula v.toPrime hj)
  have hu := (ha.counted.shape.pure v.toPrime hv).2
  rw [Points.normalized, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_natCast, map_multiset_prod, Multiset.map_map] at hf
  rw [Prolong.q_eq] at hf hu
  have h : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  rw [div_eq_iff (pow_ne_zero _ h)] at hf
  obtain ⟨prod, card⟩ : s.prod = (v.q : ℂ) ^ A.dim ∧ s.card = 2 * A.dim :=
    prod_special ha.av v hv
  have e : (s.map fun z ↦ (-1 : ℂ) * z^j).prod = (v.q : ℂ)^(j*A.dim) := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      card, pow_mul, neg_one_sq, one_pow, one_mul, Multiset.prod_map_pow, Multiset.map_id',
      prod, ← pow_mul, mul_comm A.dim]
  rw [hf, ← e, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun z hz ↦ ?_
  simp only [Function.comp_apply, map_sub, map_one, map_pow, map_div₀, map_natCast]
  have he : conj z / (v.q : ℂ) * z = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq h, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hu z hz, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hh := congrArg (· ^ j) he
  rw [mul_pow, one_pow] at hh
  linear_combination -hh

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

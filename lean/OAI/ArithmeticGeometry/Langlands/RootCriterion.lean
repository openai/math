module

public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# An approximate-root criterion for algebraic closedness

Let K be complete ultrametric with dense value group. Suppose for some
r < 1 that every integral monic polynomial of positive degree has an
integral root modulo norm ≤ r. Then K is algebraically closed.

Idea: In any finite extension of degree d, every element y of norm ≤ 1
can be approximated by an element of K to error ≤ r^(1/d), by applying
the assumption to the minimal polynomial of y. By Riesz's lemma
this is impossible for a proper extension.

We apply this to tilts and untilts: use algebraic closedness of another
field with a common truncation to get roots over this truncation.
-/

namespace OAI.ArithmeticGeometry.Langlands.RootCriterion

open NumberTheory.Langlands

open Polynomial

@[expose] public def Approx (K : Type*) [NormedField K] [IsUltrametricDist K] (r : ℝ) : Prop :=
  ∀ p : Polynomial (unitBall K), p.Monic → 0 < p.natDegree →
    ∃ b, ‖p.eval b‖ ≤ r

section

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

public lemma exists_root_ball [IsAlgClosed K]
    (p : Polynomial (unitBall K)) (hm : p.Monic) (hd : 0 < p.natDegree) :
    ∃ x, p.eval x = 0 := by
  let i := (unitBall K).subtype
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (p.map i)
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp ((hm.natDegree_map i).symm ▸ hd)))
  have h : ‖x‖ ≤ 1 := by
    rw [← spectralAlgNorm_extends (L := K) x]
    refine (norm_root_le_spectralValue spectralAlgNorm_isPowMul
      isNonarchimedean_spectralNorm (hm.map i) ?_).trans ?_
    · simpa using (show (p.map i).eval x = 0 from hx)
    · apply (spectralValue_le_one_iff (hm.map i)).mpr
      intro n
      rw [coeff_map]
      exact (p.coeff n).prop
  refine ⟨⟨x,h⟩, Subtype.ext ?_⟩
  change i (p.eval ⟨x,h⟩) = 0
  rw [← eval_map_apply]; exact hx

public lemma approx_of_quotient [IsAlgClosed L] {S : Type*} [CommRing S]
    (f : unitBall K →+* S) (hf : Function.Surjective f)
    (g : unitBall L →+* S) (hg : Function.Surjective g)
    {r : ℝ} (hr : r < 1) (ker : ∀ x, f x = 0 → ‖x‖ ≤ r) :
    Approx K r := by
  have : Nontrivial S :=
    ⟨f 1, 0, fun h => hr.not_ge ((norm_one (α := ↥(unitBall K))).symm.trans_le (ker 1 h))⟩
  intro p hm hd
  have hl : p.map f ∈ lifts g := (lifts_iff_coeff_lifts _).mpr fun _ => hg _
  obtain ⟨q, e, ed, hq⟩ := lifts_and_natDegree_eq_and_monic hl (hm.map f)
  obtain ⟨x,hx⟩ := exists_root_ball q hq (by rw [ed, hm.natDegree_map]; exact hd)
  obtain ⟨b,hb⟩ := hf (g x)
  exact ⟨b, ker _ (by rw [← eval_map_apply, hb, ← e, eval_map_apply, hx, map_zero])⟩

end

section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {L : Type*} [NormedField L] [NormedAlgebra K L]

public lemma norm_eval_minpoly [Algebra.IsAlgebraic K L] (x : L) (a : K) :
    ‖(minpoly K x).eval a‖ = ‖x - algebraMap K L a‖ ^ (minpoly K x).natDegree := by
  have h := NormedAlgebra.norm_eq_spectralNorm K (x - algebraMap K L a)
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, minpoly.sub_algebraMap,
    natDegree_comp, natDegree_X_add_C, mul_one, coeff_zero_eq_eval_zero,
    eval_comp, eval_add, eval_X, eval_C, zero_add, one_div,
    Real.eq_rpow_inv (norm_nonneg _) (norm_nonneg _), Real.rpow_natCast] at h
  · exact h.symm
  · exact_mod_cast (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) x)).ne'

variable [FiniteDimensional K L] {r : ℝ}

private lemma approx_ext (H : Approx K r) (hr : r < 1)
    (x : L) (hx : ‖x‖ ≤ 1) :
    ∃ a : K, ‖x - algebraMap K L a‖ ^ Module.finrank K L ≤ r := by
  have hx' : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  rw [NormedAlgebra.norm_eq_spectralNorm K, spectralNorm,
    spectralValue_le_one_iff (minpoly.monic hx')] at hx
  let i := (unitBall K).subtype
  have : minpoly K x ∈ lifts i :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hx n⟩, rfl⟩
  obtain ⟨p,e,ed,hm⟩ := lifts_and_natDegree_eq_and_monic this (minpoly.monic hx')
  obtain ⟨a,ha⟩ := H p hm (by rw [ed]; exact minpoly.natDegree_pos hx')
  change ‖i (p.eval a)‖ ≤ r at ha
  rw [← eval_map_apply, e, norm_eval_minpoly] at ha
  have he : ‖x - algebraMap K L (i a)‖ ≤ 1 :=
    le_of_not_gt fun he => (ha.trans_lt hr).not_ge (one_le_pow₀ he.le)
  exact ⟨i a, (pow_le_pow_of_le_one (norm_nonneg _) he (minpoly.natDegree_le x)).trans ha⟩

private lemma surjective (H : Approx K r) (hr : r < 1)
    (hdense : ∀ n : ℕ, ∃ b : K, 0 < ‖b‖ ∧ ‖b‖ < 1 ∧ r < ‖b‖ ^ n) :
    Function.Surjective (algebraMap K L) := by
  intro x
  by_contra h
  let V := (Algebra.linearMap K L).range
  have hc : IsClosed (V : Set L) := (algebraMap_isometry K L).isClosedEmbedding.isClosed_range
  obtain ⟨b,hb,hb',hb''⟩ := hdense (2 * Module.finrank K L)
  let c := b^2
  have hc0 : 0 < ‖c‖ := by rw [show c = b^2 from rfl, norm_pow]; exact pow_pos hb _
  have hi : 1 < ‖b⁻¹‖ := by rw [norm_inv, one_lt_inv₀ hb]; exact hb'
  have hi' : ‖b⁻¹‖ < ‖c‖⁻¹ := by
    rw [norm_inv, inv_lt_inv₀ hb hc0]
    rw [show c = b^2 from rfl, norm_pow, sq]
    exact mul_lt_of_lt_one_right hb hb'
  obtain ⟨z, hz, hz'⟩ := riesz_lemma_of_norm_lt hi hi' hc ⟨x,h⟩
  obtain ⟨a,ha⟩ := approx_ext H hr (c • z)
    (by rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hz hc0.le).trans_eq (mul_inv_cancel₀ hc0.ne'))
  let y := algebraMap K L (c⁻¹ * a)
  have ye : c • y = algebraMap K L a := by
    rw [Algebra.smul_def]
    unfold y
    rw [← map_mul, mul_inv_cancel_left₀ (norm_pos_iff.mp hc0)]
  rw [← ye, ← smul_sub, norm_smul] at ha
  rw [pow_mul, ← norm_pow] at hb''
  exact hb''.not_ge ((pow_le_pow_left₀ hc0.le
    (le_mul_of_one_le_right hc0.le (hz' y ⟨_,rfl⟩)) _).trans ha)

end

private lemma surjective_finite {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    {r : ℝ} (H : Approx K r) (hr : r < 1)
    (hdense : ∀ n : ℕ, ∃ b : K, 0 < ‖b‖ ∧ ‖b‖ < 1 ∧ r < ‖b‖ ^ n) :
    Function.Surjective (algebraMap K L) := by
  let := spectralNorm.normedField K L
  let := spectralNorm.normedAlgebra K L
  exact surjective (L := L) H hr hdense

variable {K : Type*} [NormedField K]

public theorem Approx.isAlgClosed [IsUltrametricDist K] [CompleteSpace K]
    {r : ℝ} (H : Approx K r) (hr : r < 1)
    (hdense : ∀ n : ℕ, ∃ b : K, 0 < ‖b‖ ∧ ‖b‖ < 1 ∧ r < ‖b‖ ^ n) :
    IsAlgClosed K := by
  let : NontriviallyNormedField K := { (inferInstance : NormedField K) with
    non_trivial := by
      obtain ⟨b,hb,hb',-⟩ := hdense 0
      exact ⟨b⁻¹, by rw [norm_inv, one_lt_inv₀ hb]; exact hb'⟩ }
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  have : Fact (Irreducible p) := ⟨hp⟩
  have : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis hm.ne_zero).finite
  obtain ⟨a,ha⟩ := surjective_finite (AdjoinRoot p) H hr hdense (AdjoinRoot.root p)
  refine ⟨a, (algebraMap K (AdjoinRoot p)).injective ?_⟩
  rw [← eval_map_apply, ha, eval_map, map_zero]
  exact AdjoinRoot.eval₂_root p

/-- Convenience lemma for the value group density hypothesis. -/
public lemma dense_bound [IsAlgClosed K] (π : K) (hπ : 0 < ‖π‖) (hπ' : ‖π‖ < 1) (n : ℕ) :
    ∃ b : K, 0 < ‖b‖ ∧ ‖b‖ < 1 ∧ ‖π‖ < ‖b‖ ^ n := by
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π (Nat.succ_pos n)
  rw [norm_pow] at *
  have hb : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro e
    rw [← e, zero_pow (Nat.succ_ne_zero _)] at hπ
    exact lt_irrefl _ hπ)
  have hb' : ‖b‖ < 1 := lt_of_not_ge fun h => hπ'.not_ge (one_le_pow₀ h)
  exact ⟨b, hb, hb', by rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hb _) hb'⟩

end OAI.ArithmeticGeometry.Langlands.RootCriterion

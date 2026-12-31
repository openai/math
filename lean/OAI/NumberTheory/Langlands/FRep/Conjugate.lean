module

public import OAI.NumberTheory.Langlands.FRep.Tate
public import OAI.NumberTheory.Langlands.SameRoots
public import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.OK

/-!
# Dual trace bound by complex conjugation
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} {w : ℤ}

/-- A common conjugation on algebraic numbers. -/
private lemma conjugation : ∃ f : AlgClosure ℚ →ₐ[ℚ] AlgClosure ℚ,
    ∀ (q : ℕ), 0 < q → ∀ (n : ℤ) (x : AlgClosure ℚ),
      HasAllNorm x ((q : ℝ)^((n : ℝ)/2)) → f x = q ^ n * x⁻¹ := by
  let j : AlgClosure ℚ →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨g, hg⟩ := exists_gal_emb j ((starRingEnd ℂ).comp j)
  refine ⟨g.toRingHom.toRatAlgHom, fun q hq n x hx => j.injective ?_⟩
  have h := (hx.map j).norm
  have ne : j x ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; positivity)
  have t : ‖j x‖^2 = (q : ℝ)^n := by
    rw [h, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.rpow_intCast]
  change (j.comp g.toRingHom) x = _
  rw [hg, RingHom.comp_apply, map_mul, map_inv₀, map_zpow₀, map_natCast,
    ← div_eq_mul_inv, eq_div_iff ne, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, t]
  rw [Complex.ofReal_zpow, Complex.ofReal_natCast]

lemma IntegralBound.conjugate_dual (hb : X.IntegralBound ι E β)
    (hw : X.GoodWeight w) : ∃ E', (X.dual.tate w).IntegralBound ι E' β := by
  obtain ⟨f, hf⟩ := conjugation
  have := hb.finite
  obtain ⟨C, c, h⟩ := hb.bound
  refine ⟨E.map f, IntermediateField.finiteDimensional_map f, hb.nonneg, C, c, ?_⟩
  filter_upwards [h, hw.degreeOne,
    (tendsto_bigGoodPrime.eventually (eventually_cofinite_ne p)).degreeOne]
    with v ht hw hv
  obtain ⟨t, ht, he, hi, hb⟩ := ht
  refine ⟨f t, ⟨t, ht, rfl⟩, ?_, hi.map f, hb.map f⟩
  obtain ⟨s, hs⟩ := emb_multiset ι (fun x hx => (hw x hx).1)
  rw [← hs] at hw
  have et : t = s.sum := ι.injective (by rw [map_multiset_sum, hs, ← he]; exact (sum_roots ..).symm)
  rw [et, aFrobTrace, ← sum_roots]
  change ((X.dual.tate w).aFrobRoots v).sum = _
  rw [aFrobRoots_tate _ _ hv, aFrobRoots, roots_dual]
  rw [aFrobRoots] at hs
  rw [← hs, map_multiset_sum, map_multiset_sum]
  simp only [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  simp only [Function.comp_apply, hf v.q (zero_lt_one.trans v.one_lt_q) w x
    ((hasAllNorm_map_iff ι).mp (hw _ (Multiset.mem_map_of_mem ι hx)))]
  rw [map_mul, map_inv₀, map_zpow₀, map_natCast]

end OAI.NumberTheory.Langlands.FRep

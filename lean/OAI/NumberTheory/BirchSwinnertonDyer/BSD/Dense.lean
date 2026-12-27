module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp

/-!
# Density of global algebraic numbers

Immediate from approximation of monic polynomials and continuity of roots.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Polynomial

theorem alg_mem_closure_range {K L A B : Type*} [Field K] [Field A]
    [NormedField L] [NormedField B]
    [Algebra K L] [Algebra K A] [Algebra K B] [NormedAlgebra L B]
    [IsScalarTower K L B] [IsAlgClosed A]
    (hd : DenseRange (algebraMap K L)) (i : A →ₐ[K] B)
    {x : B} (hx : IsAlgebraic L x) :
    x ∈ closure (Set.range i) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let f := minpoly L x
  have hm : f.Monic := minpoly.monic hx.isIntegral
  have hn : f.natDegree ≠ 0 := (minpoly.natDegree_pos hx.isIntegral).ne'
  have hε : 0 < (δ / max ‖x‖ 1) ^ f.natDegree / (f.natDegree + 1 : ℝ) := by positivity
  obtain ⟨g, hg, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hm hε
  have hmap : (g.map (algebraMap K L)).map (algebraMap L B) =
      (g.map (algebraMap K A)).map i.toRingHom := by
    rw [map_map, map_map, ← IsScalarTower.algebraMap_eq]
    congr 1; ext; simp
  have hs : (g.map (algebraMap K A)).Splits := IsAlgClosed.splits _
  have hr : aeval x f = 0 := minpoly.aeval _ _
  obtain ⟨b, hb, hxb⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hε hr hm (hg.map _) (by simp [hdeg]) hcoeff (by rw [hmap]; exact hs.map _)
  rw [aroots_def, hmap, hs.roots_map, Multiset.mem_map] at hb
  obtain ⟨y, -, hy⟩ := hb
  refine ⟨b, ⟨y, hy⟩, ?_⟩
  rw [dist_eq_norm]
  rwa [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn,
    div_mul_cancel₀ _ (by positivity)] at hxb

lemma denseRange_padicAlgCl {p : ℕ} [Fact p.Prime]
    (i : AlgebraicClosure ℚ →+* PadicAlgCl p) : DenseRange i :=
  fun x => alg_mem_closure_range (K := ℚ) (L := ℚ_[p]) (Padic.denseRange_ratCast _)
    { i with commutes' := map_ratCast i } (Algebra.IsAlgebraic.isAlgebraic x)

lemma Common.Hodge.Cp.denseRange_qbar {p : Nat.Primes}
    (i : AlgebraicClosure ℚ →+* Common.Hodge.Cp p) : DenseRange i := by
  intro x
  refine (Common.Hodge.Cp.denseRange p).induction_on x isClosed_closure fun y => ?_
  exact alg_mem_closure_range (K := ℚ) (L := ℚ_[p]) (Padic.denseRange_ratCast _)
    { i with commutes' := map_ratCast i }
    (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) _)
      (Algebra.IsAlgebraic.isAlgebraic y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD

module

public import OAI.Analysis.Nonarchimedean.Ultraproduct.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Algebraic closedness and the value group of a metric ultraproduct

A monic polynomial over the ultraproduct lifts to a monic polynomial over the
ring of bounded families. The Cauchy bound keeps coordinatewise roots bounded,
so they determine a root in the metric ultraproduct.

If an algebraically closed field is nontrivially normed, its value group is
dense. In an ultrapower along a nonprincipal ultrafilter on `ℕ`, limits of
these values give all positive real norms.
-/

public section

open Filter
open scoped NNReal Topology

namespace OAI.Analysis.Nonarchimedean.Ultraproduct

section Roots

open Polynomial

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*}
  [∀ i, NormedField (K i)] [∀ i, IsAlgClosed (K i)]

/-- The Cauchy bound gives an eventually bounded family of roots of any
monic polynomial of positive degree with eventually bounded coefficients. -/
theorem exists_root_boundedSubring {q : Polynomial (boundedSubring U K)}
    (hq : q.Monic) (hd : 0 < q.natDegree) : ∃ x, q.IsRoot x := by
  let g (i : ι) : boundedSubring U K →+* K i :=
    (Pi.evalRingHom K i).comp (boundedSubring U K).subtype
  have hex (i : ι) : ∃ x, (q.map (g i)).IsRoot x :=
    IsAlgClosed.exists_root _ (ne_of_gt (natDegree_pos_iff_degree_pos.mp
      (by rw [hq.natDegree_map]; exact hd)))
  choose x hx using hex
  choose C hC using fun n ↦ (q.coeff n).property
  let B : ℕ → ℝ≥0 := fun n => (C n).toNNReal
  have hb : x ∈ boundedSubring U K := by
    refine ⟨((Finset.range q.natDegree).sup B + 1 : ℝ≥0),
      ((eventually_all_finset (Finset.range q.natDegree)).mpr (fun n _ ↦ hC n)).mono ?_⟩
    intro i hi
    rw [← coe_nnnorm]
    apply NNReal.coe_le_coe.mpr
    refine ((hx i).norm_lt_cauchyBound (hq.map _).ne_zero).le.trans ?_
    rw [cauchyBound, hq.natDegree_map, (hq.map _).leadingCoeff, nnnorm_one, div_one]
    refine add_le_add_left (Finset.sup_mono_fun ?_) _
    intro j hj
    rw [coeff_map]
    exact NNReal.coe_le_coe.mp ((hi j hj).trans (Real.le_coe_toNNReal _))
  refine ⟨⟨x, hb⟩, ?_⟩
  rw [IsRoot.def]
  ext i
  change g i (q.eval _) = 0
  rw [← eval_map_apply]
  exact hx i

/-- A metric ultraproduct of algebraically closed normed fields is algebraically closed. -/
theorem isAlgClosed : IsAlgClosed (Ultraproduct U K) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hl : p ∈ lifts (mk (U := U) (R := K)) :=
    p.lifts_iff_coeff_lifts.mpr fun _ ↦ mk_surjective _
  obtain ⟨q, rfl, hd, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  obtain ⟨x, hx⟩ := exists_root_boundedSubring hq (by rw [hd]; exact hirr.natDegree_pos)
  exact ⟨_, hx.map⟩

end Roots

/-! ## Realizing every positive radius -/

private lemma exists_norm_between (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
    {r s : ℝ} (hr₀ : 0 ≤ r) (hrs : r < s) : ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s := by
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  have ht := hr₀.trans_lt hrt
  obtain ⟨c, hc⟩ : ∃ c : K, 1 < ‖c‖ := NontriviallyNormedField.non_trivial
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ ((one_lt_div ht).mpr hts)
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; exact hc.not_ge hn.le)
  rw [div_pow, lt_div_iff₀ (pow_pos ht n)] at hn
  obtain ⟨m, hm₁, hm₂⟩ := exists_mem_Ico_zpow (pow_pos ht n) hc
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m + 1)) hn₀
  refine ⟨x, hrt.trans (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) ?_),
    lt_of_pow_lt_pow_left₀ n (ht.trans hts).le ?_⟩
  · rw [← norm_pow, hx, norm_zpow]
    exact hm₂
  · rw [← norm_pow, hx, norm_zpow, zpow_add₀ (zero_lt_one.trans hc).ne', zpow_one, mul_comm]
    exact (mul_le_mul_of_nonneg_left hm₁ (norm_nonneg _)).trans_lt hn

theorem allRadii_of_isAlgClosed
    {U : Ultrafilter ℕ} {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hU : (U : Filter ℕ) ≤ atTop) : AllRadii (Ultraproduct U (fun _ => K)) := by
  constructor
  intro r hr
  obtain ⟨s, -, hrs, hs⟩ := exists_seq_strictAnti_tendsto r
  choose x h₁ h₂ using fun n ↦ exists_norm_between K hr.le (hrs n)
  have ht : Tendsto (fun i ↦ ‖x i‖) (U : Filter ℕ) (𝓝 r) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun i ↦ (h₁ i).le) (fun i ↦ (h₂ i).le)).mono_left hU
  exact Ultraproduct.exists_norm_eq x ht

end OAI.Analysis.Nonarchimedean.Ultraproduct

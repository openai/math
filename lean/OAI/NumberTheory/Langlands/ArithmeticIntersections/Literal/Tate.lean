module

public import OAI.AlgebraicGeometry.Langlands.TateAlg.TateOne
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.AlgebraicGeometry.Langlands.Affinoid.TateAffinoid
import OAI.AlgebraicGeometry.Langlands.AffinoidNullstellensatz
import Mathlib.Analysis.Normed.Algebra.Spectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.PolyBound

/-!
# Two Tate algebra tools

A character in the closed polydisk above any proper ideal; a norming point
in the one-dimensional case.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open AlgebraicGeometry.Langlands

open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
variable {ι : Type*}

section
variable [CompleteSpace K] [Finite ι]

open TateAlg

lemma tate_exists_zero (I : Ideal (TateAlg ι K)) (hI : I ≠ ⊤) :
    ∃ (x : ι → K) (h : ∀ i, ‖x i‖ ≤ 1), ∀ f ∈ I,
      eval K x (fun i => .of_norm_le_one (h i)) f = 0 := by
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal I hI
  have := Affinoid.finite_quotient K M hm
  let g : TateAlg ι K ⧸ M →ₐ[K] K := IsAlgClosed.lift
  let φ := g.comp (Ideal.Quotient.mkₐ K M)
  let x i := φ (X i)
  have h i : ‖x i‖ ≤ 1 := (AlgHom.norm_apply_le_self φ (X i)).trans (by simp)
  refine ⟨x, h, ?_⟩
  rw [show eval K x (fun i => .of_norm_le_one (h i)) = φ from
    TateAlg.algHom_ext (continuous_eval ..) φ.toContinuousLinearMap.continuous
      (fun a => by rw [AlgHom.commutes, AlgHom.commutes]) (fun i => eval_X ..)]
  intro f hf
  change g (Ideal.Quotient.mk M f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle hf), map_zero]

end

open Polynomial

/-- Unit point missing specified residue classes. -/
lemma avoid (s : Finset K) :
    ∃ x : K, ‖x‖ = 1 ∧ ∀ a ∈ s, ‖x - a‖ = max 1 ‖a‖ := by
  classical
  let t := (insert 0 s).filter (fun a => ‖a‖ ≤ 1)
  have h0 : 0 ∈ t := by simp [t]
  have hn : 0 < t.card := Finset.card_pos.mpr ⟨_, h0⟩
  let P := ∏ a ∈ t, (X - C a)
  have hd : 0 < degree P := by
    simpa [P, degree_prod] using (show (0 : WithBot ℕ) < (t.card : WithBot ℕ) by exact_mod_cast hn)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P - 1)
    (by rw [degree_sub_eq_left_of_degree_lt (by simpa using hd)]; exact hd.ne')
  have hp : ∏ a ∈ t, ‖x - a‖ = 1 := by
    have e : P.eval x = 1 := by simpa [IsRoot, sub_eq_zero] using hx
    simpa [P, eval_prod] using congrArg norm e
  have hx' : ‖x‖ ≤ 1 := by
    by_contra! h
    have e a (ha : a ∈ t) : ‖x - a‖ = ‖x‖ := Ultra.norm_eq (by
      rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
      exact (Finset.mem_filter.mp ha).2.trans_lt h)
    rw [Finset.prod_congr rfl e, Finset.prod_const] at hp
    exact (one_lt_pow₀ h hn.ne').ne' hp
  have le a (ha : a ∈ t) : ‖x - a‖ ≤ 1 := Ultra.sub hx' (Finset.mem_filter.mp ha).2
  have e a (ha : a ∈ t) : ‖x - a‖ = 1 := by
    apply le_antisymm (le a ha)
    calc
      (1 : ℝ) = ‖x - a‖ * ∏ b ∈ t.erase a, ‖x - b‖ := by
        rw [Finset.mul_prod_erase _ (fun b => ‖x - b‖) ha, hp]
      _ ≤ ‖x - a‖ := mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ hb => le _ (Finset.mem_of_mem_erase hb)))
  refine ⟨x, by simpa using e 0 h0, fun a ha => ?_⟩
  rcases le_or_gt ‖a‖ 1 with h | h
  · rw [max_eq_left h]
    exact e _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ha, h⟩)
  · rw [max_eq_right h.le, norm_sub_rev]
    apply Ultra.norm_eq
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hx'.trans_lt h

lemma exists_poly_norming (P : K[X]) :
    ∃ x, ‖x‖ = 1 ∧ ‖TateAlg.ofPolynomial P‖ ≤ ‖P.eval x‖ := by
  classical
  obtain ⟨x, hx, he⟩ := avoid P.roots.toFinset
  refine ⟨x, hx, ?_⟩
  let Q (m : Multiset K) := (m.map (fun a => X - C a)).prod
  have bound (m : Multiset K) (h : ∀ a ∈ m, a ∈ P.roots) :
      ‖TateAlg.ofPolynomial (Q m)‖ ≤ ‖(Q m).eval x‖ := by
    induction m using Multiset.induction_on with
    | empty => simp [Q]
    | @cons a m ih =>
      rw [show Q (a ::ₘ m) = (X - C a) * Q m by simp [Q],
        eval_mul, eval_sub, eval_X, eval_C, norm_mul, map_mul]
      apply (norm_mul_le ..).trans
      refine mul_le_mul ?_ (ih (fun b hb => h _ (by simp [hb]))) (norm_nonneg _) (norm_nonneg _)
      rw [map_sub, TateAlg.ofPolynomial_X, TateAlg.ofPolynomial_C,
        he _ (Multiset.mem_toFinset.mpr (h a (by simp)))]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp)
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, eval_mul, eval_C, norm_mul P.leadingCoeff]
  exact (norm_mul_le ..).trans
    (mul_le_mul (by rw [TateAlg.ofPolynomial_C, TateAlg.norm_algebraMap])
      (bound P.roots (fun _ => id)) (norm_nonneg _) (norm_nonneg _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

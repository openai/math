module

public import OAI.AlgebraicGeometry.Langlands.CFF.Leading

/-! # At the center: reduction of algebraic functions -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine

namespace View

local notation "O" => affine (S : Set (Place k F))
local notation "G" => gauss (0 : K) 1

variable {Γ : Frame K S A} (V : View Γ R)

theorem tendsto_center_eval {f : O} (hf : f ≠ 0) :
    Tendsto (fun x => ‖V.point x (Γ.eval f)‖) (G).cn (𝓝 1) := by
  have ht : Tendsto pt (G).cn (𝓝 G) := tendsto_pt_cn G
  conv_rhs => rw [← V.D.wt_center f]
  refine Tendsto.congr' ?_ ((V.D.continuousAt_wt ?_).tendsto.comp ht)
  · filter_upwards [ht.eventually V.c.box_nhds] with x hx
    exact (V.norm_point_eval hx hf).symm
  · simp

theorem reduce_center {a} (ha : a ∈ Γ.alg) (hn : a ≠ 0) :
    ∃ (d : K) (f : O), d ≠ 0 ∧ f ≠ 0 ∧
      (∀ᶠ x in (G).cn, ‖d‖ * ‖V.point x a‖ = V.D.wt f (pt x)) ∧
      Tendsto (fun x => ‖V.point x a‖) (G).cn (𝓝 ‖d‖⁻¹) := by
  obtain ⟨d, f, ι, s, c, g, hd, hf, hc, eq⟩ :=
    leading V.m.rep Γ.eval Γ.commutes ha hn
  have ht := V.tendsto_center_eval hf
  have hp := ht.eventually (lt_mem_nhds zero_lt_one)
  have hs : ∀ᶠ x in (G).cn, ∀ i ∈ s,
      ‖V.point x (c i • Γ.eval (g i))‖ < ‖V.point x (Γ.eval f)‖ := by
    rw [eventually_all_finset]
    intro i hi
    by_cases h : g i = 0
    · simpa [h] using hp
    simp_rw [map_smul, norm_smul]
    exact ((V.tendsto_center_eval h).const_mul _).eventually_lt ht
      (by rw [mul_one]; exact hc _ hi)
  have he : ∀ᶠ x in (G).cn, ‖d‖ * ‖V.point x a‖ = ‖V.point x (Γ.eval f)‖ := by
    filter_upwards [hs, hp] with x hx hx'
    have hl : ‖∑ i ∈ s, V.point x (c i • Γ.eval (g i))‖ < ‖V.point x (Γ.eval f)‖ := by
      rcases Finset.eq_empty_or_nonempty s with h|h
      · simpa [h] using hx'
      · exact (h.norm_sum_le_sup'_norm _).trans_lt ((Finset.sup'_lt_iff h).mpr hx)
    rw [← norm_smul, ← map_smul, eq, map_add, map_sum,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne', max_eq_left hl.le]
  refine ⟨d, f, hd, hf, ?_, ?_⟩
  · filter_upwards [he, (tendsto_pt_cn G).eventually V.c.box_nhds] with x hx hx'
    exact hx.trans (V.norm_point_eval hx' hf)
  · rw [← mul_one ‖d‖⁻¹]
    refine (ht.const_mul _).congr' ?_
    filter_upwards [he] with x hx
    rw [← hx, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hd)]

end View

end OAI.AlgebraicGeometry.Langlands.CFF

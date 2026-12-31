module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Independent copies and definite representatives

For Paper 2 fc:fm:global and fc:standard:gauge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global


open Filter Topology
open scoped InnerProductSpace

variable {P H : Type*}
variable [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {θ : P →L[ℂ] H}

/-- A vector orthogonal to the kernel has fixed copies. -/
theorem map_adjoint (c : P →ₗᵢ[ℂ] P) (hc : ∀ x, θ (c x) = θ x) (y : H) :
    c (θ.adjoint y) = θ.adjoint y := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  have h : ⟪c (θ.adjoint y), θ.adjoint y⟫_ℂ = ⟪θ.adjoint y, θ.adjoint y⟫_ℂ := by
    rw [θ.adjoint_inner_right, hc, ← θ.adjoint_inner_right]
  rw [norm_sub_sq (𝕜 := ℂ), h, inner_self_eq_norm_sq, c.norm_map]
  ring

/-- Law of independent copies. -/
structure Independent (θ : P →L[ℂ] H) (c : ℕ → P →ₗᵢ[ℂ] P) : Prop where
  dense : DenseRange θ
  map (n x) : θ (c n x) = θ x
  pair {i j : ℕ} : i ≠ j → ∀ x y, ⟪c i x, c j y⟫_ℂ = ⟪θ x, θ y⟫_ℂ

namespace Independent

variable {c : ℕ → P →ₗᵢ[ℂ] P} (h : Independent θ c)
include h

theorem fixed (n y) : c n (θ.adjoint y) = θ.adjoint y := map_adjoint _ (h.map n) y

theorem right_inverse (y) : θ (θ.adjoint y) = y := by
  apply ext_inner_right ℂ
  intro v
  refine h.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  rw [← h.pair (by decide : 0 ≠ 1), h.fixed, θ.adjoint_inner_left, h.map]

theorem norm_adjoint (y) : ‖θ.adjoint y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      θ.adjoint_inner_left, h.right_inverse, inner_self_eq_norm_sq]

omit [CompleteSpace P] [CompleteSpace H] in
theorem sum_norm {x} (hx : θ x = 0) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, c i x‖ ^ 2 = n * ‖x‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, norm_add_sq (𝕜 := ℂ), ih, sum_inner, Finset.sum_eq_zero,
        map_zero, (c n).norm_map, Nat.cast_succ]
    · ring
    · intro i hi; rw [h.pair (Finset.mem_range.mp hi).ne, hx, inner_zero_left]

/-- Independent averages converge to the definite representative. -/
theorem tendsto (x : P) :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, c i x)
      atTop (𝓝 (θ.adjoint (θ x))) := by
  let y := θ.adjoint (θ x)
  have hx : θ (x - y) = 0 := by simp only [map_sub, y, h.right_inverse, sub_self]
  have t : Tendsto (fun n : ℕ => ‖x - y‖^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t' := t.sqrt
  rw [Real.sqrt_zero] at t'
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (t'.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have fix i : c i y = y := h.fixed _ _
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  have g :
      (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, c i (x - y) =
      (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, c i x - θ.adjoint (θ x) := by
    simp only [map_sub, fix, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ e]
  rw [← g, norm_smul, norm_inv, Complex.norm_natCast, mul_pow, h.sum_norm hx]
  field_simp

/-- Closed subspaces stable by copies. -/
theorem mem {D : Submodule ℂ P} (hc : IsClosed (D : Set P))
    (stable : ∀ i x, x ∈ D → c i x ∈ D) (dense : Dense (θ '' (D : Set P))) (y) :
    θ.adjoint y ∈ D := by
  have incl : θ '' (D : Set P) ⊆ θ.adjoint ⁻¹' (D : Set P) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hc.mem_of_tendsto (h.tendsto x) <| .of_forall fun _ =>
      D.smul_mem _ (D.sum_mem (fun _ _ => stable _ x hx))
  exact closure_minimal incl (hc.preimage θ.adjoint.continuous) (dense y)

end Independent

end OAI.NumberTheory.Langlands.FundamentalCurve.Global

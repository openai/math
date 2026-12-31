module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Turns

/-! # Simultaneous ruler -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

open Probability.Langlands

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]
    {a : S} {g : Price S F}
open scoped RealInnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma travel_image (T : E →ₗᵢ[ℝ] S) (y : I → E) (σ : Equiv.Perm I) :
    travel (T ∘ y) σ = travel y σ := by simp only [travel, Function.comp_apply, ← T.map_sub, T.norm_map]

private lemma swaps_image (T : E →ₗᵢ[ℝ] S) {y : I → E} {σ : Equiv.Perm I} {k : ℕ} {x z : E}
    (h : Swaps y σ k x z) : Swaps (T ∘ y) σ k (T x) (T z) where
  invol := h.invol
  ne := T.injective.ne h.ne
  pairs := by simpa [T.injective.eq_iff] using h.pairs
  count := by simpa [T.injective.eq_iff] using h.count
  pos := h.pos

lemma measure [ScoreAPI] [VolXAPI] [PlacementAPI] [WireAPI]
    (geo : Geo a g) (hom : g.Homogeneous) (T : E →ₗᵢ[ℝ] S) (ht : ∀ x, ⟪a,T x⟫ = 0) :
    ∃ r : Ruler E, ∀ {I : Type} [Fintype I] [DecidableEq I] (y : I → E),
      Profile r y (pressure a g (T ∘ y)) := by
  let p := normalCall 1 0
  have hp : 0 < p := normalCall_one_zero_pos
  obtain ⟨c,hc,h⟩ := step_bounds geo hom
  let C := 16 + 34/p + p/c
  have cp : 0 < C := by unfold C; positivity

  have h1 : 0 < 34/p := by positivity
  have h2 : 0 < p/c := by positivity
  let r : Ruler E := {
    C := C
    cp := cp
    s := fun k v ↦ step a g k (T v) / p
    smul := by
      intro k v t hr
      rw [T.map_smul,step_scale geo (ht _) hom k hr,mul_div_assoc]
    quad := by intro k v; rw [step_quad geo (ht _),mul_div_assoc]
    lower := by
      intro v
      have lo := (h _ (ht v)).1
      rw [T.norm_map] at lo
      calc
        _ = p/c * ((c*‖v‖)/p) := by field_simp
        _ ≤ _ := mul_le_mul (by unfold C; linarith)
          (div_le_div_of_nonneg_right lo hp.le) (by positivity) cp.le
    upper := by
      intro v
      have hi := (h _ (ht v)).2
      rw [T.norm_map] at hi
      refine (div_le_div_of_nonneg_right hi hp.le).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (norm_nonneg _)
  }
  refine ⟨r, fun {I} _ _ y ↦ ?_⟩
  have hy : ∀ i, ⟪a,(T ∘ y) i⟫ = 0 := fun _ ↦ ht _
  refine ⟨pressure_nn geo hy,fun σ δ hd ↦ ?_,fun σ k x z hs ↦ ?_⟩
  · have hn : 0 ≤ travel y σ := Real.sqrt_nonneg _
    refine pressure_tail geo hy σ (by have := r.cp; positivity) ?_
    rw [travel_image]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (show 8 ≤ C/2 by unfold C; linarith) hn) hd.le

  · rw [peak_swaps (swaps_image T hs) geo hy (ht _) (ht _),← T.map_sub]
    exact (div_mul_cancel₀ _ hp.ne').symm

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND

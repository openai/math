module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic

/-!
# Tiny downward perturbations

One can make intercepts pairwise distinct by arbitrarily small strictly
downward changes.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace Pair

open Filter Topology Function

variable {ι : Type*} [Finite ι]

/-- Strict downward perturbation smaller than `ε`, with all intercepts distinct. -/
lemma exists_b_injective_approx (f : ι → Pair) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → Pair, Injective (fun i => (g i).b) ∧
      ∀ i P, f i P - ε < g i P ∧ g i P < f i P := by
  classical
  let := Fintype.ofFinite ι
  let k (i : ι) : ℝ := (Fintype.equivFin ι i).val + 1
  have hk (i) : 0 < k i := by unfold k; positivity
  have hinj : Injective k := fun i j e =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (add_right_cancel e)))
  let b (t : ℝ) (i : ι) := (f i).b - t * k i
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t * k i < ε := by
    rw [eventually_all]
    intro i
    exact (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (by simpa using hε))

  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, b t i = b t j → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : (f i).b = (f j).b
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
      simp only [b, e] at h
      exact hinj (mul_left_cancel₀ ht.ne' (sub_right_inj.mp h))
    · have hc : Continuous (fun t => b t i - b t j) := by unfold b; fun_prop
      have h0 : b 0 i - b 0 j ≠ 0 := by simpa [b, sub_eq_zero]
      filter_upwards [hc.continuousWithinAt.eventually (eventually_ne_nhds h0)] with t h h'
      exact (h (sub_eq_zero.mpr h')).elim
  obtain ⟨t, ⟨hsmall, hsep⟩, ht⟩ :=
    ((hsmall.and hsep).and (eventually_mem_nhdsWithin)).exists
  refine ⟨fun i => ⟨(f i).site, b t i⟩, fun _ _ => hsep _ _, fun i P => ?_⟩
  have := mul_pos (show 0 < t from ht) (hk i)
  specialize hsmall i
  simp only [apply_def, b]
  constructor <;> linarith

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis

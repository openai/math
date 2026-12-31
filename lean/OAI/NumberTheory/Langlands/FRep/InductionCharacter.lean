module

public import OAI.NumberTheory.Langlands.FRep.Frobenius

/-!
# Character formula for induction
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H] (X : FRep k H)
variable {f : H →* G} [f.range.FiniteIndex] (hf : Function.Injective f) (s : CosetSection f)

theorem ρ_indIn (g : G) (i : G ⧸ f.range) (x : X) :
    (X.ind f).ρ g (X.indIn hf (s i) x) =
      X.indIn hf (s (g • i)) (X.ρ (s.cocycle g i) x) := by
  rw [← indIn_mul, ← s.mul_cocycle, indIn_mul_apply]

section

variable [Fintype (G ⧸ f.range)]

theorem trace_ind (m : Module.End k (X.ind f)) :
    LinearMap.trace k _ m =
      ∑ i, LinearMap.trace k _ (X.indEval f (s i)⁻¹ ∘ₗ m ∘ₗ X.indIn hf (s i)) := by
  have h : ∑ i, X.indIn hf (s i) ∘ₗ X.indEval f (s i)⁻¹ ∘ₗ m = m := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact X.sum_indIn hf s (m x)
  conv_lhs => rw [← h, map_sum]
  exact Finset.sum_congr rfl fun _ _ => LinearMap.trace_comp_cycle _ _ _

include hf

theorem char_ind [DecidableEq (G ⧸ f.range)] (g : G) :
    (X.ind f).char g =
      ∑ i, if g • i = i then X.char (s.cocycle g i) else 0 := by
  rw [char, X.trace_ind hf s]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [char]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ρ_indIn, hi, indEval_in]
  · rw [← map_zero (LinearMap.trace k X)]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ρ_indIn,
      LinearMap.zero_apply, indEval_in_zero]
    rwa [s.mk_apply, s.mk_apply, ne_comm]

end

include hf

theorem char_ind_fixed (g : G) [Fintype {i : G ⧸ f.range // g • i = i}] :
    (X.ind f).char g = ∑ i : {i : G ⧸ f.range // g • i = i}, X.char (s.cocycle g i) := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  rw [X.char_ind hf s, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem char_ind_zero {g : G} (h : ∀ i : G ⧸ f.range, g • i ≠ i) :
    (X.ind f).char g = 0 := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  rw [X.char_ind hf default]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

/-- Induction preserves equality of characters. -/
theorem char_ind_eq {X Y : FRep k H} (h : X.char = Y.char) :
    (X.ind f).char = (Y.ind f).char := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  funext g
  rw [X.char_ind hf default, Y.char_ind hf default, h]

end OAI.NumberTheory.Langlands.FRep

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Rates
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Frame.Path
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivatives of initial shapes
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

variable {φ ψ : TimeGroup G → ℝ}

theorem initial_cont (hp : Smooth φ) (hq : Smooth ψ) : Continuous (initial φ ψ) :=
  (continuous_scale.comp continuous_fst).mul
    ((((hp.continuous.comp continuous_fst).add
      (hq.continuous.comp (continuous_snd.mul continuous_fst.inv))).sub continuous_const).max
        continuous_const)

omit [TopologicalSpace G] [IsMatrixLie G] in
theorem initial_nonneg (φ ψ : TimeGroup G → ℝ) : 0 ≤ initial φ ψ :=
  fun _ => mul_nonneg (scale_pos _).le (le_max_right ..)

namespace Frame

variable (F : Frame G) (i : Axis) (j : Fin F.n) (z : TimeGroup G × TimeGroup G)

private theorem positive_part {f : ℝ → ℝ} {a b : ℝ} (h : Rate f a b) :
    ∃ c, Rate (fun t => max (f t) 0) (max a 0) c ∧ (0 < max a 0 → c = b) := by
  rcases h.sort (Rate.of_deriv (hasDerivAt_const _ (0 : ℝ)) rfl) with r|⟨e,r,_⟩
  · exact ⟨b, r.2.1, fun _ => rfl⟩
  · exact ⟨_, r, fun l => ((max_eq_right e).not_gt l).elim⟩

theorem initial_rate (hp : Smooth φ) (hq : Smooth ψ) :
    Rate (fun s => initial φ ψ (F.walk i j s z)) (initial φ ψ z) (F.D i (initial φ ψ) j z) ∧
      (0 < initial φ ψ z →
        F.D i (initial φ ψ) j z = scale z.1 *
          (F.left j ψ (z.2*z.1⁻¹) - if i = .x then F.right j φ z.1 else 0)) := by
  let h : Shape(G) := fun u => scale u.1 * (φ u.1 + ψ (u.2*u.1⁻¹) - 1)
  have e (u) : initial φ ψ u = max (h u) 0 := by
    simp [initial, h, mul_max_of_nonneg _ _ (scale_pos _).le]
  have path (s) :
      h (F.walk i j s z) = scale z.1 *
        (ψ (z.2*z.1⁻¹ * F.path j s) +
          φ (if i = .x then (F.path j s)⁻¹*z.1 else z.1) - 1) := by
    cases i <;>
      simp [h, walk, Axis.activeFirst, Axis.move, Axis.pair, scale_mul, mul_assoc, add_comm]
  have dp : HasDerivAt (fun s => φ (if i = .x then (F.path j s)⁻¹*z.1 else z.1))
      (-(if i = .x then F.right j φ z.1 else 0)) 0 := by
    cases i
    · simpa using F.reverse_has hp j z.1
    · simp only [reduceCtorEq, ↓reduceIte, neg_zero]
      exact hasDerivAt_const ..

  have hr : Rate (fun s => h (F.walk i j s z)) (h z)
      (scale z.1 * (F.left j ψ (z.2*z.1⁻¹) - if i = .x then F.right j φ z.1 else 0)) := by
    simp only [path]
    exact Rate.of_deriv
      ((((F.left_has hq j _).add dp).sub_const 1).const_mul _)
      (by simp [h, add_comm])
  obtain ⟨c, hc, hp'⟩ := positive_part hr
  simp only [D, e, hc.speed_eq]
  exact ⟨hc, hp'⟩

theorem initial_valid [MeasurableSpace G] {c : Profile G}
    (hp : Smooth φ) (hq : Smooth ψ) (h : ShapeBound c (initial φ ψ)) :
    F.Valid c (initial φ ψ) where
  toShapeBound := h
  rate i j z := (F.initial_rate i j z hp hq).1

theorem bill_y_initial (hp : Smooth φ) (hq : Smooth ψ) :
    F.bill .y (initial φ ψ) z = initial φ ψ z *
      (∑ j, (scale z.1 * F.left j ψ (z.2*z.1⁻¹))^2) / (2 * scale z.1 * scale z.2) := by
  unfold bill
  rcases (initial_nonneg φ ψ z).eq_or_lt with e|l
  · rw [← e, Pi.zero_apply, zero_mul, zero_mul]
  · simp [fun j => (F.initial_rate .y j z hp hq).2 l]

theorem bill_y_initial_con (hp : Smooth φ) (hq : Smooth ψ) :
    Continuous (F.bill .y (initial φ ψ)) := by
  simp_rw [funext (fun z => F.bill_y_initial z hp hq)]
  have hd := F.left_con hq
  have hc := initial_cont hp hq
  fun_prop (disch := intro z; simp [scale_ne_zero])

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

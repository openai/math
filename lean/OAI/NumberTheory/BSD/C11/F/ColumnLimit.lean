module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Sandwich
public import OAI.NumberTheory.BSD.C11.F.Frame2
public import OAI.NumberTheory.BSD.C11.F.ColProbe
public import OAI.NumberTheory.BSD.C11.B.QDegree
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.C11

open Filter MeasureTheory HeckeWeil.AR
open scoped Topology Quaternion

/-- Pass from scale multiples of primitive directions to any direction;
simultaneously send the scale to zero. -/
lemma Frame2.induction
    {P : (Fin 2 → ℝ) → ℝ → Prop}
    (hc : IsClosed {w : (Fin 2 → ℝ) × ℝ | P w.1 w.2})
    (h : ∀ (f : Frame2) (t : ℝ), P (t • f.x) t)
    (r : Fin 2 → ℝ) : P r 0 := by
  have h₁ (f : Frame2) (t : ℝ) : P (t • f.x) 0 := by
    let c (n : ℕ) := t * (1 / ((n : ℝ) + 1))
    have ht : Tendsto c atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
    have hk : Tendsto (fun n => c n • f.y + t • f.x) atTop (𝓝 (t • f.x)) := by
      simpa using (ht.smul_const f.y).add_const (t • f.x)
    refine hc.mem_of_tendsto (hk.prodMk_nhds ht) (.of_forall fun n => ?_)
    change P _ _
    have hn := h (f.swap.shear (n + 1)) (c n)
    have hm : c n * ((n : ℤ) + 1 : ℤ) = t := by
      unfold c; push_cast; field_simp
    rwa [x_shear, x_swap, y_swap, smul_add, ← Int.cast_smul_eq_zsmul ℝ,
      smul_smul, hm] at hn
  by_cases hr : r 0 = 0
  · have : r = r 1 • std.swap.x := by
      ext i; fin_cases i <;> simp [hr]
    rw [this]; exact h₁ _ _
  have h₂ (s : ℝ) : P ![r 0, r 0 * s] 0 := by
    induction s using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp => exact hc.preimage ((show Continuous (fun s => ![r 0, r 0 * s]) from by fun_prop).prodMk
        continuous_const)
    | ih q =>
      obtain ⟨f,hf⟩ := exists_of_coprime ![q.den, q.num] q.isCoprime_num_den.symm
      have : ![r 0, r 0 * q] = (r 0 / (q.den : ℝ)) • f.x := by
        have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        ext i; fin_cases i <;> simp [x,hf,Rat.cast_def,hn]; ring
      rw [this]; exact h₁ _ _
  simpa [mul_div_cancel₀ (r 1) hr, show ![r 0, r 1] = r by ext i; fin_cases i <;> rfl] using h₂ (r 1 / r 0)

variable {ι : Type}

namespace Score

lemma eval_smul_left (t : ℝ) (z : ι → ℍ) (u : ι → ℂ) :
    eval (t • z) u = t^2 • eval z u := by
  ext v
  rw [eval_apply, QuadraticMap.map_smul, LinearMap.smul_apply, eval_apply, sq]
  rfl

lemma eval_smul_right (t : ℝ) (z : ι → ℍ) (u : ι → ℂ) :
    eval z (t • u) = t^2 • eval z u := by
  ext v
  rw [eval_apply, QuadraticMap.map_smul, LinearMap.smul_apply, eval_apply, sq]

lemma test_smul (t : ℝ) (z : ι → ℍ) (K : Double ι) :
    test (t • z) K = t^2 • test z K := by
  induction K using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u => rw [test_of, test_of, eval_smul_left, smul_comm]
  | neg _ ih => rw [map_neg, map_neg, ih, smul_neg]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, smul_add]

lemma mixed_smul (t : ℝ) (z : ι → ℍ) (r : Fin 2 → ℝ)
    (L : Double (ι × Fin 2)) :
    mixed z (t • r) L = mixed (t • z) r L := by
  suffices mixed z (t • r) = mixed (t • z) r by rw [this]
  apply FreeAbelianGroup.lift_ext
  intro u
  have : alongR (t • r) u = t • alongR r u := by
    ext i : 1
    simp only [alongR, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
  rw [mixed_of, mixed_of, this, eval_smul_left, eval_smul_right]

lemma continuous_mixed [Fintype ι] (z : ι → ℍ) (L : Double (ι × Fin 2)) (v : Score ι) :
    Continuous (fun r => mixed z r L v) := by
  induction L using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact continuous_const
  | of u =>
      have hc : Continuous (fun r => alongR r u) := by unfold alongR; fun_prop
      simp only [mixed_of_apply]
      exact continuous_const.mul (continuous_const.quad_app hc)
  | neg _ ih =>
      simp only [map_neg, LinearMap.neg_apply]
      exact ih.neg
  | add _ _ ih jh =>
      simp only [map_add, LinearMap.add_apply]
      exact ih.add jh

end Score

variable [Fintype ι] {L : Type*} [RankLat L] {D : QDegree (ι × Fin 2) L}
variable {α : Type*} [MeasurableSpace α] {x : Label L α} {v : α → Score ι}

/-- Resolution by column limit with a fixed error word. -/
lemma resolved_column
    (hi : Integrable v x.mass)
    (hs : ∀ p, x.All (D.probe p).Splits)
    (g : (Fin 2 → ℝ) → (ι → ℍ) → Score ι →ₗ[ℝ] ℝ)
    (hg : ∀ (t : ℝ) r z, g (t • r) z = g r (t • z))
    (hc : ∀ z w, Continuous (fun r => g r z w))
    (K : Double ι)
    (hu : ∀ (f : Frame2) z, (D.probe (colProbe f.x z)).UpperScore x
      (fun a => g f.x z (v a) + Score.test z K (v a)))
    (hl : ∀ (f : Frame2) z, (D.probe (colProbe f.x z)).LowerScore x
      (fun a => g f.x z (v a) - Score.test z K (v a)))
    (r : Fin 2 → ℝ) (z : ι → ℍ) :
    (D.probe (colProbe r z)).Resolved x (fun a => g r z (v a)) := by
  let U r (t : ℝ) := g r z + t^2 • Score.test z K
  let B r (t : ℝ) := g r z - t^2 • Score.test z K
  let P r t :=
    (D.probe (colProbe r z)).UpperScore x (fun a => U r t (v a)) ∧
    (D.probe (colProbe r z)).LowerScore x (fun a => B r t (v a))
  suffices h : P r 0 by
    simp only [P, U, B, sq, mul_zero, zero_smul, add_zero, sub_zero] at h
    exact Degree.resolved_of_sandwich (hs _) h.1 h.2
  refine Frame2.induction ?_ ?_ r
  · have hd u : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        (D.probe (colProbe p.1 z)).d u) := by
      simp only [QDegree.d_probe]
      exact (QHerm.continuous_eval (ι := ι × Fin 2)).comp₂ continuous_const
        (continuous_colProbe continuous_fst continuous_const)
    refine (Degree.isClosed_upperScore (T := fun p : (Fin 2 → ℝ) × ℝ => U p.1 p.2)
      -- Going via D.reg avoids expensive conversion comparing whole probes.
      (fun _ _ => (D.reg_probe _).trans (D.reg_probe _).symm) hd hi ?_).inter
      (Degree.isClosed_lowerScore (T := fun p : (Fin 2 → ℝ) × ℝ => B p.1 p.2) hd hi ?_)
    · intro w
      simp only [U, LinearMap.add_apply, LinearMap.smul_apply]
      exact ((hc z w).comp continuous_fst).add ((continuous_snd.pow 2).smul continuous_const)
    · intro w
      simp only [B, LinearMap.sub_apply, LinearMap.smul_apply]
      exact ((hc z w).comp continuous_fst).sub ((continuous_snd.pow 2).smul continuous_const)
  · intro f t
    have hcol : colProbe (t • f.x) z = colProbe f.x (t • z) := by
      rw [map_smul, LinearMap.smul_apply, map_smul]
    simp only [P, U, B, hg, ← Score.test_smul, hcol]
    exact ⟨hu _ _, hl _ _⟩

end OAI.NumberTheory.BSD.C11

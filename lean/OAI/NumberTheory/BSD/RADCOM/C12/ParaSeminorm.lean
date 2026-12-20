module
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Para
import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym

/-! # Representing lattice quadratic functions by seminorms -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Para

private theorem triangle {G : Type*} [AddCommGroup G] {q : G → ℝ}
    (h : Para q) (hq : ∀ x, 0 ≤ q x) (x y : G) :
    √(q (x+y)) ≤ √(q x) + √(q y) := by
  have cs : polar q x y ≤ √(q x) * √(q y) := by
    rw [← Real.sqrt_mul (hq x)]
    exact Real.le_sqrt_of_sq_le (h.polar_sq_le hq x y)
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (hq x), Real.sq_sqrt (hq y),
    ← plus_two_polar q x y, smul_eq_mul]
  linarith only [cs]

open OAI.NumberTheory.BSD.RADCOM.Energy
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem exists_seminorm {f : (ι → ℤ) → ℝ} (h : Para f) (hf : ∀ x, 0 ≤ f x) :
    ∃ p : Seminorm ℝ (ι → ℝ), ∀ x, f x = p (fun i => x i) ^ 2 := by
  obtain ⟨A,r⟩ := h.represent
  have hA : 0 ≤ A := SymMat.nonneg_of_ev_int (fun x => (r x) ▸ hf x)
  have hq : Para (fun x => A.ev x x) := by
    intro x y
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have nn := SymMat.nonneg_iff.mp hA
  refine ⟨{
    toFun x := √(A.ev x x)
    map_zero' := by simp
    add_le' := hq.triangle nn
    neg' := by simp
    smul' := ?_ }, fun x => (r x).trans (Real.sq_sqrt (nn _)).symm⟩
  intro c x
  rw [map_smul, map_smul, LinearMap.smul_apply, ← mul_smul, ← sq, smul_eq_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

theorem exists_seminorm_prod {f : (ι → ℤ) × (κ → ℤ) → ℝ} (h : Para f) (hf : ∀ x, 0 ≤ f x) :
    ∃ p : Seminorm ℝ ((ι → ℝ) × (κ → ℝ)), ∀ x y,
      f (x,y) = p ((fun i => x i), (fun i => y i)) ^ 2 := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ ℤ ℤ
  let e' := LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ
  obtain ⟨p, hp⟩ := (h.comp e.toLinearMap.toAddMonoidHom).exists_seminorm (fun _ => hf _)
  refine ⟨p.comp e'.symm.toLinearMap, fun x y => ?_⟩
  change f (x,y) = p (e'.symm _) ^ 2
  have z := hp (Sum.elim x y)
  have w : e' (fun i => ((Sum.elim x y i : ℤ) : ℝ)) =
      ((fun i => (x i : ℝ)), (fun i => (y i : ℝ))) := rfl
  rw [← w, e'.symm_apply_apply]
  exact z

end OAI.NumberTheory.BSD.RADCOM.C11.Para

namespace OAI.NumberTheory.BSD.RADCOM
variable {ι κ : Type*}

theorem of_scaled_integers_prod (P : (ι → ℝ) → (κ → ℝ) → Prop)
    (hclosed : IsClosed {u : (ι → ℝ) × (κ → ℝ) | P u.1 u.2})
    (h : ∀ (r : ℝ), 0 < r → ∀ (x : ι → ℤ) (y : κ → ℤ),
      P (r • (fun i => (x i : ℝ))) (r • (fun i => (y i : ℝ))))
    (x : ι → ℝ) (y : κ → ℝ) : P x y := by
  refine of_scaled_integers (fun z : ι ⊕ κ → ℝ =>
    P (fun i => z (.inl i)) (fun i => z (.inr i))) ?_ ?_ (Sum.elim x y)
  · have hc : Continuous (fun z : ι ⊕ κ → ℝ =>
        ((fun i => z (.inl i)), (fun i => z (.inr i)))) := by fun_prop
    exact hclosed.preimage hc
  · exact fun r hr z => h r hr (fun i => z (.inl i)) (fun i => z (.inr i))

end OAI.NumberTheory.BSD.RADCOM

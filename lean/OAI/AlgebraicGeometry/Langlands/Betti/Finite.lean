module

public import OAI.AlgebraicGeometry.Langlands.Betti.Metric
public import OAI.AlgebraicGeometry.Langlands.Betti.Sheets
import Mathlib.MeasureTheory.Integral.Pi

/-!
Finite volume: expand the top power. Each term is pulled from a tuple
of units, so use finite-degree mass bound.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open _root_.MeasureTheory
namespace Cusp

variable {A B : Type} [Ring A] [Ring B] {n : ℕ}

def product : {n : ℕ} → (Fin n → A) → A
  | 0, _ => 1
  | _+1, a => a 0 * product (fun i => a i.succ)

lemma product_expand {ι : Type} [Fintype ι] (a : ι → A) (n : ℕ) :
    (∑ i, a i)^n = ∑ k : Fin n → ι, product (fun j => a (k j)) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type,
      pow_succ', ih, Finset.sum_mul]
    simp only [Finset.mul_sum, product, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

variable [Algebra ℂ A] [Algebra ℂ B]

lemma product_map (L : A →ₐ[ℂ] B) (a : Fin n → A) :
    L (product a) = product (fun i => L (a i)) := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product, map_mul, ih, product]

lemma product_smul (r : Fin n → ℂ) (a : Fin n → A) :
    product (fun i => r i • a i) = (∏ i, r i) • product a := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product, product, ih (fun i => r i.succ), smul_mul_assoc, mul_smul_comm,
      smul_smul, Fin.prod_univ_succ]

end Cusp

namespace CuspData
open Cusp Blade

variable {U X : Type} [TopologicalSpace U] [PlotSpace U]
  [TopologicalSpace X] [PlotSpace X]
  {n : ℕ} {f : U → X} {ι : Type} {g : ι → U → ℂ} (h : CuspData n f g)
  (k : Fin n → ι)

def coordLine (i : Fin n) : V n →L[ℂ] V 1 := .pi (fun _ => .proj i)

def cell (i : Fin n) := cPull (coordLine i) (vol 0)

lemma tuple_ev {p : V n → U} {z} (hp : Plot p z) :
    let q : V n → V n := fun w i => g (k i) (p w)
    (product (fun i => h.summand (k i))).ev p z =
      (↑(∏ i, density (q z i)) : ℂ) •
        pull (fderiv ℝ q z) (product cell) := by
  intro q
  have hh : Holo (fun u i => g (k i) u) := holo_pi.mpr fun _ => h.holo _
  have hq : Plot q z := hh.plot hp
  have hd := hq.analyticAt.differentiableAt
  change (Form.eval p z) _ = _
  rw [hd.fderiv_restrictScalars ℝ, product_map, product_map, Complex.ofReal_prod,
    ← product_smul]
  apply congrArg product
  funext i
  change (h.summand _).ev _ _ = _ • cPull (fderiv ℂ q z) (cell i)
  have he : (fun z (_ : Fin 1) => g (k i) (p z)) = (coordLine i) ∘ q := rfl
  rw [h.ev_summand hp, he, ((coordLine i).hasFDerivAt.comp z hd.hasFDerivAt).fderiv, cPull_comp]
  rfl

variable [MeasurableSpace U] [BorelSpace U] [Nice U] [PureDim U n]

lemma tuple_lOne : Form.LOne n (product (fun i => h.summand (k i))) := by
  have hh : Holo (fun u i => g (k i) u) := holo_pi.mpr fun _ => h.holo _
  let c := ‖top (product (cell (n := n)))‖
  have hD : Integrable (fun z : V n => ∏ i, density (z i)) :=
    Integrable.fintype_prod (fun _ => density_integrable)
  apply Form.lOne_pull hh (h.bound k) (hD.mul_const c)
  intro e z hz
  let q : V n → V n := fun w i => g (k i) (e w)
  have hq : Plot q z := hh.plot (e.plot hz)
  have hnon : 0 ≤ ∏ i, density (q z i) :=
    Finset.prod_nonneg (fun _ _ => (density_pos (h.ne _ _)).le)
  rw [Form.read, h.tuple_ev k (e.plot hz)]
  change ‖top ((↑(∏ i, density (q z i)) : ℂ) • pull (fderiv ℝ q z) _)‖ = _
  rw [map_smul, top_pull, norm_smul, norm_mul, Complex.norm_of_nonneg hnon,
    Complex.norm_of_nonneg (jac_nonneg hq), mul_left_comm]
  rfl

lemma volume_finite [Fintype ι] : Form.LOne n (h.metric ^ n) := by
  rw [metric, product_expand]
  exact Form.lOne_sum fun k _ => h.tuple_lOne k

end CuspData
end OAI.AlgebraicGeometry.Langlands.Betti

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Repricing

For `Sym`, decreasing input costs if allowed to increase symbol size.
For `Fits`, increasing the input costs, decreasing the output costs,
or increasing both by the same factor.
For `Drift`, trading size for cost since the zeroth derivative doesn't matter.
In particular a map whose first derivatives are symbols at unit cost
can be passed to larger isotropic cost while keeping this property.

For converting `Drift` at inverse size to `Fits`, see also
`Drift.fits_inv` (Calc.Implicit).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
namespace Gauge

variable {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Gauge} {k : ℕ∞} {f : ℋ (E → F)} {x : ℋ E}
  {c c' : ℋ (ι → ℝ)} {d d' : ℋ (κ → ℝ)} {s t : ℋ ℝ} {m : Mask ι}

theorem Sym.cost_iso {a b : ℋ ℝ} (h : P.Sym k f x (fun _ => a) s m) (hc : P.Dom a b) :
    P.Sym k f x (fun _ => b) s m :=
  h.cost fun _ => hc

/-- Trade derivative cost for symbol size. -/
theorem Sym.trade (hf : P.Sym k f x c s m) (q : ℋ ℝ)
    (hc : ∀ i, P.Dom (c i) (q * c' i))
    (hs : ∀ n : ℕ, n ≤ k → P.Dom (s * q ^ n) t) :
    P.Sym k f x c' t m := by
  refine ⟨hf.uc, fun w hw hm => ((hf.cost hc).bound w hw hm).trans ?_⟩
  simp only [List.prod_map_mul, List.map_const', List.prod_replicate, ← mul_assoc]
  exact (hs w.length hw).mul_right _

theorem Sym.decost {n : ℕ} {q : ℋ ℝ} (hf : P.Sym k f x (fun _ => q) s m) (hn : n ≤ k)
    (hs : ∀ j ≤ n, P.Dom (s * q ^ j) t) :
    P.Sym n f x (fun _ => 1) t m :=
  (hf.lower hn).trade q (fun _ => by simp only [mul_one]; exact .refl)
    (fun j h => hs j (Nat.cast_le.mp h))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.one_dom (K : Scale) : P.Dom (1 : ℋ ℝ) K.val :=
  .of_le (Ev.all (by intro; rw [norm_one]; exact K.one_lt.le.trans (le_abs_self _)))

theorem Fits.cost_left [Axes F κ] (hf : P.Fits k f x c d m) (hc : ∀ i, P.Dom (c i) (c' i)) :
    P.Fits k f x c' d m :=
  ⟨hf.uc, fun w j hn hw hm => (hf.bound w j hn hw hm).trans (Dom.list_prod _ fun i _ => hc i)⟩

theorem Fits.cost_right [Axes F κ] (hf : P.Fits k f x c d m) (hd : ∀ j, P.Dom (d' j) (d j)) :
    P.Fits k f x c d' m :=
  ⟨hf.uc, fun w j hn hw hm => ((hd j).mul_right _).trans (hf.bound w j hn hw hm)⟩

/-- Both costs can be increased by the same factor: the derivative word
is nonempty, while the output cost is used just once. -/
theorem Fits.ramp [Axes F κ] {r : ℋ ℝ} (hf : P.Fits k f x c d m) (h : P.Dom (1 : ℋ ℝ) r) :
    P.Fits k f x (r • c) (r • d) m := by
  refine ⟨hf.uc, ?_⟩
  rintro (_ | ⟨i, w⟩) j hn hw hm
  · contradiction
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ((hf.bound _ j hn hw hm).mul_left r).trans ?_
  simp only [List.map_cons, List.prod_cons, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  exact (Dom.list_prod w fun i _ => by simpa using h.mul_right (c i)).mul_left _

theorem Fits.of_ordinary [Axes F κ] (hf : ordinary.Fits k f x c d m) : P.Fits k f x c d m :=
  ⟨hf.uc, fun w j hn hw hm => (hf.bound w j hn hw hm).of_ordinary⟩

theorem Drift.reprice (hf : P.Drift k f x c s m) (hc : ∀ i, P.Dom (c i) (c' i))
    (hs : ∀ i, P.Dom (s * c i) (t * c' i)) : P.Drift k f x c' t m := by
  refine ⟨hf.uc, fun w hn hw hm => (hf.bound w hn hw hm).trans ?_⟩
  cases w with
  | nil => contradiction
  | cons i w =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact (hs i).mul_real (Dom.list_prod _ fun j _ => hc j)

theorem Drift.raise_iso (hf : P.Drift k f x (fun _ => s) (s⁻¹) m) (h : P.Dom s t) :
    P.Drift k f x (fun _ => t) (t⁻¹) m := by
  refine hf.reprice (fun _ => h) (fun _ => ?_)
  refine Dom.of_le ?_
  by_cases hs : Ev (s = 0)
  · evt [hs]
    rw [hs, mul_zero, norm_zero]
    exact abs_nonneg _
  have hs := Ev.not_iff.mpr hs
  evt [hs, h.ne_of_ne hs] with hs ht
  rw [Real.norm_eq_abs, inv_mul_cancel₀ hs, inv_mul_cancel₀ ht]

theorem Drift.raise_unit (hf : P.Drift k f x 1 1 m) (h : P.Dom (1 : ℋ ℝ) t) :
    P.Drift k f x (fun _ => t) (t⁻¹) m := by
  apply raise_iso _ h
  simpa using! hf

end Gauge

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

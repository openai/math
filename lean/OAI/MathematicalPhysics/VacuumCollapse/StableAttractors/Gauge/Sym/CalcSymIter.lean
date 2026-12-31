module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Symbols with isotropic cost and iterated Fréchet derivatives

Repackage the bounds on coordinate words as estimates on the
whole derivative at each order. For this direction we need a finite
coordinate system; the converse is simpler.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym

set_option autoImplicit false

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {k : ℕ∞} {f : ℋ (E → F)} {x : ℋ E} {a s : ℋ ℝ}

theorem iter_iso [Finite ι] (h : G.Sym k f x (fun _ => a) s) (m : ℕ) (hm : m ≤ k) :
    G.Dom (iteratedFDeriv ℝ m f x) (s * a ^ m) := by
  cases nonempty_fintype ι
  induction m generalizing F k s with
  | zero =>
    simp only [pow_zero, mul_one]
    exact h.val.mono_left (.all norm_iteratedFDeriv_zero.le)
  | succ m ih =>
    simp only [pow_succ', ← mul_assoc]
    have hd := h.drift.fderiv_iso (l := m) (by simpa only [Nat.cast_succ] using hm)
    exact (ih hd le_rfl).mono_left (.all norm_iteratedFDeriv_fderiv.ge)

theorem iter_one [Finite ι] (h : G.Sym k f x 1 s) (m : ℕ) (hm : m ≤ k) :
    G.Dom (iteratedFDeriv ℝ m f x) s := by
  simpa only [one_pow, mul_one] using iter_iso (a := 1) h m hm

theorem of_iter_iso (hr : UCAt k f x)
    (h : ∀ m : ℕ, m ≤ k → G.Dom (iteratedFDeriv ℝ m f x) (s * a ^ m)) :
    G.Sym k f x (fun _ => a) s := by
  refine ⟨hr, fun w hw _ => ?_⟩
  simp only [List.map_const', List.prod_replicate]
  refine Dom.trans (.of_const (C := ∏ i, ‖axis E (w.get i)‖) ?_) (h _ hw).norm
  evt [hr _ hw] with h
  rw [abs_norm, pds_eq_iter _ h, mul_comm]
  exact ContinuousMultilinearMap.le_opNorm ..

theorem of_iter_one (hr : UCAt k f x)
    (h : ∀ m : ℕ, m ≤ k → G.Dom (iteratedFDeriv ℝ m f x) s) :
    G.Sym k f x 1 s := by
  refine of_iter_iso (a := 1) hr ?_
  simpa only [one_pow, mul_one] using h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym

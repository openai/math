module

public import OAI.Geometry.Langlands.Belt.Affine
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module

/-!
# Preserving parametrized segments
-/

@[expose] public section

namespace OAI.Geometry.Langlands.Belt

open NumberTheory.Langlands

variable {E X : Type*}

def Tracks [AddCommGroup E] [Module ℝ E] (d : X → X → ℝ) (f : E → X) : Prop :=
  ∀ x y ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    d (f ((1-t) • x + t • y)) (f x) = t * d (f x) (f y) ∧
    d (f ((1-t) • x + t • y)) (f y) = (1-t) * d (f x) (f y)

theorem track_norm [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d : X → X → ℝ} {f : E → X} (a : ℝ)
    (h : ∀ x y, d (f x) (f y) = ‖x - y‖ * a) :
    Tracks d f := by
  intro x y t ht ht'
  rw [h,h,h,
    show (1-t) • x + t • y - x = t • (y-x) by module,
    show (1-t) • x + t • y - y = (1-t) • (x-y) by module,
    norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg (sub_nonneg.mpr ht'),
    norm_sub_rev y x]
  simp only [mul_assoc, and_self]

theorem track_line
    {d : X → X → ℝ} {f : ℝ → X} (a : ℝ)
    (h : ∀ x y, d (f x) (f y) = |x - y| * a) :
    Tracks d f :=
  track_norm a h

theorem Tracks.affine_map [AddCommGroup E] [Module ℝ E] {d : X → X → ℝ} {f : E → X}
    {Y : Type*} [MetricSpace Y] [CAT0 Y] (h : Tracks d f)
    (g : X → Y) (hg : ∀ u v, dist (g u) (g v) = d u v) :
    Affine (fun x ↦ g (f x)) := by
  intro x y t ht ht'
  obtain ⟨h₁, h₂⟩ := h x y ht ht'
  apply eq_interp ht ht'
  · rw [hg,hg,h₁]
  · rw [hg,hg,h₂]

theorem Tracks.affine [AddCommGroup E] [Module ℝ E] [MetricSpace X] [CAT0 X]
    {f : E → X} (h : Tracks dist f) :
    Affine f :=
  h.affine_map id (fun _ _ ↦ rfl)

end OAI.Geometry.Langlands.Belt

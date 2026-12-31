module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OAI.NumberTheory.Langlands.Bose.Basic

/-!
# Three-dimensional placement space for Paper VII
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Bose

open scoped RealInnerProductSpace

/-- Position and momentum space. Split as the connector axis and transverse temperature
plane. The latter has ordinary Euclidean structure; we identify it with `ℂ`. -/
abbrev Space := WithLp 2 (ℝ × ℂ)

def pt (x : ℝ) (z : ℂ) : Space := WithLp.toLp 2 (x, z)

@[simp] theorem pt_fst (x : ℝ) (z : ℂ) : (pt x z).fst = x := rfl
@[simp] theorem pt_snd (x : ℝ) (z : ℂ) : (pt x z).snd = z := rfl
@[simp] theorem pt_eta (p : Space) : pt p.fst p.snd = p := rfl

theorem inner_pt (x : ℝ) (z : ℂ) (y : ℝ) (w : ℂ) :
    ⟪pt x z, pt y w⟫ = x * y + ⟪z, w⟫ := by
  change ⟪x, y⟫ + ⟪z, w⟫ = _
  rw [Real.inner_apply]

end OAI.NumberTheory.Langlands.Bose

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model

/-!
# Projection, valuation and extension basics
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}

section
variable [SpectrumLaw M]

lemma grade_proj (a : Apt N) (C : Cell Plane) (hx : Grade x b) :
    Grade ((M.cuts w s a).proj C x) b :=
  hx.of_norm_le (SpectrumLaw.norm_proj_le ..)

lemma grade_proj_mono (hx : Grade ((M.cuts w s a).proj D x) b) (hc : C ≤ D) :
    Grade ((M.cuts w s a).proj C x) b := by
  have h := grade_proj a C hx
  rwa [CellCuts.proj_proj, inf_eq_left.mpr hc] at h

lemma smul_rel (r : Cp p) (h : M.rel x y) : M.rel (r • x) (r • y) := by
  rw [Algebra.smul_def,Algebra.smul_def]
  exact SpectrumLaw.rel_mul (SpectrumLaw.rel_scalar ..) h

lemma sub_rel (h : M.rel x y) (h' : M.rel x' y') : M.rel (x-x') (y-y') := by
  simpa [sub_eq_add_neg] using SpectrumLaw.rel_add h (smul_rel (-1) h')

variable [Span M]

lemma on_rel (h : M.rel x y) (hx : (M.cuts w s a).On C x) : (M.cuts w t a).On C y := by
  have k := SpectrumLaw.rel_proj a C h
  rw [hx.proj_eq] at k
  exact Span.unique k h

lemma grade_rel (h : M.rel x y) (hx : (M.cuts w s a).On C x)
    (hc : C.CompactVert) (hg : Grade x b) {b' : ℝ}
    (hle : ∀ z ∈ C, b' ≤ b - (t-s)*z.im) : Grade y b' := by
  rw [← (on_rel h hx).proj_eq]
  exact SpectrumLaw.secant h a hc hle (grade_proj _ _ hg)
end

variable [Law d] [Good M]

lemma grade_map (h : w ≤ v) (hx : Grade x b) : Grade (M.map h x) b :=
  hx.of_norm_le (Good.norm_map_le ..)

lemma grade_map_iff (h : d.Free w v) :
    Grade (M.map (BaseLaw.cost_le h) x) b ↔ Grade x b := by
  rw [Grade,Good.norm_map_free h]; rfl

lemma map_inj (h : d.Free w v)
    (he : M.map (BaseLaw.cost_le h) x = M.map (BaseLaw.cost_le h) x') : x = x' := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← Good.norm_map_free h,map_sub,he,sub_self,norm_zero]

lemma on_map (h : w ≤ v) (hx : (M.cuts w s a).On C x) :
    (M.cuts v s a).On C (M.map h x) := by
  rw [CellCuts.On,← Good.map_cuts,hx.proj_eq]

lemma on_map_iff (h : d.Free w v) :
    (M.cuts v s a).On C (M.map (BaseLaw.cost_le h) x) ↔ (M.cuts w s a).On C x := by
  refine ⟨fun hx => map_inj h ?_, on_map _⟩
  rw [Good.map_cuts,hx.proj_eq]

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

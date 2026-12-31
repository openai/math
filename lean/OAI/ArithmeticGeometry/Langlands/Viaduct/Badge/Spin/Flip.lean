module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law

/-!
# Transpose the array law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open Mosaic NumberTheory.Langlands.Grid MeasureTheory Function

namespace Spin

variable {r : Word → ℝ} {μ : Measure Pattern}

def flip (z : Pattern) : Pattern := fun i j => z j i
def swapRate (r : Word → ℝ) (p : Word) := r (p.paint Prod.swap)

lemma flip_sq (z : Pattern) : flip (flip z) = z := rfl

lemma measurable_flip : Measurable flip := by
  unfold flip
  fun_prop

lemma flip_read (i j : ℕ → ℕ) (s : Set Pattern) :
    flip ⁻¹' (Mosaic.read i j ⁻¹' s) = Mosaic.read j i ⁻¹' (flip ⁻¹' s) := rfl

lemma flip_word (p : Word) :
    flip ⁻¹' p.eval light = (p.paint Prod.swap).eval light := by
  rw [Expr.eval_paint, Expr.preimage]; rfl

lemma flip_blink (e : Edge) (b : Bool) : flip ⁻¹' blink e b = blink e.swap b := rfl

lemma swap_law (M : ArrayLaw r μ) : ArrayLaw (swapRate r) (μ.map flip) := by
  have := M.prob
  have rd (i j) := (continuous_read i j).measurable
  constructor
  · exact (Measure.isProbabilityMeasure_map_iff measurable_flip.aemeasurable).mpr inferInstance
  · intro p
    rw [map_measureReal_apply measurable_flip (word_clopen p).isOpen.measurableSet, flip_word]
    exact M.word _
  · intro i j hi hj
    refine ⟨rd i j, ?_⟩
    rw [Measure.map_map (rd i j) measurable_flip,
      show Mosaic.read i j ∘ flip = flip ∘ Mosaic.read j i from rfl,
      ← Measure.map_map measurable_flip (rd j i), (M.exchange j i hj hi).map_eq]

  · intro i j u v hi hj hu hv d d' s t hs ht
    rw [Measure.map_apply measurable_flip ((rd i j hs).inter (rd u v ht)),
      Set.preimage_inter, flip_read, flip_read,
      Measure.map_apply measurable_flip hs, Measure.map_apply measurable_flip ht]
    exact M.dissociation j i v u hj hi hv hu d' d _ _
      (measurable_flip hs) (measurable_flip ht)
  · intro e b ε he
    obtain ⟨p, h, a⟩ := M.recover e.swap b ε he
    refine ⟨p.paint Prod.swap, ?_, ?_⟩
    · rw [Expr.inks_paint, Finset.mem_image]
      rintro ⟨x, hx, rfl⟩
      exact h hx
    · rw [map_measureReal_apply measurable_flip
        ((word_clopen _).isOpen.measurableSet.symmDiff (blink_clopen e b).isOpen.measurableSet),
        Set.preimage_symmDiff, flip_blink, flip_word, Expr.paint_paint,
        show (@Prod.swap ℕ ℕ) ∘ Prod.swap = id from rfl, Expr.paint_id]
      exact a

end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

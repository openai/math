module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Dye
public import OAI.NumberTheory.Langlands.EN.Pixels
import OAI.NumberTheory.Langlands.EN.PixelMap.PixelsClosed

/-! # Coloring integrated states fiberwise -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN _root_.MeasureTheory Filter

variable {K : LabelKit} {G : Geo K} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Ω → Geo K} (E : PixelMap G μ H) (D : ∀ ω, Dye (H ω))

theorem Ladder.Square.ae {l} {x} (hx : Ladder.Square l x) :
    ∀ᵐ ω ∂μ, l.Square (fun n => E.image (x n) ω) := by
  unfold Ladder.Square
  apply ae_all_iff.mpr
  intro n
  filter_upwards [E.ae_push (l.join n) (x (n+1) ⊗ₑ x (n+1)),
    E.ae_tens (x (n+1)) (x (n+1))] with ω h k
  rw [← k, ← h, hx]

def Dye.ae : Dye G where
  clean x := ∀ᵐ ω ∂μ, (D ω).clean (E.image x ω)
  closed A := by exact (E.aeSubseqContinuous A).isClosed fun ω => (D ω).closed A
  clean_anchor A t := by
    unfold anchor
    filter_upwards [E.ae_warm (0 : State G A) t] with ω h
    rw [h, E.image_zero]
    exact (D ω).clean_anchor ..
  clean_push e x := by
    refine eventually_congr ?_
    filter_upwards [E.ae_push e x] with ω h
    rw [h, (D ω).clean_push]
  clean_tens {_ _ x y} hx hy := by
    filter_upwards [hx, hy, E.ae_tens x y] with ω hx hy h
    rw [h]
    exact (D ω).clean_tens hx hy
  clean_factor l m x y hx hy h := by
    rw [← eventually_and]
    filter_upwards [h, E.ae_tens (x 0) (y 0), hx.ae E, hy.ae E] with ω h he hx hy
    rw [he] at h
    exact without_expected_type (D ω).clean_factor l m _ _ hx hy h
  clean_interp l x y t hx hy a b := by
    filter_upwards [a, b, E.ae_interp (x 0) (y 0) t, hx.ae E, hy.ae E] with ω a b he hx hy
    rw [he]
    exact without_expected_type (D ω).clean_interp l _ _ t hx hy a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

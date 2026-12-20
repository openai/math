module

public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u

/-- Displacement convolution for any monotone, shift-compatible product
of normalized BT spaces satisfying the squared-distance identity
(i.e. the desired measure equality tested against `t ↦ t²`).
Proved in `ProductProof`. -/
class ProductDisplAPI : Prop where
  displ_prod {X Y Z : Type u} [BT X] [BT Y] [BT Z]
      (rX : rate X = 1) (rY : rate Y = 1)
      (f : X → Y → Z)
      (mono : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → f x y ≤ f x' y')
      (sx : ∀ x y t, f (shift x t) y = shift (f x y) t)
      (sy : ∀ x y t, f x (shift y t) = shift (f x y) t)
      (mixed : ∀ x x' y y', dist (f x y) (f x' y') ^ 2 =
        dist x x' ^ 2 + dist y y' ^ 2 + 2 * (len x' - len x) * (len y' - len y))
      (x x' y y') :
    displ (f x y) (f x' y') =
      ((displ x x').prod (displ y y')).map (fun p => p.1 + p.2)

export ProductDisplAPI (displ_prod)

end OAI.NumberTheory.HeckeWeil.AR

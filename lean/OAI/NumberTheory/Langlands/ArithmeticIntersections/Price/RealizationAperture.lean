module

public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Overlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-!
# Aperture formula (statement)

Interpretation of `price:ordinary`.

Work directly with intersections of specializations: the kernel of
`price:change` is this intersection modulo the specialization of the base,
by subquotient calculus.

* On every window long enough the length is explicit. On every window,
  the overlap is an upper bound for the excess.
* `bottom`: containment in depth D modulo base is expressed by projecting
  onto the suffix, where image lies in the base.
* `through`: inclusion on the indicated depth. Thus on any window,
  `price:change` kills the bottom piece to this depth by application to
  the prefix window. Includes the sharper lower-depth bound with no
  requirement of zero base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith} {F : GField} (A : Palette R F)
  (X : R.Bundle) (r w : ℝ) (P : Profile F.G → X.Cut)
  (v : FinPlace F)

/-- Specialized intersection of two slots. -/
def spCross (s t : ℝ) (f g : Profile F.G) :
    Sb (A.reduce v s t X.obj) :=
  A.sp v s t X (P f) ⊓ A.sp v s t X (P g)

/-- Exact aperture and bounds for the excess. -/
structure Aperture : Prop where
  upper (e : (A.place v).Eval) {f a b : Profile F.G} {s t : ℝ}
    (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) (hst : s ≤ t) :
    e.len (spCross A X P v s t (f + a) (f + b)).obj ≤
      (t - s) * (r * f.mass) + r * overlap v a b
  formula (e : (A.place v).Eval) {f a b : Profile F.G} {s t D : ℝ}
    (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w)
    (hD : DepthBound v a b D) (hst : s + D ≤ t) :
    e.len (spCross A X P v s t (f + a) (f + b)).obj =
      (t - s) * (r * f.mass) + r * overlap v a b
  bottom {f a b : Profile F.G} {s t D : ℝ}
    (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w)
    (hD : DepthBound v a b D) (hst : s + D ≤ t) :
    ((A.place v).slide s t (s + D) t X.obj).push (spCross A X P v s t (f + a) (f + b)) ≤
      A.sp v (s + D) t X (P f)
  through {f a b : Profile F.G} {s t : ℝ}
    (ha : (f + a).mass ≤ w) (hb : (f + b).mass ≤ w)
    (h : ThinOrbits v a) (ht : MatchedThrough v a b (t - s)) :
    A.sp v s t X (P (f + a)) ≤ A.sp v s t X (P (f + b))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

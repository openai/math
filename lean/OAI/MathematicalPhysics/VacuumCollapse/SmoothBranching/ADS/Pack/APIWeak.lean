module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIFieldDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APICrossOpt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics

/-!
# Weak matrix elements for two separated widths

Here *width* refers to cell-width parameters u,v. Separation refers to
the time centers q,q' of their charts; **no** requirement on ratio of
widths. Cf ADS qpack (two-width estimate).

Two versions:

* Keep the exact optical through field (`crossOpt`) of the second cell.
  Accuracy through one order in the **first** width.
* Expand both. Accuracy through one order in the larger width.

Stated paired (weak); even profiles; diagonal in the second ket-bra.
Separate *strong* estimates are needed as well in the packet calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

open ZoomCalc Wave

class WeakTheory [OptNorm] [SecNorm] [Through] : Prop where
  weak_optic [Zoom] {p U V : ℝ} (hp : 0 < p)
      {q q' u v : K} (ha : Across p q q')
      (hu : Narrow (10^26*p) U u) (hv : Narrow (10^26*p) V v)
      {x y x' : Rad} (hx : RadSmall p x) (hy : RadSmall p y) (hx' : RadSmall p x')
      (ex : rflip x = x) (ey : rflip y = y) (ex' : rflip x' = x') :
    Price (U + 0.9 * min U V)
      ((2*u*v) • B (inst q u x) (inst q' v y) (inst q u x') (inst q' v y) -
        kip2 x' (mADens (crossOpt q q' v y y) x +
          u • (mATime (crossTime (q-q') y y) x + mAImpact (crossImpact (q-q') y y) x)))

  weak_through [Zoom] {p U V : ℝ} (hp : 0 < p)
      {q q' u v : K} (ha : Across p q q')
      (hu : Narrow (10^26*p) U u) (hv : Narrow (10^26*p) V v)
      {x y x' : Rad} (hx : RadSmall p x) (hy : RadSmall p y) (hx' : RadSmall p x')
      (ex : rflip x = x) (ey : rflip y = y) (ex' : rflip x' = x') :
    Price (1.9 * min U V)
      ((2*u*v) • B (inst q u x) (inst q' v y) (inst q u x') (inst q' v y) -
        kip2 x' (mADens (crossVal (q-q') y y + v • crossAdj (q-q') y y) x +
          u • (mATime (crossTime (q-q') y y) x + mAImpact (crossImpact (q-q') y y) x)))

export WeakTheory (weak_optic weak_through)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

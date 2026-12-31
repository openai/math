module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Shard

/-!
# Core dispersion gain via incidence

A tensor lemma here will be applied to both the interactions and certain
other estimates (squared norms). Compare ADS Xflat.10 on dispersion gain.

We start with estimates without any gain, in terms of the square energy
of each independent profile. Thus when we have a decomposition into
pieces ("shards") as in `Issued`, we can sum on arbitrary rectangles
with this cost.

To obtain a gain:

* Significant interactions among shards must be supported where
  their corresponding lines/points meet. For arity three we further
  require a restriction on the possible interactions of three lines:
  two velocities must be close.
* At least one slot should satisfy the dispersion requirements in
  the decomposition.

Here "significant" merely means not superpolynomially small; we
will exploit support and incidence as opposed to aiming for additive
cancellation among the significant interactions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra RM Years Action MeasureTheory
open scoped Real Matrix

structure Add3 {α β : Type} [Add α] [Add β] (f : α → α → α → β) : Prop where
  one (x x' y z : α) : f (x + x') y z = f x y z + f x' y z
  two (x y y' z : α) : f x (y + y') z = f x y z + f x y' z
  three (x y z z' : α) : f x y (z + z') = f x y z + f x y z'

structure Add4 {α β : Type} [Add α] [Add β] (f : α → α → α → α → β) : Prop where
  one (x x' y z w : α) : f (x + x') y z w = f x y z w + f x' y z w
  two (x y y' z w : α) : f x (y + y') z w = f x y z w + f x y' z w
  three (x y z z' w : α) : f x y (z + z') w = f x y z w + f x y z' w
  four (x y z w w' : α) : f x y z (w + w') = f x y z w + f x y z w'

variable [Request] [Design] [Scene]

structure Scoped3 (C : Hy Cell) (p q r B : Hy ℝ) (f : Hy (Clip → Clip → Clip → ℂ)) : Prop where
  add : Ev (Add3 f)
  lower : 1 ≲[coarse] B
  bound (x y z : Hy Clip) :
    ‖f x y z‖ ≲[faint] B * fare C.R p x * fare C.R q y * fare C.R r z
  region {a b c : Hy Tag} {x y z : Hy Clip}
    (hx : Pin C p a x) (hy : Pin C q b y) (hz : Pin C r c z)
    (h : ¬ ‖f x y z‖ ≺[coarse] 1) :
    (∃ u : Hy (V 4), Follows a u ∧ Follows b u ∧ Follows c u) ∧
    (Line a → Line b → Line c → resonant a.v b.v c.v)

structure Scoped4 (C : Hy Cell) (p q r s B : Hy ℝ)
    (f : Hy (Clip → Clip → Clip → Clip → ℂ)) : Prop where
  add : Ev (Add4 f)
  lower : 1 ≲[coarse] B
  bound (x y z w : Hy Clip) :
    ‖f x y z w‖ ≲[faint] B * fare C.R p x * fare C.R q y * fare C.R r z * fare C.R s w
  region {a b c d : Hy Tag} {x y z w : Hy Clip}
    (hx : Pin C p a x) (hy : Pin C q b y) (hz : Pin C r c z) (hw : Pin C s d w)
    (h : ¬ ‖f x y z w‖ ≺[coarse] 1) :
    ∃ u : Hy (V 4), Follows a u ∧ Follows b u ∧ Follows c u ∧ Follows d u

class IncidenceAPI : Prop where
  gain_three
    {C : Hy Cell} {p q r B : Hy ℝ} {f : Hy (Clip → Clip → Clip → ℂ)}
    {x y z : Hy Clip} {gx gy gz : Prop}
    (hf : Scoped3 C p q r B f)
    (hx : Issued C p x gx) (hy : Issued C q y gy) (hz : Issued C r z gz)
    (hg : gx ∨ gy ∨ gz) :
    ‖f x y z‖ ≲[faint] B * N ^ (-100 * nullGain)
  gain_four
    {C : Hy Cell} {p q r s B : Hy ℝ} {f : Hy (Clip → Clip → Clip → Clip → ℂ)}
    {x y z w : Hy Clip} {gx gy gz gw : Prop}
    (hf : Scoped4 C p q r s B f)
    (hx : Issued C p x gx) (hy : Issued C q y gy) (hz : Issued C r z gz) (hw : Issued C s w gw)
    (hg : gx ∨ gy ∨ gz ∨ gw) :
    ‖f x y z w‖ ≲[faint] B * N ^ (-100 * nullGain)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

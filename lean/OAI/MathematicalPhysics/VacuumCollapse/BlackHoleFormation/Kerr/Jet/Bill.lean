module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops

/-!
# Tame prices

Pointwise bookkeeping for nonlinear estimates. We control fields and
their low derivatives at one price, charging an extra factor `T` for
high derivatives (`Bill`). For products, high derivatives can hit at most
one factor. At unit price, smooth maps are then also allowed, provided
`1 ≲ T`. Even if `T` is small we only require *one* factor in a product
to meet `T`; for the others `boost T = 1 + |T|` suffices.

For difference estimates we simultaneously control two fields and
their difference (`Quote`). The fields themselves can carry a further
little-o gain: this is useful e.g. to absorb quadratic error terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching

/-- Context for tame pointwise estimates. -/
structure Counter (z : Zone) (ι : Type*) where
  Z : ι → Jet z (V 4)
  x : ∀ [UIdx], z.Loc
  d : ℕ
  k : ℕ
  le : d ≤ k
  half : k ≤ 2 * d + 1

variable {z : Zone} {ι : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def boost (t : ℝ) := 1 + |t|

/-- Low derivatives through order `d` cost `r`; all derivatives through
order `k` cost `r*T` (with little-o gains on both if `b`). -/
structure Bill (c : Counter z ι) (T : Hy ℝ) (b : Bool) (f : Jet z E)
    (r : Hy ℝ) : Prop where
  lo : Cap c.Z c.x c.d b f r
  hi : Cap c.Z c.x c.k b f (r * T)

/-- Pair of bills, with difference controlled at relative scale `ε`. -/
structure Quote (c : Counter z ι) (ε T : Hy ℝ) (b : Bool) (f g : Jet z E)
    (r : Hy ℝ) : Prop where
  left : Bill c T b f r
  right : Bill c T b g r
  diff : Bill c T false (f - g) (ε * r)

namespace Counter

/-- No gap between low and high tier. -/
def flat (Z : ι → Jet z (V 4)) (x : ∀ [UIdx], z.Loc) (k : ℕ) : Counter z ι :=
  ⟨Z, x, k, k, le_rfl, by omega⟩

/-- Ask for an extra derivative, both low and high. -/
def succ (c : Counter z ι) : Counter z ι :=
  ⟨c.Z, c.x, c.d+1, c.k+1, Nat.succ_le_succ c.le, by have := c.half; omega⟩

end Counter
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

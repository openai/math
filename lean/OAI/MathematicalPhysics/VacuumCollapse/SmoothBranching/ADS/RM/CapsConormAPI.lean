module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsHomPW

/-!
# The conormal estimates

Following in particular ADS. Fields with all
wall-tangent derivatives in L², estimates to a fixed order, a two-channel
product estimate, and passage through operators.

Interface `[ConAPI]` (use that rather than its components). The basic
regularity predicate `Conorm` here uses a fixed finite alphabet of
self-adjoint generators, from vector fields with good spatial-degree
properties. See also Rough.Defs, Rough.API.

Highlights:

* `MotifOver.temp`, `.rough`, `.rough_order`, `.mom`, `.interp_temp`;
* `MotifOver.full_interior`;
* product rules for `mulY` composed with a smooth operator of order −1:
  L² boundedness, realization, action on `Conorm` and finite-order estimates,
  both directions;
* width transport for the product;
* `MotifOver.of_pw`, `momOp_coeff_pw`.

For example, in `MotifOver`, smallness in a floor norm gets propagated to
smallness (with interpolated costs) even for a few conormal derivatives,
to use e.g. for the channel with two such derivatives in the product estimate.

As elsewhere in this external calculus, alphabets and fibers are standard
(and usually finite), norms and estimates on Fourier coefficients before
nonstandard extension are internal, and estimates to all orders refer to
all standard orders only. In particular, `MotifOver k b A x` has qualitative
regularity `Conorm` to all orders but cost `A` through `k` only.
Costs are as in Rough.API; `A` may be signed (absolute values for comparisons).
When using `charge` with `MotifOver`, it helps to know k from the goal,
but costs may be inferred as usual. Example:

```
variable [ConAPI] [RoughAPI] [HPeriod] {b : Budget} {A B C : Hy ℝ} {k : ℕ}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {i : I}
  {X : Hy (COp J K)} {x : Hy (CField J)} {y : Hy (CField I)}

-- Chaining works too.
example (hy : MotifOver (k + 3) b A y) (hX : Smooth b B (-1) X)
    (hx : MotifOver (k + 1) b C x) (w : Omega) :
    MotifOver k b (A * B * C) (omegaOp w (mulY i y (X x))) := by
  charge [hy, hX, hx]
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Charge

open Ultra Micro
open scoped Topology ContDiff

/-! ## Motifs: basics -/

namespace MotifOver
variable [HPeriod] {I : Type} {k j : ℕ} {b b' : Budget} {A B : Hy ℝ}
  {x y : Hy (CField I)}

theorem mono (hx : MotifOver k b A x) (h : A ≲[b] B) :
    MotifOver k b B x :=
  ⟨hx.conorm, fun l hl => (hx.bound l hl).trans h⟩

theorem mono_budget (hx : MotifOver k b A x) (h : b ≤ b') :
    MotifOver k b' A x :=
  ⟨hx.conorm, fun l hl => (hx.bound l hl).mono h⟩

theorem lower (hx : MotifOver k b A x) (h : j ≤ k) : MotifOver j b A x :=
  ⟨hx.conorm, fun l hl => hx.bound l (hl.trans h)⟩

@[charge_adjust] theorem adjust (hx : MotifOver k b A x) (h : A ≲[b] B) (hj : j ≤ k) :
    MotifOver j b B x :=
  (hx.lower hj).mono h

theorem congr (hx : MotifOver k b A x) (h : Ev (x = y)) : MotifOver k b A y := by
  refine ⟨?_, fun l hl => (hx.bound l hl).congr (h.mono fun e => congrArg _ e)⟩
  intro l
  filter_upwards [hx.conorm l, h] with i hf he
  rwa [← he]

theorem ball (hx : MotifOver k b A x) : OBall b 1 x A := by
  simpa only [List.map_nil, wordsOp_nil, MatOp.one_ap] using hx.bound [] (by simp)

theorem zero_iff : MotifOver 0 b A x ↔ Conorm x ∧ OBall b 1 x A := by
  constructor
  · exact fun hx => ⟨hx.conorm, hx.ball⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    intro l hl
    cases l
    · simpa only [List.map_nil, wordsOp_nil, MatOp.one_ap]
    · simp at hl

variable [Fintype I] [RoughCore.OmegaCore]

@[charge_rule] theorem zero : MotifOver (I := I) k b A 0 :=
  ⟨.zero, fun l _ => by simp only [map_zero]; exact RBall.zero⟩

@[charge_rule] theorem add (hx : MotifOver k b A x) (hy : MotifOver k b A y) :
    MotifOver k b A (x + y) :=
  ⟨hx.conorm.add hy.conorm, fun l hl => by
    simp only [map_add]
    exact (hx.bound l hl).add (hy.bound l hl)⟩

@[charge_rule] theorem neg (hx : MotifOver k b A x) : MotifOver k b A (-x) :=
  ⟨hx.conorm.neg, fun l hl => by simp only [map_neg]; exact (hx.bound l hl).neg⟩

@[charge_rule] theorem sub (hx : MotifOver k b A x) (hy : MotifOver k b A y) :
    MotifOver k b A (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

@[charge_rule] theorem smul (hx : MotifOver k b A x) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) :
    MotifOver k b (B * A) (c • x) :=
  ⟨hx.conorm.smul _, fun l hl => by simp only [map_smul]; exact (hx.bound l hl).smul hc⟩

@[charge_rule] theorem rsmul (hx : MotifOver k b A x) {c : Hy ℝ} (hc : c ≲[b] B) :
    MotifOver k b (B * A) (c • x) :=
  ⟨hx.conorm.rsmul _, fun l hl => by
    simp only [LinearMap.map_smul_of_tower]
    exact (hx.bound l hl).rsmul hc⟩

@[charge_rule] theorem sum {D : Type*} {s : Finset D} {u : Hy (D → CField I)}
    (h : ∀ i ∈ s, MotifOver k b A (u i)) :
    MotifOver k b A (∑ i ∈ s, u i) := by
  refine ⟨?_, fun l hl => ?_⟩
  · exact Conorm.sum (fun i hi => (h i hi).conorm)
  · simp only [map_sum]
    exact RBall.sum (fun i hi => (h i hi).bound l hl)
end MotifOver

class ConCore.Estimates : Prop where
  exists_motif [HPeriod] {I : Type} [Fintype I] {x : Hy (CField I)} (hx : Conorm x) (k : ℕ)
    (b : Budget) :
      ∃ A : Hy ℝ, MotifOver k b A x

  /-- Switch to the base budget with a loss. -/
  tighten [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver k b A x) :
      ∃ B : Hy ℝ, B ≲[b] A ∧ MotifOver k .base B x

  temp [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver k b A x) :
      OBall b (temp k) x A
  of_full [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : Conorm x) (h : OBall b (full k) x A) :
      MotifOver k b A x

  omega [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver (k + 1) b A x) (a : Omega) :
      MotifOver k b A (omegaOp a x)

namespace Conorm
export ConCore.Estimates (exists_motif)
end Conorm

namespace MotifOver
export ConCore.Estimates (tighten temp of_full omega)
end MotifOver

attribute [charge_rule] ConCore.Estimates.omega

class ConCore.Interpolation : Prop where
  interp [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A B : Hy ℝ} {x : Hy (CField I)}
    {j : ℕ} (hx : MotifOver k b A x) (hx' : OBall b 1 x B) (hj : j ≤ k) :
      MotifOver j b (|A| ^ ((j:ℝ)/k) * |B| ^ (1 - (j:ℝ)/k)) x
  interp_temp [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A B : Hy ℝ} {x : Hy (CField I)}
    {j : ℕ} (hx : MotifOver k b A x) {s : ℝ} (hs : 0 ≤ s) (hx' : OBall b (temp (-s)) x B)
    (hj : j ≤ k) :
      MotifOver j b (|A| ^ ((j+s)/(k+s)) * |B| ^ (1 - (j+s)/(k+s))) x
  interp_little [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    {j : ℕ} (hx : MotifOver k b A x) (hx' : RBall b.Little 1 x A) (hj : j < k) :
      ∃ B : Hy ℝ, B ≺₀[b] A ∧ MotifOver j b B x
  interp_little_temp [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ}
    {x : Hy (CField I)} {j : ℕ} (hx : MotifOver k b A x) {s : ℝ} (hs : 0 ≤ s)
    (hx' : RBall b.Little (temp (-s)) x A) (hj : j < k) :
      ∃ B : Hy ℝ, B ≺₀[b] A ∧ MotifOver j b B x

namespace MotifOver
export ConCore.Interpolation (interp interp_temp interp_little interp_little_temp)
end MotifOver

/-! ## Motifs: transport and interior -/

class ConCore.Transport : Prop where
  rough [HPeriod] {I J : Type} [Fintype I] [Fintype J] {k : ℕ} {b : Budget} {A B : Hy ℝ}
    {x : Hy (CField I)} {X : Hy (COp I J)} (hx : MotifOver k b A x) (hX : Rough b B 0 .T .T X) :
      MotifOver k b (B * A) (X x)
  rough₁ [HPeriod] {I J : Type} [Fintype I] [Fintype J] {k : ℕ} {b : Budget} {A : Hy ℝ}
    {x : Hy (CField I)} {X : Hy (COp I J)} (hx : MotifOver k b A x) (hX : Rough b 1 0 .T .T X) :
      MotifOver k b A (X x)
  rough_order [HPeriod] {I J : Type} [Fintype I] [Fintype J] {k : ℕ} {b : Budget} {A B : Hy ℝ}
    {x : Hy (CField I)} {X : Hy (COp I J)} {m : ℝ} {n : ℕ} (hx : MotifOver (k + n) b A x)
    (hX : Rough b B m .T .T X) (hm : m ≤ n) :
      MotifOver k b (B * A) (X x)

  mom [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A B : Hy ℝ} {x : Hy (CField I)}
    {v : Hy (ESU → V 4)} (hx : MotifOver (k + 1) b A x) (hv : Coeff b B v) (ht : Ev (IsTangent v)) :
      MotifOver k b (B * A) (momOp v x)
  diff [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A B : Hy ℝ} {x : Hy (CField I)}
    {v : Hy (ESU → V 4)} (hx : MotifOver (k + 1) b A x) (hv : Coeff b B v) (ht : Ev (IsTangent v)) :
      MotifOver k b (B * A) (diffOp v x)

  bar [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver k b A x) :
      MotifOver k b A (barOp x)
  cbar [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)} [Swap I]
    (hx : MotifOver k b A x) :
      MotifOver k b A (cbar x)
  mirror [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver k b A x) :
      MotifOver k b A (mirrorOp x)
  opposite [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver k b A x) :
      MotifOver k b A (oppositeOp x)

namespace MotifOver
export ConCore.Transport (rough rough₁ rough_order mom diff bar cbar mirror opposite)
end MotifOver

attribute [charge_rule] ConCore.Transport.mom ConCore.Transport.diff ConCore.Transport.bar
  ConCore.Transport.cbar ConCore.Transport.mirror ConCore.Transport.opposite

-- Fallback rule for applying an operator to a motif:
-- look for a proof of roughness with both lanes T and order zero.

attribute [charge_rule low] ConCore.Transport.rough

class ConCore.Interior : Prop where
  full_wall_pow [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver k b A x) :
      OBall b (full k) ((wallOp ^ k) x) A

  /-- Pass to full Sobolev regularity away from the wall. -/
  full_interior [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A B : Hy ℝ}
    {x : Hy (CField I)} {a : Hy (ESU → ℂ)} (hx : MotifOver k b A x) (ha : Coeff b B a)
    (hs : Ev (∀ p, ESU.z p = 0 → ∀ᶠ q in 𝓝 p, a q = 0)) :
      OBall b (full k) (scalarOp a x) (B * A)

  interior [HPeriod] {I : Type} [Fintype I] {b : Budget} {B : Hy ℝ} {x : Hy (CField I)}
    {a : Hy (ESU → ℂ)} (hx : Conorm x) (ha : Coeff b B a)
    (hs : Ev (∀ p, ESU.z p = 0 → ∀ᶠ q in 𝓝 p, a q = 0)) :
      Full (scalarOp a x)

namespace MotifOver
export ConCore.Interior (full_wall_pow full_interior)
end MotifOver

namespace Conorm
export ConCore.Interior (interior)
end Conorm

/-! ## Multiplier formed from a conormal field

The crucial product is a conormal field times (roughly) a conormal
field with one extra full derivative. This only requires two conormal
derivatives on the first input for an L² estimate of the output.
At the wall, this is akin to putting two tangential derivatives on
the first input to take an essential supremum in the three tangential
variables, and one normal derivative on the second input for the
normal variable.

Typically, compose `mulY` on the right with an operator smooth
of order −1. This combination maps L² to L², satisfies
`Ready Conorm Conorm`, and has good motif and width bounds
in both directions. This is useful for estimating forms, even
with symmetry or with a distinguished slot to be estimated as a
test.
-/

class ConCore.Embedding : Prop where
  /-- Putting an additional derivative on the input gives supremum
  control. For example, this applies after smoothing by one order
  on a motif with two derivatives. -/
  cont_sup [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (hx : MotifOver 2 b A x) (hd : ∀ i, MotifOver 2 b A (frameOp i x)) :
      Ev (Continuous (toFn x)) ∧ ∀ p : Hy ESU, ‖toFn x p‖ ≲[b] A

namespace MotifOver
export ConCore.Embedding (cont_sup)
end MotifOver

class ConCore.Product : Prop where
  omb_mulY [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ}
    {y : Hy (CField I)} (hy : MotifOver 2 b A y) (i : I) :
      OMB b (full 1) 1 (mulY (J := J) i y) A
  mmaps_mulY [HPeriod] {I J : Type} [Fintype I] [Fintype J] {y : Hy (CField I)} (hy : Conorm y)
    (i : I) :
      Ev (MMaps (full 1) 1 (mulY (J := J) i y))
  mulY_rep [HPeriod] {I J : Type} [Fintype I] [Fintype J] {y : Hy (CField I)} {z : Hy (CField J)}
    (hy : Conorm y) (i : I) (hz : Ev (Fits (full 1) z)) :
      Ev (CRep (mulY i y z) (fun p => toFn y p i • toFn z p))

namespace MotifOver
export ConCore.Product (omb_mulY)
end MotifOver

namespace Conorm
export ConCore.Product (mmaps_mulY mulY_rep)
end Conorm

class ConCore.ProductAction : Prop where
  ready_mulY [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {B : Hy ℝ}
    {y : Hy (CField I)} {Z : Hy (COp J K)} (hy : Conorm y) (i : I) (hZ : Smooth b B (-1) Z) :
      Ready Conorm Conorm (mulY i y ⊚ Z)

  mulY_mul_ap [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {B : Hy ℝ}
    {y : Hy (CField I)} {Z : Hy (COp J K)} {z : Hy (CField J)} (hy : Conorm y) (i : I)
    (hZ : Smooth b B (-1) Z) (hz : Ev (Fits 1 z)) :
      Ev ((mulY i y ⊚ Z) z = mulY i y (Z z))

  omb_mulY_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget}
    {A B : Hy ℝ} {y : Hy (CField I)} {Z : Hy (COp J K)} (hy : MotifOver 2 b A y) (i : I)
    (hZ : Smooth b B (-1) Z) :
      OMB b 1 1 (mulY i y ⊚ Z) (A * B)

  mulY_ap [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {k : ℕ} {b : Budget}
    {A B C : Hy ℝ} {y : Hy (CField I)} {Z : Hy (COp J K)} {z : Hy (CField J)}
    (hy : MotifOver (k + 2) b A y) (i : I) (hZ : Smooth b B (-1) Z) (hz : MotifOver k b C z) :
      MotifOver k b (A * B * C) (mulY i y (Z z))

  mulY_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {k : ℕ} {b : Budget}
    {A B C : Hy ℝ} {y : Hy (CField I)} {Z : Hy (COp J K)} {z : Hy (CField J)}
    (hy : MotifOver (k + 2) b A y) (i : I) (hZ : Smooth b B (-1) Z) (hz : MotifOver k b C z) :
      MotifOver k b (A * B * C) ((mulY i y ⊚ Z) z)

  dag_mulY_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {k : ℕ} {b : Budget}
    {A B C : Hy ℝ} {y : Hy (CField I)} {Z : Hy (COp J K)} {z : Hy (CField K)}
    (hy : MotifOver (k + 2) b A y) (i : I) (hZ : Smooth b B (-1) Z) (hz : MotifOver k b C z) :
      MotifOver k b (A * B * C) ((mulY i y ⊚ Z)† z)

namespace Conorm
export ConCore.ProductAction (ready_mulY mulY_mul_ap)
end Conorm

namespace MotifOver
export ConCore.ProductAction (omb_mulY_mul mulY_ap mulY_mul dag_mulY_mul)
end MotifOver

attribute [charge_rule] ConCore.ProductAction.ready_mulY ConCore.ProductAction.mulY_ap
  ConCore.ProductAction.mulY_mul ConCore.ProductAction.dag_mulY_mul

/-! ## Width transport

`Width` controls words to all orders, not just through some k.
Here the generators are momenta of smooth wall-tangent vector fields
with scalar factors.

For the product estimate, these are to include all the fixed momenta
scaled down by 1/p (a common width scale for the conormal estimates).
Accordingly p² occurs due to the use of two extra conormal derivatives.
-/

section
variable {α : Type}

/-- Scaled generators. -/
def chainFam {I : Type} [Period] (s : α → ℂ) (v : α → ESU → V 4) (a : α) : COp I I :=
  s a • momOp (v a)

variable [HPeriod]

structure ChainValid (b : Budget) (s : Hy (α → ℂ)) (v : Hy (α → ESU → V 4)) : Prop where
  scalar (a : α) : ‖s a‖ ≲[b] 1
  coeff (a : α) : Coeff b 1 (v a)
  tangent (a : α) : Ev (IsTangent (v a))

def ChainCovers (I : Type) (s : Hy (α → ℂ)) (v : Hy (α → ESU → V 4)) (p : Hy ℝ) : Prop :=
  ∀ w : Omega, ∃ a, Ev (chainFam (I := I) s v a = (p : ℂ)⁻¹ • omegaOp w)

end

class ConCore.WidthAction : Prop where
  rough [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ} {x : Hy (CField I)}
    {X : Hy (COp I J)} {α : Type} {s : Hy (α → ℂ)} {v : Hy (α → ESU → V 4)}
    (hx : Width b A (chainFam s v) x) (cx : Conorm x) (hX : Rough b B 0 .T .T X)
    (h : ChainValid b s v) :
      Width b (B * A) (chainFam s v) (X x)

  mulY_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A B C : Hy ℝ}
    {y : Hy (CField I)} {Z : Hy (COp J K)} {z : Hy (CField J)} {α : Type} {s : Hy (α → ℂ)}
    {v : Hy (α → ESU → V 4)} (hy : Width b A (chainFam s v) y) (cy : Conorm y) (i : I)
    (hZ : Smooth b B (-1) Z) (hz : Width b C (chainFam s v) z) (cz : Conorm z)
    (h : ChainValid b s v) {p : Hy ℝ} (hp : 1 ≲[b] p) (hw : ChainCovers I s v p) :
      Width b (A * B * C * p^2) (chainFam s v) ((mulY i y ⊚ Z) z)

  dag_mulY_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget}
    {A B C : Hy ℝ} {y : Hy (CField I)} {Z : Hy (COp J K)} {z : Hy (CField K)} {α : Type}
    {s : Hy (α → ℂ)} {v : Hy (α → ESU → V 4)} (hy : Width b A (chainFam s v) y) (cy : Conorm y)
    (i : I) (hZ : Smooth b B (-1) Z) (hz : Width b C (chainFam s v) z) (cz : Conorm z)
    (h : ChainValid b s v) {p : Hy ℝ} (hp : 1 ≲[b] p) (hw : ChainCovers I s v p) :
      Width b (A * B * C * p^2) (chainFam s v) ((mulY i y ⊚ Z)† z)

namespace Width
export ConCore.WidthAction (rough mulY_mul dag_mulY_mul)
end Width

/-! ## Piecewise smooth fields -/

class ConCore.Piecewise : Prop where
  momOp_coeff_pw [Period] {I : Type} [Fintype I] {v : ESU → V 4} (hv : Per v) (hs : Cm ESU ∞ v)
    (ht : IsTangent v) {f : ESU → Arr I} (hf : PW Set.univ f) (hp : Per f) :
      momOp v (coeff f) = coeff (vfMom v f)

  diffOp_coeff_pw [Period] {I : Type} [Fintype I] {v : ESU → V 4} (hv : Per v) (hs : Cm ESU ∞ v)
    (ht : IsTangent v) {f : ESU → Arr I} (hf : PW Set.univ f) (hp : Per f) :
      diffOp v (coeff f) = coeff (vfDer v f)

  /-- Piecewise periodic smooth gives conormal regularity,
  quantitatively through any finite order. -/
  ball_conorm_pw (I : Type) [Fintype I] (k : ℕ) :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ [Period] {f : ESU → Arr I}, PW Set.univ f → Per f →
        ∀ (l : List Omega), l.length ≤ k →
        Ball 1 (wordsOp (l.map omegaOp) (coeff f)) (C * dNorm k cylVol f)

  ball_temp_pw (I : Type) [Fintype I] (k : ℕ) :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ [Period] {f : ESU → Arr I}, PW Set.univ f → Per f →
        Ball (temp k) (coeff f) (C * dNorm k cylVol f)

  conorm_pw [HPeriod] {I : Type} [Fintype I] {f : Hy (ESU → Arr I)} (hf : Ev (PW Set.univ f))
    (hp : Ev (Per f)) :
      Conorm (coeff f)

  of_pw [HPeriod] {I : Type} [Fintype I] {k : ℕ} {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Arr I)}
    (hf : Ev (PW Set.univ f)) (hp : Ev (Per f)) (h : dNorm k cylVol f ≲[b] A) :
      MotifOver k b A (coeff f)

export ConCore.Piecewise (momOp_coeff_pw diffOp_coeff_pw ball_conorm_pw ball_temp_pw conorm_pw)

namespace MotifOver
export ConCore.Piecewise (of_pw)
end MotifOver

/-! ## Contract -/

class ConAPI : Prop where
  estimates : ConCore.Estimates
  interpolation : ConCore.Interpolation
  transport : ConCore.Transport
  interior : ConCore.Interior
  embedding : ConCore.Embedding
  product : ConCore.Product
  productAction : ConCore.ProductAction
  widthAction : ConCore.WidthAction
  piecewise : ConCore.Piecewise

attribute [instance] ConAPI.estimates ConAPI.interpolation ConAPI.transport ConAPI.interior
  ConAPI.embedding ConAPI.product ConAPI.productAction ConAPI.widthAction ConAPI.piecewise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

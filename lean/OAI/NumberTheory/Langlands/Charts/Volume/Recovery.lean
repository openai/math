module

public import OAI.NumberTheory.Langlands.PolarBasic
public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# PP volume recovery interface for separation

This API records the additional information needed in separation on top
of LMS chart recovery. See Recovery: tensor valuation,
where we must here compare projected prices across sheets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Charts.Volume

variable {C : Ac} [Tensor C] [Rows C]

/-- Row arrow carries the point into the other one — shear criterion. -/
def Carries (S : LMS C) {A B} (h : Row.Same A B) (x : S A)
    (f : Mor A.obj B.obj) (y : S B) : Prop :=
  S.act (.shear h f) (S.sum h x y) = S.sum h x y

/-- The effect of projecting (characterized intrinsically). -/
def Pushed (S : LMS C) {A B : Row C} (p : A.Proj B)
    (x : S A) (y : S B) : Prop :=
  Carries S p.same x p.hom y ∧ ∀ z, Carries S p.same x p.hom z → y ≤ z

variable {H : Charts C}

/-- Auxiliary projection-value estimate, for a fixed catalyst.

`val` in total units. `close` in total units: difference is at most a catalyst
constant times the smaller output rank. -/
structure Adviser (V : H.Volume) where
  val {A B} : H A → A.Proj B → ℝ
  submod {A} (x : H A) : Row.Proj.Submodular (val x)
  mul_left {A B D} (x : H A) (y : H B) (p : A.Proj D) :
    val (H.mul x y) (p.mul (.refl _)) =
      B.dim * val x p + D.dim * V.val y (.refl _)
  mul_right {A B D} (x : H A) (y : H B) (p : B.Proj D) :
    val (H.mul x y) ((.refl (A := A) : A.Proj A).mul p) =
      D.dim * V.val x (.refl _) + A.dim * val y p
  close : ∃ c : ℝ, ∀ {A} (x : H A) (p : A.Fork),
    V.val x p.proj - val x p.proj ≤ c * min p.L.dim p.R.dim

/-- Recovery for bounded chart volumes. No degree or opposite chart here.

The last two value bounds (on push along `p`) record raw upper and approximating
auxiliary prices as needed for polarizing to an exact answer. -/
structure Realization (V : H.Volume) where
  S : LMS C
  point {A} : H A → S A
  origin (A) : point (H.origin A) = 0
  shift {A} (x : H A) (t : ℝ) : point (H.shift x t) = BT.shift (point x) t
  act {A B} (x : H A) (e : A.Iso B) : point (H.act e x) = S.act e (point x)
  sum {A B} (h : A.Same B) (x : H A) (y : H B) :
    point (H.sum h x y) = S.sum h (point x) (point y)
  mul {A B} (x : H A) (y : H B) :
    point (H.mul x y) = S.mul (point x) (point y)
  witness {A B} (h : A.Same B) {x : H A} {y : H B} {f} :
    V.W x f y → Carries S h (point x) f (point y)
  value {A} (x : H A) :
    rk (point x) = V.v x (.refl _)
  upper {A} (x : H A) (p : A.Fork) {y} :
    Pushed S p.proj (point x) y → p.L.dim * rk y ≤ V.val x p.proj
  approximate {A} (x : H A) (p : A.Fork) {y} :
    Pushed S p.proj (point x) y →
    ∀ ε : ℝ, 0 < ε → ∃ a : V.Adviser, a.val x p.proj ≤ p.L.dim * rk y + ε
  /-- If an isomorphism interchanges the charts, large directed gap at dyadic powers
  implies large actual distance here. -/
  cube {A} (x y : H A) (e : A.Iso A) :
    V.W.Iso x e y → V.W.Iso y e x →
    ∀ c : ℝ,
    (∃ᶠ k : ℕ in Filter.atTop,
      c * Real.sqrt (2 ^ k) ≤ V.gap (H.sq x k) (H.sq y k)) →
    c ≤ dist (point x) (point y)

/-- Interface conclusion as proposition. -/
def HasRealization : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] [Rows C] {H : Charts C} (V : H.Volume),
    V.W.Bounded → Nonempty V.Realization

end Charts.Volume

end OAI.NumberTheory.Langlands

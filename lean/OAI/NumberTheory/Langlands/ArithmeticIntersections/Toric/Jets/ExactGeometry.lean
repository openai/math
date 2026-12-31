module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Geometry

/-!
# Additional details for the packet theorem

* Independence and product rules on a quotient by the subbox use
  joins with that subbox, before or after specialization. We give
  specialization compatibility of these joins/intersections. Thus it
  makes no difference how the reduced join/rectangle on the quotient
  is formed; see also `Harmony`.
* Triangles using an open inequality, with compatibility for specialization.
* Rectangles are rational (so their degree is finite), also when there
  are zero or negative depths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
open scoped Ac

variable {B : Base} {L : ℝ} (J : Jets B L)
section
variable {a : Shape} {I : Box L} {w : ℝ}

def Part (A : (J.S a I w).Cut) : Prop :=
  A = ⊥ ∨ (∃ K ≤ I, A = J.part a I w K)

structure JointRule {F : LField} (v : FinPlace F) (x y : ℝ)
    (A : (J.S a I w).Cut) : Prop where
  interpolation (i) (s : Finset Site) (d : Site → ℝ) :
    (∀ P ∈ s, P.Over F) →
    (s : Set Site).Pairwise (fun P Q => Site.dist v P Q = 1) →
    (∑ P ∈ s, a.frac i (d P)) ≤ 1 →
    J.sp v x y (A ⊔ s.sup (fun P => J.pkt a I w i P (d P))) =
      J.sp v x y A ⊔ s.sup (fun P => J.sp v x y (J.pkt a I w i P (d P)))
  intersections (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    (∀ i ∈ s, (P i).Over F) →
    J.sp v x y (A ⊔ J.rect a I w s P d) =
      s.inf fun i => J.sp v x y A ⊔ J.sp v x y (J.pkt a I w i (P i) (d i))
  restrict (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    (∀ i ∈ s, (P i).Over F) →
    J.sp v x y (A ⊓ J.rect a I w s P d) =
      J.sp v x y A ⊓ J.sp v x y (J.rect a I w s P d)
  quotient (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    (∀ i ∈ s, (P i).Over F) →
    J.sp v x y (A ⊔ J.rect a I w s P d) =
      J.sp v x y A ⊔ J.sp v x y (J.rect a I w s P d)

end

variable [B.Valid]

structure OpenRule : Prop where
  triangle (a I w i P t) {k} :
    0 < k →
    J.triangle a I w i P k t =
      ⨆ h ∈ Set.Ioc 0 I.age, ⨆ d, ⨆ (_ : h + k * d < t),
        J.age a I w h ⊓ J.pkt a I w i P d
  sp_triangle {F : LField} (v : FinPlace F) {x y} (a I w i P t) {k} :
    5 ≤ v.p.val → x ≤ y → P.Over F → 0 < k →
    J.sp v x y (J.triangle a I w i P k t) =
      ⨆ h ∈ Set.Ioc 0 I.age, ⨆ d, ⨆ (_ : h + k * d < t),
        J.sp v x y (J.age a I w h) ⊓ J.sp v x y (J.pkt a I w i P d)

structure Exactness : Prop extends J.OpenRule where
  rational (a I w s P d) : (J.S a I w).Rational (J.rect a I w s P d)
  intersections {a I w} (A : (J.S a I w).Cut) (s P d) :
    J.Part A →
    A ⊔ J.rect a I w s P d = s.inf (fun i => A ⊔ J.pkt a I w i (P i) (d i))
  sp_joint {F : LField} (v : FinPlace F) {x y a I w} (A : (J.S a I w).Cut) :
    5 ≤ v.p.val → x ≤ y → J.Part A → J.JointRule v x y A

/-- Derived laws. -/
structure ExactGeometry : Prop extends Geometry where
  exactness {B : Base} [B.Valid] {L} (J : Jets B L) : J.Laws → J.Exactness

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets

module

public import OAI.NumberTheory.EffectiveVojta.Transfer.JetInterpretation
public import OAI.NumberTheory.EffectiveVojta.Transfer.FinitePlaceCost

/-!
# Menus over the small field

A system of charts in external finite dimensions and their directional derivatives.
We will bound the mean gain for such a menu under various conditions.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

/-- A family of charts in `I` coordinates with nondegenerate dlog Jacobian
for common directions over the field of small elements. The charts lie at the
given height scale; one of them generates the others over the small field. -/
structure Menu (h : Unlimited H) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation (small h) M.Q M.Q
  y : A → I → M.Q
  j : A → M.Q
  base : A
  jacobian (a) : jac D (y a) = j a
  j_ne (a) : j a ≠ 0
  generates (a i) : y a i ∈ IntermediateField.adjoin (small h) (Set.range (y base))
  modest (a i) : y a i ∈ M.modestField .rat h

namespace Menu

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

def Integral : Prop := ∀ a i, Whole (P.y a i)

theorem jac_ne (a) : jac P.D (P.y a) ≠ 0 := by rw [P.jacobian]; exact P.j_ne _

theorem y_ne (a i) : P.y a i ≠ 0 := ne_of_jac (P.jac_ne a) i

end Menu

/-- Mean gain bound with full charge. Stated in the form that for any cost `g`
dominated pointwise by gains, its mean is bounded above by little-o of the scale. -/
def FullBound (h : Unlimited H) (integral : Prop) : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : Menu h I A),
    (integral → P.Integral) →
  ∀ (g : M.Cost .rat),
    (∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - full (P.y a) v) →
    Minor H (M.mean g)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Basic.Complex.Basic
import OAI.Geometry.ExoticSphere.Incidence

/-!
Fricke relations between three families of trace coefficients specify the positive-mode vanishing
condition at matched caps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Sweep
open OAI.Algebra.BigradedComplex

open Incidence

abbrev Handle := Fin 3

inductive Loop where | a | b | d

abbrev BoundaryLoop := Handle × Loop

def matchingIndex : BoundaryLoop → Match
| (i,.a) => ![0,6,8] i
| (i,.b) => ![4,9,2] i
| (i,.d) => ![3,5,10] i

def capIndex (t : BoundaryLoop) : Cap := matchCap (matchingIndex t)

def representative : Cap → BoundaryLoop := ![(0, .a), (0, .b), (1, .a), (1, .b)]

@[simp] lemma capIndex_representative : ∀ z, capIndex (representative z) = z := by decide

inductive TraceVariable where
| squaredTrace (l : Loop)
| a | b | c | d | p | q | pinv | qinv

abbrev CoefficientIndex := Handle × TraceVariable × ℤ

def tau : BoundaryLoop → ℤ → CoefficientIndex := fun (r, l) i => (r, .squaredTrace l, i)

abbrev PolynomialRing := MvPolynomial CoefficientIndex ℂ

section
open MvPolynomial

def PositiveIdeal : Ideal PolynomialRing := Ideal.span
  (X '' {g : CoefficientIndex | 0 < g.2.2})

def HasWeight (p : PolynomialRing) (n : ℤ) : Prop :=
  ∀ m ∈ p.support, ∑ g ∈ m.support, (m g : ℤ) * g.2.2 = n

def leader : PolynomialRing :=
  ∏ r : Handle, X (r, TraceVariable.a, (0 : ℤ)) * X (r, TraceVariable.b, (0 : ℤ))

/-- Joint handle page denominator (degree zero). -/
def Denominator (p : PolynomialRing) : Prop := HasWeight p 0 ∧
  ∃ (q : MvPolynomial BoundaryLoop ℂ) (n : ℕ),
    rename capIndex q ≠ 0 ∧
    p - rename (fun t => tau t 0) q * leader ^ n ∈ PositiveIdeal

end

variable {R : Type} [Ring R]

def mon (a : R) (i : ℤ) : R := if i = 0 then a else 0

def conv (f g : ℤ → R) (i : ℤ) := ∑ᶠ j, f j * g (i-j)

local infixr:70 " ⊛ " => conv

open TraceVariable

structure FrickeRelations (t : TraceVariable → ℤ → R) : Prop where
  boundedAbove : ∃ n, ∀ L i, n < i → t L i = 0
  punit : t p ⊛ t pinv = mon (t a 0 ^2)
  qunit : t q ⊛ t qinv = mon (t b 0 ^2)
  asq : t a ⊛ t a = t p ⊛ t (squaredTrace .a)
  bsq : t b ⊛ t b = t q ⊛ t (squaredTrace .b)
  dsq : t d ⊛ t d = t (squaredTrace .d)
  fricke :
    t p ⊛ t q ⊛ (mon 2 + t d) =
      t q ⊛ t a ⊛ t a + t p ⊛ t b ⊛ t b + t c ⊛ t c - t a ⊛ t b ⊛ t c

variable [_root_.Algebra ℂ R]

abbrev CoefficientMap (R : Type) [Ring R] [Algebra ℂ R] := PolynomialRing →ₐ[ℂ] R

abbrev tauX (t : BoundaryLoop) (i : ℤ) : PolynomialRing := MvPolynomial.X (tau t i)

def SatisfiesFricke (f : CoefficientMap R) : Prop :=
  ∀ r, FrickeRelations (fun L i => f (MvPolynomial.X (r, L, i)))

def InvertsDenominators (f : CoefficientMap R) : Prop := ∀ p, Denominator p → IsUnit (f p)

def PositiveModeVanishing : Prop :=
  ∀ {R k : Type} [CommRing R] [_root_.Algebra ℂ R] [Field k] [_root_.Algebra ℂ k]
    (f : CoefficientMap R) (χ : R →ₐ[ℂ] k),
    SatisfiesFricke f → InvertsDenominators f →
    (∀ s t, capIndex s = capIndex t →
      ∀ i, χ (f (tauX s i)) = χ (f (tauX t i))) →
    ∀ s i, 0 < i → χ (f (tauX s i)) = 0

end Sweep

end

end OAI.Geometry.ExoticSphere

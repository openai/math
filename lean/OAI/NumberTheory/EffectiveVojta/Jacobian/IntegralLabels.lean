module

import Mathlib.Tactic.ProxyType
public import OAI.NumberTheory.EffectiveVojta.Jacobian.AmbientJets

/-!
# Integer labels

A label encodes the original tuple, a homogenizing coordinate, the
scaled chart coordinates and auxiliary Bézout coefficients. Three
derived coordinates encode the factors in the jet identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial

structure Frame (I A : Type) where
  Z : MvPolynomial I ℤ
  N : A → I → MvPolynomial I ℤ
  star : A
  m : ℕ
  T : ℕ

structure LabelData (I A : Type) where
  x : I → ℤ
  w : ℤ
  y : A → I → ℤ
  t : A → ℤ

inductive Index (I A : Type)
  | x : I → Index I A
  | w
  | y : A → I → Index I A
  | t : A → Index I A
  | r
  | b
  | d

namespace Index

variable {I A : Type} [Fintype I] [Fintype A]

instance : Fintype (Index I A) := Fintype.ofEquiv _ (proxy_equiv% (Index I A))

lemma card : Fintype.card (Index I A) =
    Fintype.card I + Fintype.card A * Fintype.card I + Fintype.card A + 4 := by
  rw [← Fintype.card_congr (Index.proxyTypeEquiv (I := I) (A := A))]
  simp
  omega

end Index

namespace Frame

variable {I A : Type} (C : Frame I A)

def z (x : I → ℤ) : ℤ :=
  eval x C.Z

def Valid (u : LabelData I A) : Prop :=
  C.z u.x ≠ 0 ∧ ∀ a i, eval u.x (C.N a i) * u.w = C.z u.x * u.y a i

variable [Fintype I] [DecidableEq I]

def twist (x : I → ℤ) : ℤ :=
  (C.z x) ^ denominatorExponent I C.T

def retractionFactor (u : LabelData I A) : ℤ :=
  clearingFactor I C.m C.T (C.z u.x) u.w

def jac (x : I → ℤ) (a : A) : ℤ :=
  eval x (clearedJacobian C.Z (C.N a))

def j (x : I → ℤ) (a : A) : ℤ :=
  (C.jac x a) ^ C.T

variable [Fintype A]

def linear (u : LabelData I A) : ℤ :=
  ∑ a, u.t a * C.j u.x a

def label (u : LabelData I A) : Index I A → ℤ
  | .x i => u.x i
  | .w => u.w
  | .y a i => u.y a i
  | .t a => u.t a
  | .r => C.linear u * C.twist u.x
  | .d => C.j u.x C.star * C.twist u.x
  | .b => C.linear u * C.retractionFactor u * C.j u.x C.star

def Labeled (a : Index I A → ℤ) : Prop :=
  ∃ u, C.Valid u ∧ a = C.label u

/-- Degree bounds for the gluing seed. The last inequality compares the
weighted degrees using the gcd and the dominant Jacobian at infinity. -/
def DegreeBounds (n δ K : ℝ) (h : Index I A → ℝ) : Prop :=
  0 ≤ h ∧ (∀ i, h (.x i) ≤ 1) ∧ (∀ i, h (.y C.star i) ≤ 1) ∧ h .w ≤ 1 ∧
    (Fintype.card I + 1 : ℝ) * C.T ≤ K ∧
    1 + weightedDegreeCost I n δ C.m C.T (Fintype.card I) 1 ≤ K ∧
    h .r + weightedDegreeCost I n δ C.m C.T (∑ i, h (.y C.star i)) (h .w) ≤ h .d - 1 / K

end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

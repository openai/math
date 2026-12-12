module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Root
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Tier
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Evaluation

/-!
# Exact loci: definitions

This follows *Arithmetic estimates*.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard
open OAI.NumberTheory.Transcendence.Groups (FI)

variable [M : World]

abbrev StdArity (i : ★ FI) : Prop := Standard ☆(Fintype.card i)

abbrev Chart (i : ★ FI) := ★(Root i)

variable {i : ★ FI}

abbrev ZPoly (i : ★ FI) := ★(MvPolynomial i ℤ)

def ZPay (l : Tier) (p : ZPoly i) : Prop :=
  ∃ d h, l.wide d ∧ l.high h ∧ ☆(OAI.NumberTheory.Transcendence.Arith.IntMvSize d h p)

def RootPay (l : Tier) (r : Chart i) : Prop :=
  ∃ d h, l.wide d ∧ l.high h ∧ ☆(r.Size d h)

def FreeAt (l : Tier) (x : Space i) : Prop :=
  ∀ p : ZPoly i, ZPay l p → ☆(MvPolynomial.aeval x p ≠ 0 ∨ p = 0)

abbrev Chart.params (r : Chart i) (x : Space i) : Space ☆(r.σ) := ☆(x ∘ r.idx)

/-- Root through x capturing its locus: in-budget and with independent
parameter coordinates. The hull will be the locus (when the tier is
strong and arity standard). -/
structure Captures (l : Tier) (r : Chart i) (x : Space i) : Prop where
  mem : ☆(x ∈ r.base)
  pay : RootPay l r
  free : FreeAt l (r.params x)

/-- All coordinates pay individually. -/
def Pays (l : Tier) (x : Space i) : Prop :=
  ∀ j, Paid l (atIdx x j)

variable [Arith M]

/-- Same type over the tiny field via automorphism. -/
def MatchedSample (u : ★ ℝ) (x y : Space i) : Prop :=
  ∃ a : ★ ℂ ≃ₐ[tinyField u] ★ ℂ, ∀ j, a (atIdx x j) = atIdx y j

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

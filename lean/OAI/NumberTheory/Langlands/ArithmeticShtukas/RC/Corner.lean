module

public import Mathlib.Data.Set.Countable
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.CategoryTheory.Langlands.TensorScaling

/-! # Collision data

Target of the geometry input for RC. `Corner.Collides` requires only
**separate** experiments for growth and for each disjointness test. The RC
simulation argument will make them compatible.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {N M : Ac.{0}} [Tensor N] [Tensor M]

/-- `N` is the base-old neutral category; `M` the complete unary horizontal.
`R` here will be the BASED old arithmetic. -/
structure Corner (R : Arith) [R.NeutralTensor] (m : TFun N M) where
  wire : TFun N R.N
  emb : TFun M R.G
  iso : TI (m.seq emb) (wire.seq R.nGenT)

variable {m : TFun N M}

namespace Corner

abbrev bund (c : Corner R m) (U : N) := R.ofN (c.wire U)

abbrev coh (c : Corner R m) := c.wire.seq R.nObjT

variable {U V : N} (c : Corner R m)

/-- The active generic arrow. -/
def gen (g : Mor (m U) (m V)) : Mor (c.bund U).gen (c.bund V).gen :=
  (c.iso.app U).inv ≫ₐ c.emb.map g ≫ₐ (c.iso.app V).hom

def Rational (g : Mor (m U) (m V)) : Prop :=
  (c.bund U).Rat (c.bund V) (c.gen g)

def IsRational [Abel M] (p : Sb (m U)) : Prop :=
  (c.bund U).Rational ((c.iso.app U).hom.push (c.emb.toAF.sub p))

/-- Active roof chosen by the geometry argument (e.g. saturated graph). -/
structure Roof (g : Mor (m U) (m V)) where
  P : R.C
  den : Mor P (c.coh U)
  num : Mor P (c.coh V)
  isIso : (R.η.map den).IsIso
  roof : (c.bund U).Roof (c.bund V) (c.gen g) den num

/-- Geometric prescription `coker[a,e]`. -/
structure Atom where
  aux : R.C
  z : N
  n : N
  a : Mor aux (c.coh n)
  e : Mor (m z) (m n)

/-- Actual low realization. Think of an EC-returned low position. Only
asked to match the base-old data on any countable request. -/
structure Render where
  low : TFun M R.N
  toWire (X : N) : Mor (low (m X)) (c.wire X)
  ofWire (X : N) : Mor (c.wire X) (low (m X))

variable {c} {g : Mor (m U) (m V)}

def Render.agrees (r : c.Render) {X Y : N} (f : Mor X Y) : Prop :=
  r.ofWire X ≫ₐ r.toWire X = aid _ ∧
  r.toWire X ≫ₐ r.ofWire X = aid _ ∧
  r.low.map (m.map f) ≫ₐ r.toWire Y = r.toWire X ≫ₐ c.wire.map f

def Render.arrow (r : c.Render) (g : Mor (m U) (m V)) :
    Mor (c.coh U) (c.coh V) :=
  R.nObj.map (r.ofWire U ≫ₐ r.low.map g ≫ₐ r.toWire V)

def Roof.block (b : c.Roof g) (r : c.Render) : R.C :=
  (b.num - b.den ≫ₐ r.arrow g).range.quot

def Atom.Z (a : c.Atom) (r : c.Render) : R.C :=
  (bip.desc a.a (r.arrow a.e)).range.quot

variable [Abel M] [Measured M]

/-- Can realize with the predicate, over any countable request of params. -/
def CanRender (c : Corner R m) (P : c.Render → Prop) : Prop :=
  ∀ (S : Set (Σ X Y : N, Mor X Y)), S.Countable →
    ∃ r : c.Render, r.low.Scales 1 ∧ (∀ f ∈ S, r.agrees f.2.2) ∧ P r

variable [Abel N] [Measured N]

def Growth (a : c.Atom) (b : c.Roof g) (δ : ℝ) (r : c.Render) : Prop :=
  IsTorsion (a.Z r) ∧ 0 < R.deg (a.Z r) ∧
  (len N V - δ) * R.deg (a.Z r) ≤ R.deg (a.Z r ⊗ₒ b.block r)

/-- Old collision geometry hypothesis. -/
def Collides (c : Corner R m) : Prop :=
  ∀ {U V : N}, 0 < len N V → ∀ (g : Mor (m U) (m V)), c.Rational g →
    ∀ δ : ℝ, 0 < δ → ∃ (a : c.Atom) (b : c.Roof g),
      c.CanRender (Growth a b δ) ∧
      ∀ (T : R.C) [IsTorsion T] (ε : ℝ), 0 < ε →
        c.CanRender (fun r => R.deg (a.Z r ⊗ₒ T) < ε)

end Corner

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

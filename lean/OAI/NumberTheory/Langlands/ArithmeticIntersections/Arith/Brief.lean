module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal
public import OAI.NumberTheory.Langlands.FramesAPI
public import OAI.NumberTheory.Langlands.ED.RelDiagram
public import OAI.NumberTheory.Langlands.ED.Mix.MixTest

/-!
# Framed briefs and glints

Unary raw data for vertical height construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED ED.Division FundamentalCurve.Forms
open scoped Ac

variable {R S : Arith} {k : Type} [Field k] [Division] [Algebra K0 k]
  {s : k →+* R.k} {t : k →+* S.k}

/-- Unary framed operator datum. -/
structure Brief (s : k →+* R.k) where
  A : CommAlgCat.{0} k
  frame : Framed k Unit A
  act : Signal s A

namespace Brief

variable (x : Brief s)

abbrev Good := x.act.Good

abbrev rank : ℝ := x.act.rank

@[implicit_reducible]
def map (m : AddMap R S) (h : Between s t m) : Brief t where
  A := x.A
  frame := x.frame
  act := x.act.map m h

variable [Points k] [Points.FramesAPI k]

/-- The marked point. -/
def pt : Phi x.A := x.frame.phi 1

/-- Unary cost (normalized). -/
def cost : ℝ := x.act.q x.pt

def cross (y : Brief s) : ℝ := x.act.cross y.act x.pt y.pt

/-- Twice signed mixed cost. -/
def both (y : Brief s) (neg : Bool) : ℝ :=
  2 * (x.cost + y.cost + (if neg then -2 else 2) * x.cross y)

lemma both_sum (y : Brief s) (neg) :
    x.both y neg + x.both y (!neg) = 4 * x.cost + 4 * y.cost := by
  cases neg <;> simp [both] <;> ring

end Brief

/-- A brief with diagram lattices (one at each width). -/
structure Glint (s : k →+* R.k) extends Brief s where
  D : RelDiagram Unit R
  e : ∀ W, IsoA (D W).gen act.carrier.gen

namespace Glint

variable (x : Glint s) {U W : Width Unit}

/-- Coefficient action across a pair of widths. -/
def move (U W : Width Unit) (a : x.A) : Mor (x.D U).gen (x.D W).gen :=
  (x.e U).hom ≫ₐ x.act.hom a ≫ₐ (x.e W).inv

lemma move_frame (a : x.A) : x.move U W a ≫ₐ (x.e W).hom =
    (x.e U).hom ≫ₐ x.act.hom a := by simp [move]

def eval (a : Arrow U W) := x.move U W (x.frame.eval a)

/-- Integrality of an arrow. -/
def Integral (a : Arrow U W) : Prop := (x.D U).Integral (x.D W) (x.eval a)

/-- Validity includes agreement with relation graphs. -/
structure Good : Prop where
  brief : x.toBrief.Good
  rat (W : Width Unit) : (x.D W).Rat x.act.carrier (x.e W).hom
  rel {U W : Width Unit} (a : Arrow U W) : x.D.rel a = (x.eval a).asRel

/-- Test integrality (both legs). -/
structure Pass {neg} (τ : Mix.Test neg) : Prop where
  f (a i) : x.Integral (τ.f a i)
  g (i a) : x.Integral (τ.g i a)

@[implicit_reducible] def map (m : AddMap R S) (h : Between s t m) : Glint t where
  toBrief := x.toBrief.map m h
  D := x.D.post m
  e W := m.g.iso (x.e W)

lemma eval_map (m : AddMap R S) (h : Between s t m) (a : Arrow U W) :
    (x.map m h).eval a = m.g.map (x.eval a) := by
  rw [eval, eval, move, move, AF.map_seq, AF.map_seq]
  rfl

/-- Normalized degree. -/
def slope (U : Width Unit) : ℝ := (x.D U).deg / x.rank

/-- Normalized slack of the four-step. -/
def slack [Points k] [Points.FramesAPI k] : ℝ :=
  x.slope Mix.four - x.slope 0 - 4 * x.cost

end Glint

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

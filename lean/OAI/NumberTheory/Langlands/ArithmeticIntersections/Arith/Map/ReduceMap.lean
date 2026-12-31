module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Comparison of window functors by an arithmetic map

Raw arrows, total, to use for `w` the image place of `v`.
-/

@[expose] public section

noncomputable section
open Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S) (v : Place R) (w : Place S)

def lineHom (a : ℝ) : Mor (m.c (v.line a)) (w.line a) :=
  if h : (m.bundle (v.lineBundle a)).Integral (w.lineBundle a) m.tg.unit.inv then
    h.choose
  else 0

def lineInv (a : ℝ) : Mor (w.line a) (m.c (v.line a)) :=
  if h : (w.lineBundle a).Integral (m.bundle (v.lineBundle a)) m.tg.unit.hom then
    h.choose
  else 0

def windowHom (a b : ℝ) : Mor (m.c (v.window a b)) (w.window a b) :=
  if h : ∃ f, m.c.map (v.windowProj a b) ≫ₐ f =
      m.lineHom v w b ≫ₐ w.windowProj a b then h.choose else 0

def windowInv (a b : ℝ) : Mor (w.window a b) (m.c (v.window a b)) :=
  if h : ∃ f, w.windowProj a b ≫ₐ f =
      m.lineInv v w b ≫ₐ m.c.map (v.windowProj a b) then h.choose else 0

def reduceHom (a b : ℝ) (X : R.C) :
    Mor (m.c (v.reduce a b X)) (w.reduce a b (m.c X)) :=
  (m.tc.mul ..).inv ≫ₐ m.c X ◁ₐ m.windowHom v w a b

def reduceInv (a b : ℝ) (X : R.C) :
    Mor (w.reduce a b (m.c X)) (m.c (v.reduce a b X)) :=
  m.c X ◁ₐ m.windowInv v w a b ≫ₐ (m.tc.mul ..).hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

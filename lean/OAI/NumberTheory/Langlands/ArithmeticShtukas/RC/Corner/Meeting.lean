module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Tensor

/-!
# Comparing the two axes in an arithmetic extension

Internal ingredient for the geometry input of RC.

* `Meeting` puts the unary category low and clear (over the image of the
  wires) in an arithmetic extension; the high copy comes from the corner's
  original placement in old generics.
* A `Pair` describes a quotient in such an extension by two sets of
  relations: one on the high side (e.g., a rational generic cut, integrally
  saturated) and one on the low. The format allows tensor products (adding
  relations from both factors). The same prescription is usable after
  return, once amplified into the syntax of `Atom`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}

/-- A low copy. -/
structure Meeting (c : Corner R m) (j : Map R S) where
  low : TFun M S.N
  iso : TI (m.seq (low.seq S.nObjT)) (c.coh.seq j.cT)

/-- A quotient prescription. -/
structure Pair (c : Corner R m) [Abel M] where
  w : N
  a : Sb (c.coh w)
  b : Sb (m w)

/-- Old generic cut. -/
def high [Abel M] (c : Corner R m) {w : N} (p : Sb (m w)) : (c.bund w).Cut :=
  (c.iso.app w).hom.push (c.emb.toAF.sub p)

/-- Same cut high and low. -/
def double [Abel M] (c : Corner R m) {w : N} (p : Sb (m w)) : Pair c :=
  ⟨w,(c.bund w).sat (c.high p),p⟩

namespace Meeting

variable {c : Corner R m} {j : Map R S} (D : Meeting c j) {w U V : N}

abbrev read : TFun M S.C := D.low.seq S.nObjT

/-- A low arrow in standard coordinates. -/
def arrow (g : Mor (m U) (m V)) : Mor (j.c (c.coh U)) (j.c (c.coh V)) :=
  (D.iso.app U).inv ≫ₐ D.read.map g ≫ₐ (D.iso.app V).hom

/-- A `Roof` block in the extension. -/
def block {g : Mor (m U) (m V)} (b : c.Roof g) : S.C :=
  (j.c.map b.num - j.c.map b.den ≫ₐ D.arrow g).range.quot

/-- An atom in the extension. -/
def Z (a : c.Atom) : S.C :=
  (bip.desc (j.c.map a.a) (D.arrow a.e)).range.quot

variable [Abel M]

/-- A low cut in standard coordinates. -/
def sub (p : Sb (m w)) : Sb (j.c (c.coh w)) :=
  (D.iso.app w).hom.push (D.read.sub p)

/-- Both sets of relations on one wire. -/
def rel (p : Pair c) : Sb (j.c (c.coh p.w)) :=
  j.c.sub p.a ⊔ D.sub p.b

/-- Quotient in the extension. -/
abbrev Q (p : Pair c) : S.C := (D.rel p).quot

end Meeting

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

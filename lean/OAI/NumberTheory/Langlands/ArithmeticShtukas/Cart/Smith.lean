module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stock

/-!
# Yearly mint

Common socket for deterministic bare years.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply
open scoped Ac

structure Smith {B : Bench} (R : Graded B.N Grade) where
  aux : ℝ → B.N
  coin (A : Tokens) : R.Mover A

variable {B : Bench} {R : Graded B.N Grade}

/-- Outer geometry common to bare and paid capsules. -/
structure Mold where
  plan : LoomPlan
  t : ℕ
  face : Face
  k : ℕ

variable (d : Mold) (p : Blueprint)

abbrev Mold.fit (plan : LoomPlan) (t : ℕ) (face : Face) (p : Blueprint) : Mold :=
  ⟨plan, t, face, p.cap plan.l.n⟩

abbrev Mold.fund := ((side p.n d.k : ℝ)^p.n)⁻¹

abbrev Mold.word := p.chip d.face d.plan.l (d.plan.j d.t) d.k

def Mold.capsule (x : Smith R) : Capsule R p.n Unit where
  k := d.k
  foot := d.plan.foot d.t d.face p
  word := d.word p
  anchor := p.anchor d.face d.plan.l (d.plan.j d.t) d.k
  spark _ _ := x.coin _
  aux := x.aux (d.fund p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

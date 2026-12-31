module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Weight
public import OAI.NumberTheory.Langlands.BandDef

/-!
# The stripe test

Integrate a charge on all upper pieces over a real interval. Always
pair with the mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

structure Stripe where
  a : ℝ
  b : ℝ

namespace Stripe

variable (s : Stripe) {C : TriCat.{0}}

def c (k : ℝ) : ℝ := k * (3 + |s.b - s.a|)

lemma enn {k} (h : 0 ≤ k) : 0 ≤ s.c k := by
  unfold c; positivity

def mark (P : Price C) (W : C → ℂ) (X : C) : Weight :=
  (P.mass X, P.bandHigh W s.a s.b X)

end Stripe

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

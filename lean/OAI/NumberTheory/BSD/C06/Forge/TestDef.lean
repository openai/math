module

public import OAI.NumberTheory.BSD.C06.Forge.Edge
public import OAI.NumberTheory.BSD.C06.Poly.Defs

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06

open EP

def opTrace (a : Op) : Poly →L[ℝ] ℝ :=
  (-1/2:ℝ) • ((Poly.evalL 0).comp a.act)

theorem opTrace_apply (a : Op) (P : Poly) : opTrace a P = -1/2 * (a • P) 0 := rfl

/-- The mixed backtracking bracket test (same-kind edges). -/
def testPair (a b : Edge) : Poly →L[ℝ] ℝ :=
  opTrace (e a.a.row b.a.row * e a.b.row b.b.row)

/-- Phase commutator version (edges of kind M-to-M). -/
def testPhase (a b : Edge) : Poly →L[ℝ] ℝ :=
  opTrace (e (Complex.I • a.a.row) b.a.row * e (Complex.I • a.b.row) b.b.row)

theorem testPair_apply (a b : Edge) (P : Poly) : testPair a b P =
    -1/2 * ((e a.a.row b.a.row * e a.b.row b.b.row) • P) 0 := rfl

theorem testPhase_apply (a b : Edge) (P : Poly) : testPhase a b P =
    -1/2 * ((e (Complex.I • a.a.row) b.a.row * e (Complex.I • a.b.row) b.b.row) • P) 0 := rfl

end OAI.NumberTheory.BSD.C06

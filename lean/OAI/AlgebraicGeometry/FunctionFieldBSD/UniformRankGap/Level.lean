module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Board
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.GenericLine

/-!
# A gerbe level in the rank construction

The charged letters have charges powers of `g`. We use the line `c`
to neutralize the Frobenius graph expression. Both have strict
pointing on the divisor and, being prime-to-characteristic torsion
as cochains, hence also on its thickenings.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

variable {k : Type} [Field k] {d q : ℕ}

structure Level (B : Board k d q) where
  N : ℕ
  nz : (N : k) ≠ 0
  g : B.X.Gerb
  g_pow : g ^ N = 1
  g_D : (B.ι 1).gerbMap g = 1
  c : B.X.TL
  c_pow : c ^ N = 1
  c_D : (B.ι 1).tlMap c = 1
  curv : c.curv = g ^ q / B.Q.hom.gerbMap g

variable {B : Board k d q}

/-- Generic nonexistence hypothesis for the tested charge. -/
def Level.Bad (L : B.Level) (x : ℤ) : Prop :=
  have := B.surface.integral
  ¬ (L.g ^ x).GenericLine

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board

module

public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.Roll.Records
public import OAI.NumberTheory.Langlands.Reel.Surface
public import OAI.NumberTheory.Langlands.BlochKato.World.Valid
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth
public import OAI.NumberTheory.Langlands.BlochKato.World

/-!
# Casting

Inputs and selected output of the arithmetic theater construction.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Theater

open ArithmeticIntersections Arith Packet FundamentalCurve

/-- The arithmetic inputs at the common projection seam (other than the rate). -/
structure Script where
  [labels : HaveStabilizers]
  B : Base
  [bv : B.Valid]
  T : Tower B
  [tv : T.Valid]
  O : Origins T.K
  C : Reel T.K
  S : Roll T.K
  D : Hub
  real : C.Realizes O
  ready : S.Ready
  quality : C.Quality D.ℓ

attribute [instance] Script.bv Script.tv

abbrev Script.surface (s : Script) (k : ℕ) : Surface (s.C.G k) :=
  s.C.surface s.S k

theorem Script.score_valid (s : Script) (k : ℕ) : (s.surface k).score.Valid :=
  s.C.score_valid s.S k

/-- Casting on these inputs: development in a dual world aligned with the
arithmetic score, with a studio on its fresh wires. -/
structure Casting (s : Script) (k : ℕ) where
  E : Base
  r : Reversal s.B.R E.R
  stock : Stock E.R
  W : World s.C k s.B E r stock
  [marker : HaveMarker]
  b : W.Booth (s.surface k)
  ev : E.Valid
  dual : s.B.Dual E r
  valid : W.Valid s.S

/-- Convenience instance (definitionally the world instance). -/
instance Casting.gated {s k} (c : Casting s k) :
    Square.Gated c.W.fresh.space :=
  letI := c.marker
  c.W.freshGated

end OAI.NumberTheory.Langlands.BlochKato.Theater

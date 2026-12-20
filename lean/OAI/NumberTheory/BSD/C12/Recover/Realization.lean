module

public import OAI.NumberTheory.BSD.C12.Recover.Core
public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.Diag.Tensor

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C12.Recover

variable {G : PhaseGroup} {D : Deck G} {I : Type} {a : ℕ}

/-- Facet and probe. -/
structure Program where
  f : Facet
  r : ℝ
  hr : r ≠ 0

def Program.one (f : Facet) : Program :=
  ⟨f, 1, one_ne_zero⟩

/-- Effective quaternion at a rotation. -/
def Program.q (p : Program) (u : Ultrafilter I) (z : p.f.Zs I G) : ℍ :=
  p.r • (z.lim u).mark

/-- Diagram realization with spectator. -/
structure Run (s : D.Screen I) (c : Core s.B.G a) (f : Facet) where
  b : I → ℝ
  d : (s.decor f b).Lift c.F
  neutral (z : f.Zs I G) : (d.turn z).base.bundle.Neutral
  w : (s.decor f 0).Mark c.F.base
  neutral_spec (z : f.Zs I G) : ((s.push f 0 z).map w).form.bundle.Neutral
  allows_u (t : Set (C11.Rot a)) : w.Allows w (c.U.proj t)
  allows_obs (t : Set (C11.Photo a)) :
    let m := (s.tensor _ _ _).map d.base w
    m.Allows m (c.obs.proj t)

structure Realization (s : D.Screen I) (a : ℕ) where
  c : Core s.B.G a
  linear : c.F.IsLinear s.k.G.toScalars
  act : c.H.Act c.obs₂
  run (p : Program) : Run s c p.f
  pair (p p' : Program) (z : p.f.Zs I G) (z' : p'.f.Zs I G) :
    ∃ m, c.PairTest (p.q s.u z) (p'.q s.u z')
      ((run p).d.turn z) ((run p').d.turn z') m
  compare : c.Compare ((run (.one .hor)).d.turn 1) ((run (.one .ver)).d.turn 1)

end OAI.NumberTheory.BSD.C12.Recover

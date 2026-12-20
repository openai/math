module

public import OAI.NumberTheory.BSD.C08.Ext.Vertical
public import OAI.NumberTheory.BSD.C08.Ext.Split
public import OAI.NumberTheory.BSD.C08.Kernel
public import OAI.NumberTheory.BSD.C08.Replace.Setting
public import OAI.NumberTheory.BSD.C12.Diag.Full

@[expose] public section

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

section
variable {E : Geo} {i : Axis}
variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {V' : PlaceEnv s.B pr}
variable {R : Rot V G} {R' : Rot V' G}

/-- Uniform mixed-pairing conclusion, with hypotheses on the horizontal test. -/
def VerticalExt.AllMixed {M : V.Map V'} (v : VerticalExt E i R R' M s.k)
    (L : s.Full (widthChart E {i}) .ver) : Prop :=
  ∀ (j : Axis), i ≠ j → j.div = true → j.color = .E →
    ∀ (H : s.Full (widthChart E {j}) .hor),
      (H.eval 1).IsLine s.k →
      ∀ (p : Z G → ℝ), Continuous p →
        (∀ z, ((L.eval z).box ({i} ∪ {j}) (H.eval 1)).pair i.row j.row = p (z.lim s.u)) →
        v.Mixed (H.eval 1) p

/-- Input on a single vertical axis. -/
structure Deck.Screen.Full.IsVertical (L : s.Full (widthChart E {i}) .ver) : Prop where
  div : i.div = true
  color : i.color = .E
  line (z) : (L.eval z).IsLine s.k
  pair (z) : (L.eval z).pair i.row i.row = (z.lim s.u).freq
  semi (W) : GoodWidthIn {i} W → ∃ t, ((L.eval 1).eval W).Semistable t

end

class VerticalExtAPI : Prop where
  /-- Produce a vertical extension on the given screen. -/
  extend {E : Geo} {i : Axis} {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
    {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {V' : PlaceEnv s.B pr}
    {R : Rot V G} {R' : Rot V' G} [R.Rich] [R'.Rich]
    {S : AC.Strong D.A s.B}
    (split : D.Split R) (setting : ReSetting R R' S s.tr)
    (L : s.Full (widthChart E {i}) .ver) (h : L.IsVertical) :
    ∃ v : VerticalExt E i R R' setting.env s.k, v.AllMixed L

end OAI.NumberTheory.BSD

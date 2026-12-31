module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Band
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pilot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Faceplate
public import OAI.NumberTheory.Langlands.BlochKato.TP.TowerGauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap

/-!
# Pilot construction for a trio

Public: for a trio, choose the light actions, gauge and wires for the
pilot diagram. The movement is the given one; for paid edges use the
`next` step (C to B) and the given flap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

namespace Channel

variable (g : Gleam p U (tack K)) {c q : Channel U p} {x y : ℕ}

abbrev amp (h : c.Sees x) : Light p →+* (c.line ⟶l c.line) :=
  g.capAct x h

lemma amp_commute (h : c.Sees x) (k : c.Sees y) (f f') :
    Commute (amp g h f) (amp g k f') :=
  g.commute_capAct x y h k _ _

lemma chain_amp (h : c.Sees x) (k : q.Sees x) (i : c.To q) (f) :
    (chain i).comp (amp g h f) = (amp g k f).comp (chain i) :=
  g.capAct_to x h k i f

end Channel

namespace Channel

abbrev knob (g : Gleam p U (tack K)) {c : Channel U p} {x : ℕ} (h : c.Sees x) :=
  c.line.sectionsActL p (amp g h)

abbrev ball (c : Channel U p) := (c.line.cycles 0).gauge p

end Channel

namespace Trio

variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)

lemma paidL (e) : (B.vertex e.x 0).To (T.paid e) :=
  ((T.lanes e 0).1.trans (T.coin e))

abbrev wx (e : Edge B.J) :=
  (panel p b).next B.wing.over (knob B.g (T.paid e).sees) ∘ₗ
    across (wire (T.paidL e))

abbrev wy (e : Edge B.J) :=
  duct p (T.flap e) ∘ₗ across (wire (T.lanes e 0).2)

include T

lemma nextEar (e) : (B.root b d e).Sees e.y :=
  listen _ (T.pair e) _

lemma leafEar (e) : (B.leaf b d e).Sees e.y :=
  listen _ (T.pair e) _

@[instance_reducible]
def pilot : Pilot R B.kit B.J where
  nom := master U p
  V x := (B.vertex x (-drip K x d)).signal
  U x := (B.vertex x 0).signal
  D e := (B.root b d e).signal
  E e := (B.leaf b d e).signal
  P e := (T.paid e).signal
  gauge x := (B.vertex x _).ball
  vertex x := knob B.g (B.vertex x _).sees
  root e := knob B.g (B.root b d e).sees
  second e := knob B.g (T.nextEar e)
  leaf e := knob B.g (T.leafEar e)
  vx e := wire (T.lanes e _).1
  vy e := wire (T.lanes e _).2
  move := T.move
  ins x := micIn U p x
  pay e := wire (T.pay e)
  wx := T.wx
  wy := T.wy

end Trio

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

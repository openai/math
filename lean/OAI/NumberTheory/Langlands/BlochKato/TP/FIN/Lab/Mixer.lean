module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Setup
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Current
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Channel.Wiring
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Relight

/-!
# Backstage of a band

The abstract theorem requires a backstage, i.e., depth/compatibility data
supporting the pilot. We install extended light actions (`hz`), synchronized
with all wires, and then supply the backstage data `mix`.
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
variable (g : Gleam p U (tack K))
variable {c q : Channel U p} {x y : ℕ}

abbrev hz (h : c.Sees x) := current (amp g h)
abbrev mono (c : Channel U p) := hz g c.sees
abbrev stereo (h : c.Sees y) := circuit _ _ (amp_commute g c.sees h)

lemma fire (h : c.Sees x) : Fires (hz g h) (knob g h) :=
  current_ignite _

lemma sync (h : c.Sees x) (k : q.Sees x) (i : c.To q) :
    Sync (hz g h) (hz g k) (wire i).toAddMonoidHom :=
  current_sync _ _ _ (chain_amp g h k i)

end Channel

namespace Trio
variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)

lemma paidR (e) : (B.vertex e.y 0).To (T.paid e) :=
  (T.lanes e 0).2.trans (T.coin e)

lemma paidLeaf (e) : (B.leaf b d e).To (T.paid e) :=
  (T.pass e).trans (T.coin e)

include T in
lemma hears (e a) : (B.edge b e a).Sees e.y :=
  listen _ (T.pair e) _

lemma paidEar (e) : (T.paid e).Sees e.y :=
  T.hears _ _

@[instance_reducible]
def mix : Backstage T.pilot where
  vertex x := (B.vertex x _).mono B.g
  normal x := (B.vertex x 0).mono B.g
  root e := (B.root b d e).mono B.g
  leaf e := hz B.g (T.leafEar e)
  paid e := stereo B.g (T.paidEar e)
  cube x := (B.vertex x 0).ball
  lift x := (wire (T.lift x)).toAddMonoidHom
  spend e := (wire (T.paidLeaf e)).toAddMonoidHom
  sendX e := (wire (T.paidL e)).toAddMonoidHom
  sendY e := (wire (T.paidR e)).toAddMonoidHom

lemma mix_wx (e v) :
    T.pilot.wx e v = ((panel p b).display B.wing.over).up
      (T.mix.paid e).x (col (T.mix.sendX e) v) :=
  Fires.next _ _ (fire B.g (T.paid e).sees) _

end Trio

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

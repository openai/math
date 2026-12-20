module
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Relay
public import OAI.NumberTheory.RankCircuits.Lantern.Weld

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

namespace Relay
variable [s : Smelt z]

theorem gobo (x : z.Cast) : z.Gobo (actorTag z.E) (z.enact x) :=
  s.show_gobo _ _ fun i j e => by standardize with e; dsimp only; rw [e]

scoped instance weld : z.Weld where
  perm p x := by
    rw [print,print]
    apply Pile.perm
    intro f a
    rw [Pad.grain,Pad.grain]
    congr 1
    standardize; simp
  fixed x A h supp := by
    rw [print]
    apply Pile.drive _ x _ h supp
    intro i j e
    rw [Pad.grain,Pad.grain,print_eval,print_eval,e]

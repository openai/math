module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth
public import OAI.NumberTheory.Langlands.BlochKato.AtomLift
public import OAI.NumberTheory.Langlands.BoothUnit

/-!
# Stage activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World

open Descent
open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

variable {ι : Type}

abbrev Pattern (ι : Type) := Cloth (C.G k) W.Ext ι

def wheel [Fintype ι] (i : Bool) (x : W.Pattern ι) :
    Motif (C.G k) (Cut W.mega.space) :=
  x.stitches.motif (Square.atomUp W.fresh.emb) (!i)

def activation [Fintype ι] (i : Bool) (x : W.Pattern ι)
    (Q : Chart (C.G k) ℝ) :=
  (W.wheel i x).slot W.stage.slots 0 Q

end World
end OAI.NumberTheory.Langlands.BlochKato

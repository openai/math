module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Lectern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HdrPlot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}


def layout (W : WX C) (P : W.α → Pool C) (hd : ∀ i, Disjoint (W.support i) (P i).supp)
    (l : W.b.Light) : Pool.Layout C W.b :=
  ⟨P, W.support, hd, l⟩

variable {W : WX C}

namespace Ward
open scoped ObjLinear

variable {ps : List (Cut W.T)} {x : W.I} {c : ℝ}
variable (h : W.Ward ps x c) (V : Primary)
variable (d : W.T) {X Y : W.vpG (Glass.rat C.R)}
variable (u : RepBy (((W.shelf ps 1).box d).secG (Glass.rat C.R)) X)
variable (v : RepBy (((W.shelf ps (W.voice V x c)).box d).secG (Glass.rat C.R)) Y)

def cue (i : W.α) :
    Pool.Native C V (X.raw i) (Y.raw i) := fun p t =>
  (h.read .solo V d u v i p).row t


end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

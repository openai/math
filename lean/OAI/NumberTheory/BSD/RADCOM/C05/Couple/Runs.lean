module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Tail
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Slot
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Scales
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

namespace Couple

/-- Standard sheet context for this stage of the proof. -/
class Ambient (C : Sheet) where
  [length : C.Length]
  [complete : C.Complete]
  [honestMeets : C.HonestMeets]
  [ab : C.Ab]
  [tensor : C.Tensor]
  [rectangle : C.Rectangle]
  [productLength : C.ProductLength]
  [biexact : C.Biexact]
  [linear : C.Linear KB]
  [compatible : C.Compatible KB]
  scales : Scales C

attribute [instance_reducible] Ambient.length Ambient.ab Ambient.tensor Ambient.rectangle
  Ambient.linear

attribute [scoped instance] Ambient.length Ambient.complete Ambient.honestMeets Ambient.ab
  Ambient.tensor Ambient.rectangle Ambient.productLength Ambient.biexact
  Ambient.linear Ambient.compatible

/-- Wrap the individual assumptions. -/
abbrev ambient {C : Sheet} [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Tensor]
    [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    (h : Scales C) : Ambient C where
  scales := h

end Couple

open Couple
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

namespace Grid

variable (W : Grid T C) (L R : Slot k)

/-- After freezing a slot (at its anchor and test width). -/
def after : Grid T C := W.freeze L.anchor L.width

/-- Value at anchor. -/
abbrev anchorOb : C.Ob := W.X L.anchor L.width

theorem anchorOb_after : (W.after L).anchorOb R = W.anchorOb (L+R) := rfl

/-- Evaluation of empty sections at anchor. -/
def evalAt : C.Arr :=
  (W.sections L.shape).res ∅ L.anchor L.width

/-- Empty section cut in anchor. -/
def sectionCut : C.Cut :=
  (W.evalAt L).im

variable [C.Length]

/-- Mass (with this slot normalization). -/
def massAt : ℝ := (W.anchorOb L).rk

theorem massAt_after : (W.after L).massAt R = W.massAt (L+R) := rfl

/-- Density: how much of the anchor comes from compatible sections. -/
def dens : ℝ :=
  W.vol L.shape ∅ L.width / W.massAt L

/-- Response to a test with active slot L and spectator slot R. -/
def response : ℝ := (W.after R).dens L

variable [C.Linear KB]

/-- Sound (but possibly mass zero). -/
structure Sound : Prop extends W.Good L.shape L.pair (W.massAt L) where
  ind : L.Independent

/-- Runs at a slot. -/
structure Runs : Prop extends W.Sound L where
  pos : 0 < W.massAt L

end Grid

namespace PadGrid

variable (W : PadGrid T C)

/-- Ground grid, i.e., without padding. -/
abbrev ground : Grid T C := W.grid ∅

/-- After freezing a slot. -/
def after (L : Slot k) : PadGrid T C := W.freeze L.anchor L.width

theorem grid_after (L : Slot k) (s : Finset ℕ) :
    (W.after L).grid s = (W.grid s).after L := rfl

theorem ground_after (L : Slot k) :
    (W.after L).ground = W.ground.after L := rfl

variable [C.Length] [C.Linear KB]

/-- Conditions on trailing grids needed for conditioning padded systems. -/
structure Trailing [C.Tensor] (k : Kinds) (p : Finset ℕ) : Prop extends W.Tail k false p where
  kind : k.Mono false p

variable [C.Tensor]
variable (p : Finset ℕ) (Y : PadGrid T C) (L : Slot k)

/-- Sound (but possibly mass zero). -/
structure Sound : Prop extends W.Good L.shape L.pair p Y (W.ground.massAt L) where
  ind : L.Independent
  apart : L.shape.Apart (k.coord p)
  trail : Y.Trailing k p

/-- Runs at a slot. -/
structure Runs : Prop extends W.Sound p Y L where
  pos : 0 < W.ground.massAt L

end PadGrid

end OAI.NumberTheory.BSD.RADCOM.C05

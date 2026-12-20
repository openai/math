module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Axes
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Shape
public import OAI.NumberTheory.BSD.C04.Face.Join
public import OAI.NumberTheory.BSD.C05.Grid.Pair.WidthLift

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage

variable {M : MarkAlg} {b α β : Type} {C : Stage} [C.Tensor]

/-! ## Padding object -/

@[ext] structure PVtx (α : Type) where
  face : Face α ℝ
  width : Herm α ℝ

abbrev PLbl (α : Type) := Multiplicative (WallPos α ℝ)

namespace PLbl

def deg (a : PLbl α) : Herm α ℝ := WallPos.weight a.toAdd

@[simp] lemma deg_one : (1 : PLbl α).deg = 0 := map_zero _

@[simp] lemma deg_mul (a b : PLbl α) : (a * b).deg = a.deg + b.deg :=
  map_add (WallPos.weight) a.toAdd b.toAdd

def block (a : PLbl α) (b : PLbl β) : PLbl (α ⊕ β) :=
  .ofAdd (WallPos.pad .inl a.toAdd + WallPos.pad .inr b.toAdd)

end PLbl

abbrev pShape (α : Type) : Shape where
  Vtx := PVtx α
  Lbl := PLbl α
  Has x a y := x.face ≤ y.face ∧ x.width + a.deg = y.width
  has_one _ := ⟨le_rfl, by simp⟩
  has_mul h k := ⟨h.1.trans k.1, by rw [PLbl.deg_mul, ← add_assoc, h.2, k.2]⟩

abbrev padShape (b : Type) [Finite b] : PadShape where
  shape l := pShape (l.axes b)
  VSplit x y z := z.face = x.face.block y.face ∧ z.width = x.width.block y.width
  LSplit a b c := c = a.block b

/-- One-color diagrams on padding axes and their split identification. -/
abbrev Pad (b : Type) [Finite b] (C : Stage) [C.Tensor] := Padding (padShape b) C

namespace Padding

variable [Finite b] (Y : Pad b C)

@[implicit_reducible] def cell (l : Layer) (f : Face (l.axes b) ℝ)
    (W : Herm (l.axes b) ℝ) : C.Obj :=
  (Y.layer l).obj ⟨f, W⟩

def res (l : Layer) {f g : Face (l.axes b) ℝ} (h : f ≤ g) (W : Herm (l.axes b) ℝ) :
    Y.cell l f W ⟶ₒ Y.cell l g W :=
  (Y.layer l).map (i := ⟨f,W⟩) (j := ⟨g,W⟩) 1 ⟨h, by simp⟩

/-- Requirements on the padding object: length formula, injective evaluation. -/
structure OK : Prop where
  vol (l f W) : (Y.cell l f W).vol = f.cap W
  detect (l W) : ∃ f : Face (l.axes b) ℝ, f.dim = 0 ∧
    Function.Injective (Y.res l (bot_le (a := f)) W)

end Padding

/-! ## Adding a padding block -/

namespace PadEdge

/-- Single color as double face. -/
def asFace (f : Face α ℝ) : DFace (DPair α Empty) := .pair f ⊥

/-- Single color as double width. -/
def asWidth (W : Herm α ℝ) : DWidth (DPair α Empty) := .pair W 0

def asPos (b : PLbl α) : DWallPos (DPair α Empty) := .pair b.toAdd 0

/-- Single color as diagram label. -/
def asLbl [Finite α] (b : PLbl α) : FLbl M (DPair α Empty) := .ofWalls (asPos b)

variable {ι κ : Bool → Type} [∀ c, Finite (ι c)] [Finite α] [∀ c, Finite (κ c)]
  (p : PadEdge ι α κ)

/-- Join a face and a padding face. -/
def joinFace (f : DFace ι) (g : Face α ℝ) : DFace κ :=
  fun c => (p.iso c).joinFace (f c) (asFace g c)

/-- Join a width and a padding width. -/
def joinWidth (U : DWidth ι) (V : Herm α ℝ) : DWidth κ :=
  p.iso.joinWidth U (asWidth V)

/-- Join a label and a padding label. -/
def joinLbl (a : FLbl M ι) (b : PLbl α) : FLbl M κ where
  walls := a.walls.pad p.left + (asPos b).pad p.right
  mark := a.mark.pull (p.left.toEmb true).mat

abbrev VSplit {ok ok'} (x : FVtx ι ok) (y : PVtx α) (z : FVtx κ ok') : Prop :=
  z.face.val = p.joinFace x.face.val y.face ∧
  z.width = p.joinWidth x.width y.width

abbrev LSplit (a : FLbl M ι) (b : PLbl α) (c : FLbl M κ) : Prop :=
  c = p.joinLbl a b

end PadEdge

/-! ## Families -/

abbrev TierPred (b α β : Type) :=
  (t : Tier) → DFace (t.axes b α β) → Prop

abbrev famShape (M : MarkAlg) (b α β : Type) [Finite b] [Finite α] [Finite β]
    (ok : TierPred b α β) : FamShape (padShape b) where
  shape t := FShape M (t.axes b α β) (ok t)
  VSplit e := (e.pad b α β).VSplit
  LSplit e := (e.pad b α β).LSplit

variable [Finite b]

section
variable (M α β) [Finite α] [Finite β]

/-- Padded family of diagrams. -/
abbrev Fam (ok : TierPred b α β) (Y : Pad b C) :=
  Family (famShape M b α β ok) Y

/-- Padded family, all faces. -/
abbrev FFam (Y : Pad b C) :=
  Fam M α β (fun _ _ => True) Y

/-- Padded family, tiny faces. -/
abbrev GFam (Y : Pad b C) :=
  Fam M α β (fun _ => DFace.Tiny) Y

/-- Padded family, empty face. -/
abbrev EFam (Y : Pad b C) :=
  Fam M α β (fun _ f => f = ⊥) Y

end

/-! ## Shift widths; restrict faces -/

abbrev WidthFam (b α β : Type) := (t : Tier) → DWidth (t.axes b α β)

variable [Finite α] [Finite β] {ok : TierPred b α β} {Y : Pad b C}

namespace WidthFam

/-- Coherent family of shifts. -/
def Split (T : WidthFam b α β) : Prop :=
  ∀ e : Edge, (T e.src).lift (e.pad b α β).left.toEmb = T e.dst

lemma split_lift (T : DWidth (DPair α β)) :
    Split (fun t => T.lift (t.left b α β).toEmb) :=
  fun e => by rw [DWidth.lift_lift, ← DInc.trans_toEmb, e.trans_left]

lemma split_zero : Split (0 : WidthFam b α β) :=
  fun _ => DWidth.lift_zero _

lemma Split.add {T U : WidthFam b α β} (hT : T.Split) (hU : U.Split) : (T + U).Split := by
  intro e
  rw [Pi.add_apply, Pi.add_apply, DWidth.lift_add, hT, hU]

end WidthFam

namespace FamShape

variable (M)

@[implicit_reducible] def shift (ok : TierPred b α β) (T : WidthFam b α β) (h : T.Split) :
    (famShape M b α β ok).Hom (famShape M b α β ok) where
  tier t := FShape.shift M (ok t) (T t)
  vsplit e {x y z} s :=
    ⟨s.1, show z.width + T e.dst = (e.pad b α β).joinWidth (x.width + T e.src) y.width by
      rw [s.2, PadEdge.joinWidth, PadEdge.joinWidth,
        DIso.joinWidth_add_left, PadEdge.iso_left, h]⟩
  lsplit _ {_ _ _} g := g

@[implicit_reducible] def incl {ok' : TierPred b α β} (h : ∀ t f, ok t f → ok' t f) :
    (famShape M b α β ok).Hom (famShape M b α β ok') where
  tier t := FShape.incl M (h t)
  vsplit _ {_ _ _} s := s
  lsplit _ {_ _ _} g := g

end FamShape

namespace Family

variable (D : Fam M α β ok Y)

/-- Shift widths (at each tier). -/
@[implicit_reducible] def shift (T : WidthFam b α β) (h : T.Split) :
    Fam M α β ok Y :=
  D.pre (FamShape.shift M ok T h)

/-- Restrict to some allowed faces. -/
@[implicit_reducible] def restrictFaces {sub : TierPred b α β}
    (h : ∀ t f, sub t f → ok t f) : Fam M α β sub Y :=
  D.pre (FamShape.incl M h)

@[implicit_reducible] def tiny (D : FFam M α β Y) : GFam M α β Y :=
  D.restrictFaces (fun _ _ _ => trivial)

@[implicit_reducible] def bare (D : FFam M α β Y) : EFam M α β Y :=
  D.restrictFaces (fun _ _ _ => trivial)

end Family
end OAI.NumberTheory.BSD.C05

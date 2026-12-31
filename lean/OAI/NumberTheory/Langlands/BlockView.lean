module

public import OAI.NumberTheory.Langlands.LMSBlock
public import OAI.NumberTheory.Langlands.Rows.View
import OAI.NumberTheory.Langlands.Row.RowIso

/-!
# Block views

Row blocks give canonical views; tensoring frames.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rows

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]

@[instance_reducible]
def blockView (g : Grade C) : View C (block g) where
  F := blockIncl g
  grade := g
  cover {X} hx := (pure_block X).resolve_left (fun h => hx h)

variable {g h : Grade C}

def _root_.OAI.NumberTheory.Langlands.Row.blockFrame (A : Row C) (ha : A.grade = g) :
    (blockView g).Frame (A.block ha) A :=
  ⟨.refl _, ha⟩

theorem _root_.OAI.NumberTheory.Langlands.Row.blockFrame_map (A B : Row C) (ha : A.grade = g) (hb : B.grade = g)
    (f : Mor (A.block ha) (B.block hb)) :
    (A.blockFrame ha).map (B.blockFrame hb) f = (blockIncl g).map f := by
  change aid _ ≫ₐ (blockIncl g).map f ≫ₐ aid _ = _
  rw [Mor.aid_seq, Mor.seq_aid]

namespace View.Frame
variable {X X' : block g} {Y Y' : block h} {A A' B B' : Row C}
variable (i : (blockView g).Frame X A) (j : (blockView h).Frame Y B)
  (i' : (blockView g).Frame X' A') (j' : (blockView h).Frame Y' B')

def tensor :
    (blockView (g * h)).Frame (blockTensor g h X Y) (A * B) :=
  ⟨i.iso.tensor j.iso, congrArg₂ _ i.grade j.grade⟩

theorem map_tensor (f : Mor X X') (k : Mor Y Y') :
    (i.tensor j).map (i'.tensor j') ((blockTensor g h).map f k) =
      i.map i' f ⊗ₐ j.map j' k := by
  conv_rhs => rw [map, map, tMap_seq, tMap_seq]
  rfl

theorem mapIso_tensor (e : IsoA X X') (f : IsoA Y Y') :
    (i.tensor j).mapIso (i'.tensor j') ((blockTensor g h).iso e f) =
      (i.mapIso i' e).mul (j.mapIso j' f) :=
  Row.Iso.ext (map_tensor i j i' j' e.hom f.hom)

end View.Frame
end OAI.NumberTheory.Langlands.Rows

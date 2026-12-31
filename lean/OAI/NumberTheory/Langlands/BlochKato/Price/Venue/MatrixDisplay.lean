module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Display
public import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Palette.MatrixWire

/-!
# Matrix draft & display

Construct from an explicit palette of tree-shaped ports.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Venue

open scoped Ac

variable {O : Type} [CommRing O]

namespace Palette
variable {C : Venue O} (P : Palette C)

attribute [local instance] modOp

def tensor : P.Mat →ₗ[O] P.Mat →ₗ[O] P.Mat :=
  LinearMap.mk₂ O (fun x y => P.loom x y)
    (fun _ _ _ => by rw [map_add, AddMonoidHom.add_apply])
    (P.loom_left)
    (fun x => map_add (P.loom x))
    (P.loom_right)

def draft (e : ∀ X, Nonempty (P.Wire X)) (i : P.I) (h : P.pair i i = i) : Draft O where
  R := P.Mat
  tower := ⟨fun a x y => P.act_mul a x y⟩
  comm := ⟨fun a x y => (P.mul_act x a y).symm⟩
  Obj := P.Obj
  obj_zero := obj_zero e
  idem := idem
  obj_add := obj_add e
  units := units e
  e := P.bar i
  t := P.tensor
  tt _ _ _ _ := (P.loom_mul ..).symm
  obj_e := P.obj_bar i
  obj_t := obj_loom
  te := (P.loom_bar i i).trans (congrArg P.bar h)

end Palette

/-- Tree of ports, including extra marked copies representing
the tensor unit. -/
inductive Port (C : Venue O)
  | leaf (X : C)
  | mark (n : ℕ)
  | node (l r : Port C)

namespace Port
variable {C : Venue O}

def obj : Port C → C
  | leaf X => X
  | mark _ => tUnit C
  | node l r => obj l ⊗ₒ obj r

def unpair : Port C → Port C × Port C
  | node l r => (l, r)
  | _ => (mark 0, mark 0)

structure Pair (i j : Port C) where
  k : Port C
  un : unpair k = (i, j)
  merge : IsoA (obj i ⊗ₒ obj j) (obj k)

def pair : (i j : Port C) → Pair i j
  | mark 0, mark 0 => ⟨mark 0, rfl, tLUnit (tUnit C)⟩
  | i, j => ⟨node i j, rfl, IsoA.refl (obj i ⊗ₒ obj j)⟩

variable (C : Venue O)

def palette : Palette C where
  I := Port C
  obj := obj
  pair i j := (pair i j).k
  pair_inj h := by
    replace h := congrArg unpair h
    rw [Pair.un, Pair.un] at h
    exact Prod.mk.inj h
  merge i j := (pair i j).merge

theorem every (X : C) : Nonempty ((palette C).Wire X) :=
  ⟨(palette C).port (leaf X)⟩

def draft : Draft O := (palette C).draft (every C) (mark 0) rfl

def one : (palette C).Wire (tUnit C) := (palette C).port (mark 0)

open Palette

theorem unitor :
    draw (join (one C) (one C)) (one C) (tLUnit _).hom = (palette C).bar (mark 0) := by
  let P := palette C
  let i : P.I := mark 0
  let X := tUnit C
  let f : Mor X X :=
    ((tLUnit X).inv ≫ₐ aid X ⊗ₐ aid X) ≫ₐ (tLUnit X).hom ≫ₐ aid X
  have hf : f = aid X := by unfold f; rw [tMap_aid, Mor.seq_aid, Mor.seq_aid, IsoA.inv_hom]
  have h : P.loom (P.bar i) (P.bar i) = P.bar i := P.loom_bar _ _
  have hh : P.bar i * P.bar i = P.bar i := (P.corner_in _).1
  change P.bar i * P.slot (i := i) (j := i) f * P.loom (P.bar i) (P.bar i) = P.bar i
  rw [hf, h]
  exact (congrArg (· * P.bar i) hh).trans hh

def display : Display C (draft C) where
  Wire := (palette C).Wire
  draw := draw
  add := draw_add
  scale := draw_scale
  mul := draw_mul
  obj := obj_dot
  inj := draw_inj
  full := draw_full
  every := every C
  covers h := h
  one := one C
  join := join
  unit := (palette C).dot_port (mark 0)
  tensor := draw_tensor
  unitor := unitor C

def transfer (i j : ℕ) : (palette C).Mat :=
  (palette C).slot (i := mark i) (j := mark j) (aid (tUnit C))

theorem transfer_mul (i j k) :
    transfer C j k * transfer C i j = transfer C i k :=
  ((palette C).slot_seq ..).symm.trans (congrArg _ (Mor.aid_seq (aid _)))

def frame : Frame (draft C) where
  c j := transfer C 0 j
  r j := transfer C j 0
  ce j := transfer_mul C 0 0 j
  er j := transfer_mul C j 0 0
  rc i j := by
    split
    · subst j
      exact transfer_mul C 0 i 0
    · exact (palette C).mismatch _ _ (fun h => by have := (mark.inj h).symm; contradiction)
  cr j := by
    change (palette C).Obj (transfer C 0 j * transfer C j 0)
    rw [transfer_mul]
    exact (palette C).obj_bar (mark j)
  c0 := rfl
  r0 := rfl

end Port

end OAI.NumberTheory.Langlands.BlochKato.Price.Venue

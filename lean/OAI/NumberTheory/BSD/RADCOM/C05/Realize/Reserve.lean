module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Canvas
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PadHom
import OAI.NumberTheory.BSD.RADCOM.C05.Post.TermLength

/-!
# Reserve axes

Spreading a Lab over padding levels by zero-extension gives
split grids with the desired level formulas.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

open scoped Classical

namespace Lab

variable (L : Lab W G)

structure Room (pad : Finset ℕ) : Prop where
  fresh : ↑pad ⊆ W.pool \ G.work
  disjoint : Disjoint L.r pad

def level (i : G.Tree W) (a : Finset ℕ) : Finset ℕ := i.axes ∪ (L.r ∪ a)

def reserve (i : G.Tree W) (R : PadGrid T C) : PadGrid T C where
  grid a := (R.grid (L.level i a)).shift (L.center i)
  mul a b F H A B := R.mul (L.level i a) b F H (L.center i + A) B

def reserveLane (i : G.Tree W) (x : Lane C) : PadGrid T C :=
  L.reserve i (x.pad W)

def reserveCarrier (i : G.Tree W) (x : Carrier C) : PadGrid T C :=
  L.reserve i (x.pad W)

def reserveCut (i : G.Tree W) (u : Ev C.Cut) : Ev C.Cut :=
  fun a F A => u (L.level i a) F (L.center i + A)

def reserveCanvas [C.Ab] (i : G.Tree W) (P : Patch W) : PadGrid T C :=
  let c := L.reserveCarrier i P.c
  let lo := L.reserveCut i P.lo
  let hi := L.reserveCut i P.hi
  (c.sub W.toPadGrid hi).quot W.toPadGrid (fun a => light (c.grid a) (lo a) (hi a))

variable {L} {pad a b : Finset ℕ} {c : Carrier C}

lemma level_union :
    L.level i (a ∪ b) = L.level i a ∪ b := by simp [level,Finset.union_assoc]

namespace Room

variable (r : L.Room pad)

include r

def wide (h : a ⊆ pad) : Lab W G where
  ok := L.ok
  r := L.r ∪ a
  Z := L.Z
  fresh := by
    rw [Finset.coe_union]
    exact Set.union_subset L.fresh (Set.Subset.trans (Finset.coe_subset.mpr h) r.fresh)
  cross := L.cross.mono le_rfl Finset.subset_union_left

lemma lane (h : a ⊆ pad) (x) :
    (L.reserveLane i x).grid a = (r.wide h).lane i x := rfl

set_option maxHeartbeats 800000 in
lemma canvas [C.Ab] (h : a ⊆ pad) :
    (L.reserveCanvas i P).grid a = (r.wide h).canvas i P := rfl

lemma shape (h : a ⊆ pad) :
    L.shape + W.k.coord a = (r.wide h).shape :=
  (W.k.coord_union (r.disjoint.mono_right h)).symm

lemma pool : W.Has pad := fun _ e => (r.fresh e).1

lemma disj (k : b ⊆ pad) (d : Disjoint a b) (i : G.Tree W) :
    Disjoint (L.level i a) b := by
  rw [level,Finset.disjoint_union_left,Finset.disjoint_union_left]
  exact ⟨Finset.disjoint_left.mpr fun _ m n =>
    (r.fresh (k n)).2 ((L.stage i).sub m),r.disjoint.mono_right k,d⟩

lemma observe {F : Face} (i : G.Tree W) (h : a ⊆ pad)
    (f : (L.shape + W.k.coord a).Node F)
    (v : (L.shape + W.k.coord a).Valid true A) :
    W.Test i.axes (L.level i a) F (L.center i + A) := by
  rw [r.shape h] at f v
  exact (r.wide h).observe i f v

variable [C.Linear KB] [hW : W.Good]
include hW

lemma sound (hc : c.Valid W i.axes) :
    (L.reserveCarrier i c).SoundSplit L.shape true pad W.toPadGrid where
  apart := W.k.apart_coord r.disjoint
  typed h := by
    rw [r.shape h]
    exact (hc.typed ((r.wide h).above_axes i)).shift ((r.wide h).shift_views i)
  tail := (W.tail true r.pool).split
  tail_typed h := ((W.tail true r.pool).isGrid h).typed
  left {a b F A} h k d f v := by
    dsimp only [reserveCarrier,reserve]
    rw [level_union, Grid.shift_X, ← Grid.freeze_empty, Grid.freeze_freeze, Finset.empty_union]
    exact (hc.action.left (r.observe i h f.node v) (r.pool.subset k)
      (r.disj k d i)).restrict (W.dom_coord_le true)
  right {a b H B} h k d g v := by
    rw [r.shape h]
    dsimp only [reserveCarrier,reserve]
    rw [level_union, ← Grid.freeze_empty (c.grid W (L.level i a ∪ b)), Grid.freeze_comm,
      Grid.freeze_empty]
    exact (hc.action.right ((r.wide h).above_axes i)
      (W.coord_at true (r.pool.subset k) g.face v) (r.disj k d i)).shift ((r.wide h).shift_views i)
  assoc h k l d e j f g q u v w := by
    dsimp only [reserveCarrier,reserve]
    rw [level_union, ← add_assoc]
    exact hc.action.assoc (r.observe i h f.node u)
      (W.coord_at true (r.pool.subset k) g.face v)
      (W.coord_at true (r.pool.subset l) q.face w) (r.disj k d i) (r.disj l e i) j

variable [C.Rectangle] [C.Ab] [C.Biexact]

lemma stable {u} (t : Term W i.axes c u) :
    (L.reserveCarrier i c).Stable L.shape true pad W.toPadGrid (L.reserveCut i u) where
  stable h := by
    rw [r.shape h]
    exact (r.wide h).stable t
  match_eq j := by
    unfold reserveCut
    rw [level_union, ← add_assoc]
    exact (t.split (r.observe i j.ha j.hF j.hA)
      (W.coord_at true (r.pool.subset j.hb) j.hG.face j.hB)
      (r.disj j.hb j.disj i)).symm

lemma split (p : P.Valid i.axes) :
    (L.reserveCanvas i P).Split L.shape true pad W.toPadGrid := by
  have x := r.sound p.car
  have b := r.stable p.upper
  exact ((x.sub b).quot (b.comap_incl x (r.stable p.lower))).toSplit

end Room
end Lab
end OAI.NumberTheory.BSD.RADCOM.C05.Realize

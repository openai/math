module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Active
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Mul

/-!
# Action on lanes and carriers

Compatibility with edges completes the action of the world.
Also gives the block-diagonal formula for edge arrows.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t u : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}

theorem Lane.arrow_eq (l : Lane C) (W : World T C) (t e) :
    (l.grid W t).arrow e =
    l.coeff.id * (W.grid t).arrow (e.freeze l.face l.offset) := by
  rw [grid_eq, Grid.tensorLeft_arrow, Grid.freeze_arrow]

theorem Carrier.arrow_block_of (c : Carrier C)
    (h : ∀ i, ((c.lane i).grid W t).arrow e :ₒ
      (c.lane i).X W t e.srcF e.srcA ⟶ (c.lane i).X W t e.tgtF e.tgtA) :
    (c.stack W t e.srcF e.srcA).BlockDiag (c.stack W t e.tgtF e.tgtA)
      (fun i => ((c.lane i).grid W t).arrow e) ((c.grid W t).arrow e) :=
  ⟨h, by rw [grid_eq, Grid.stack_arrow, StackShape.block,
     funext fun i => (h i).src, funext fun i => (h i).tgt]; rfl⟩

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

namespace Lane.Valid

variable {l : Lane C} (hl : l.Valid W s)
include hl


theorem arrow_on (he : W.TestEdge s t e) :
    (l.grid W t).arrow e :ₒ l.X W t e.srcF e.srcA ⟶ l.X W t e.tgtF e.tgtA := by
  rw [arrow_eq, X_eq, X_eq]
  exact Arr.On.mul (by wt) (by simpa using W.arrow_on (he.plug hl.point))

theorem typed (h : W.Above s t) : (l.grid W t).Typed (W.fresh s t) :=
  fun _ he => hl.arrow_on ⟨h,he⟩

theorem comm_left (hf : W.Test s t F A) (he : W.Edge u e) (hd : Disjoint t u) :
    l.mul W t u F e.tgtF A e.tgtA ⊚ (l.X W t F A).id * (W.grid u).arrow e =
    (l.grid W (t ∪ u)).arrow (e.freeze F A) ⊚ l.mul W t u F e.srcF A e.srcA := by
  have h := hl.eval hf
  have x := W.arrow_on he
  have y := W.arrow_on (he.union_left h hd)
  simp only [Grid.Edge.freeze_srcF, Grid.Edge.freeze_srcA] at y
  have a := W.action.on h he.src hd
  have b := W.action.on h he.tgt hd
  rwₒ [mul_eq, X_eq, Ob.id_mul, mul_assoc, arrow_eq, mul_eq, Grid.Edge.freeze_freeze,
    ← Arr.id_mul_comp, ← Arr.id_mul_comp, W.action.comm_left h he hd]


theorem comm_right (he : W.TestEdge s t e) (hg : W.At u G B) (hd : Disjoint t u) :
    l.mul W t u e.tgtF G e.tgtA B ⊚ (l.grid W t).arrow e * (W.X u G B).id =
    (l.grid W (t ∪ u)).arrow (e.freeze G B) ⊚ l.mul W t u e.srcF G e.srcA B := by
  have h := he.plug hl.point
  have k := W.action.comm_right h hg hd
  have x := W.arrow_on h
  have y := W.arrow_on (h.union_right hg hd)
  simp only [Grid.Edge.freeze_srcF, Grid.Edge.freeze_srcA, Grid.Edge.freeze_tgtF,
    Grid.Edge.freeze_tgtA] at k x y
  rw [Finset.union_comm G, add_comm B] at y
  have a := W.action.on (hl.eval he.src) hg hd
  have b := W.action.on (hl.eval he.tgt) hg hd
  rwₒ [mul_eq, arrow_eq, arrow_eq, mul_eq, Grid.Edge.freeze_comm _ G, mul_assoc,
    ← Arr.id_mul_comp, ← Arr.id_mul_comp, k]

theorem action : W.Action (W.over s) (l.pad W) where
  left := World.Action.mkLeft (fun _ _ _ _ _ _ => hl.mul_on)
    (fun _ _ _ _ _ _ => hl.mul_iso) (fun _ _ _ _ _ => hl.comm_left)
  right := World.Action.mkRight (fun _ _ _ _ _ _ => hl.mul_on)
    (fun _ _ _ _ _ _ => hl.mul_iso) (fun _ _ _ _ _ => hl.comm_right)
  mul_unit := hl.mul_unit
  assoc := hl.assoc


end Lane.Valid

namespace Carrier.Valid

variable {c : Carrier C} (hc : c.Valid W s)
include hc

theorem arrow_blockDiag (he : W.TestEdge s t e) :
    (c.stack W t e.srcF e.srcA).BlockDiag (c.stack W t e.tgtF e.tgtA)
      (fun i => ((c.lane i).grid W t).arrow e) ((c.grid W t).arrow e) :=
  c.arrow_block_of fun i => (hc.lane i).arrow_on he

theorem arrow_on (he : W.TestEdge s t e) :
    (c.grid W t).arrow e :ₒ c.X W t e.srcF e.srcA ⟶ c.X W t e.tgtF e.tgtA :=
  (hc.arrow_blockDiag he).on

theorem typed (h : W.Above s t) : (c.grid W t).Typed (W.fresh s t) :=
  fun _ he => hc.arrow_on ⟨h,he⟩

theorem comm_left (hf : W.Test s t F A) (he : W.Edge u e) (hd : Disjoint t u) :
    c.mul W t u F e.tgtF A e.tgtA ⊚ (c.X W t F A).id * (W.grid u).arrow e =
    (c.grid W (t ∪ u)).arrow (e.freeze F A) ⊚ c.mul W t u F e.srcF A e.srcA := by
  have a := (Stack.BlockDiag.id (c.stack W t F A)).tensorRight (W.arrow_on he)
  have b := hc.mul_blockDiag hf he.tgt hd
  have x := hc.mul_blockDiag hf he.src hd
  have y := hc.arrow_blockDiag (he.split_left hf hd)
  simp only [Grid.Edge.freeze_srcF, Grid.Edge.freeze_srcA,
    Grid.Edge.freeze_tgtF, Grid.Edge.freeze_tgtA] at y
  exact (b.comp a).eq (y.comp x) fun i => (hc.lane i).comm_left hf he hd


theorem comm_right (he : W.TestEdge s t e) (hg : W.At u G B) (hd : Disjoint t u) :
    c.mul W t u e.tgtF G e.tgtA B ⊚ (c.grid W t).arrow e * (W.X u G B).id =
    (c.grid W (t ∪ u)).arrow (e.freeze G B) ⊚ c.mul W t u e.srcF G e.srcA B := by
  have a := (hc.arrow_blockDiag he).tensorRight_id (W.X u G B)
  have b := hc.mul_blockDiag he.tgt hg hd
  have x := hc.mul_blockDiag he.src hg hd
  have y := hc.arrow_blockDiag (he.split_right hg hd)
  simp only [Grid.Edge.freeze_srcF, Grid.Edge.freeze_srcA, Grid.Edge.freeze_tgtF,
    Grid.Edge.freeze_tgtA, Finset.union_comm G, add_comm B] at y
  exact (b.comp a).eq (y.comp x) fun i => (hc.lane i).comm_right he hg hd

theorem action : W.Action (W.over s) (c.pad W) where
  left := World.Action.mkLeft (fun _ _ _ _ _ _ => hc.mul_on)
    (fun _ _ _ _ _ _ => hc.mul_iso) (fun _ _ _ _ _ => hc.comm_left)
  right := World.Action.mkRight (fun _ _ _ _ _ _ => hc.mul_on)
    (fun _ _ _ _ _ _ => hc.mul_iso) (fun _ _ _ _ _ => hc.comm_right)
  mul_unit := hc.mul_unit
  assoc := hc.assoc

end Carrier.Valid
end OAI.NumberTheory.BSD.RADCOM.C05.Post

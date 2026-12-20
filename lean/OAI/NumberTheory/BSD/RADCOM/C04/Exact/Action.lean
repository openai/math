module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Strict
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowTarget

/-!
# Action of neutrals on restrictions

Right action, literally right tensor pointwise.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Here] [Wide W.Neutral]
    (P : GoodSet) [W.RRegular P]

local notation "N₀" => W.C.narrow W.Neutral

/-- Tape evaluation targeting the neutral category. -/
abbrev neutralV (w : ℝ) : (W.R P).Map N₀ :=
  (W.vertex P (.tape w)).narrowTarget (fun X => W.neutral_tape w X)

@[simp] theorem widen_ob_neutralV (w X) :
    ((W.neutralV P w).ob X).widen = (W.vertex P (.tape w)).ob X := rfl

@[simp] theorem widen_arr_neutralV (w f) :
    ((W.neutralV P w).arr f).widen = (W.vertex P (.tape w)).arr f := rfl

@[simp] theorem widen_cut_neutralV (w U) :
    ((W.neutralV P w).cut U).widen = (W.vertex P (.tape w)).cut U := rfl

theorem reflects_neutralV {w : ℝ} (h : 0 < w) : (W.neutralV P w).Reflects := by
  have := W.reflects_vertex P (i := .tape w) (by simpa)
  infer_instance

namespace RAction

def ob (X : (W.R P).Ob) (Y : (N₀).Ob) : (W.R P).Ob :=
  (W.rack P).liftOb ((W.rf X).right Y.widen)

theorem table_ob (X : (W.R P).Ob) (Y : (N₀).Ob) :
    (W.rack P).table (ob W P X Y) = ((W.rack P).table X).right Y.widen :=
  (W.rack P).table_liftOb (RRegular.right (W.isRF X) Y.widen_property)

theorem vertex_ob (i) (X : (W.R P).Ob) (Y : (N₀).Ob) :
    (W.vertex P i).ob (ob W P X Y) = (W.vertex P i).ob X * Y.widen :=
  congrArg (fun T => T.obj i) (table_ob W P X Y)

def arr (f : (W.R P).Arr) (g : (N₀).Arr) : (W.R P).Arr :=
  (W.rack P).liftArr (ob W P f.src g.src) (ob W P f.tgt g.tgt)
    fun i => (W.rack P).raw f i * g.widen

theorem vertex_arr (i) (f : (W.R P).Arr) (g : (N₀).Arr) :
    (W.vertex P i).arr (arr W P f g) = (W.vertex P i).arr f * g.widen := by
  unfold arr
  refine (W.rack P).arr_liftArr ?_ i
  rw [table_ob, table_ob]
  exact ((W.rack P).isHom_raw f).right
    ((W.rack P).valid _) ((W.rack P).valid _) ⟨rfl, rfl⟩

end RAction

variable [WideTensor W.Neutral]
open RAction

/-- Right action by neutrals. -/
def ract : (W.R P).Action N₀ where
  forget := W.neutralV P 1
  total := inferInstance
  reflects := W.reflects_neutralV P zero_lt_one
  add := inferInstance
  sub := inferInstance
  quot := inferInstance
  ob := ob W P
  arr := arr W P
  src' _ _ := (W.rack P).src_liftArr ..
  tgt' _ _ := (W.rack P).tgt_liftArr ..
  forget_ob' X Y := Ob.widen_injective (vertex_ob W P (.tape 1) X Y)
  forget_arr' f g := Arr.widen_injective (vertex_arr W P (.tape 1) f g)
  assoc' X Y Z := (W.rack P).table_injective (by
    rw [table_ob, table_ob, table_ob, Table.right_right, Ob.widen_mul])
  unit' X := (W.rack P).table_injective (by
    rw [table_ob, Ob.widen_one, Table.right_one])

theorem ract_forget : (W.ract P).forget = W.neutralV P 1 := rfl

theorem rf_star (X : (W.R P).Ob) (Y : (N₀).Ob) :
    W.rf (X ⋆[W.ract P] Y) = (W.rf X).right Y.widen :=
  table_ob W P X Y

theorem point_vertex (i) : (W.ract P).Point (W.vertex P i) (W.C.narrowIncl W.Neutral) :=
  ⟨vertex_arr W P i⟩

theorem ob_vertex_star (i) (X : (W.R P).Ob) (Y : (N₀).Ob) :
    (W.vertex P i).ob (X ⋆[W.ract P] Y) =
      (W.vertex P i).ob X * Y.widen :=
  (W.point_vertex P i).ob X Y

theorem arr_vertex_star (i) (f : (W.R P).Arr) (g : (N₀).Arr) :
    (W.vertex P i).arr (f ⋆[W.ract P] g) =
      (W.vertex P i).arr f * g.widen :=
  (W.point_vertex P i).arr f g

theorem cut_vertex_star (i) (U : (W.R P).Cut) (V : (N₀).Cut) :
    (W.vertex P i).cut (U ⋆[W.ract P] V) =
      (W.vertex P i).cut U * V.widen :=
  (W.point_vertex P i).cut U V

theorem point_neutralV (w) : (W.ract P).Point (W.neutralV P w) (N₀).idMap where
  arr f g := Arr.widen_injective (W.arr_vertex_star P (.tape w) f g)

theorem ob_neutralV_star (w) (X : (W.R P).Ob) (Y : (N₀).Ob) :
    (W.neutralV P w).ob (X ⋆[W.ract P] Y) =
      (W.neutralV P w).ob X * Y :=
  (W.point_neutralV P w).ob X Y

theorem arr_neutralV_star (w) (f : (W.R P).Arr) (g : (N₀).Arr) :
    (W.neutralV P w).arr (f ⋆[W.ract P] g) =
      (W.neutralV P w).arr f * g :=
  (W.point_neutralV P w).arr f g

theorem cut_neutralV_star (w) (U : (W.R P).Cut) (V : (N₀).Cut) :
    (W.neutralV P w).cut (U ⋆[W.ract P] V) =
      (W.neutralV P w).cut U * V :=
  (W.point_neutralV P w).cut U V

theorem point_gv (i) :
    (W.ract P).Point (W.gv P i) (W.η.comp (W.C.narrowIncl W.Neutral)) where
  arr f g := by
    change W.η.arr ((W.vertex P i).arr _) = W.η.arr ((W.vertex P i).arr f) * W.η.arr g.widen
    rwₒ [arr_vertex_star, Sheet.Map.arr_mul]

theorem ob_gv_star (i) (X : (W.R P).Ob) (Y : (N₀).Ob) :
    (W.gv P i).ob (X ⋆[W.ract P] Y) =
      (W.gv P i).ob X * W.η.ob Y.widen :=
  (W.point_gv P i).ob X Y

theorem arr_gv_star (i) (f : (W.R P).Arr) (g : (N₀).Arr) :
    (W.gv P i).arr (f ⋆[W.ract P] g) =
      (W.gv P i).arr f * W.η.arr g.widen :=
  (W.point_gv P i).arr f g

theorem cut_gv_star (i) (U : (W.R P).Cut) (V : (N₀).Cut) :
    (W.gv P i).cut (U ⋆[W.ract P] V) =
      (W.gv P i).cut U * W.η.cut V.widen :=
  (W.point_gv P i).cut U V

end OAI.NumberTheory.BSD.RADCOM.Coh

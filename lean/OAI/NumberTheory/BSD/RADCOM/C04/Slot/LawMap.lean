module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Relations
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.PathMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Operations on radial and raw RF tables

* Transport of path relations.
* Rewrite lemmas for operations (respecting abbreviations from Raw).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

variable {C D : Sheet} {P : GoodSet}

namespace RadialLaws

variable {X Y : C.Radial}

theorem plus (hx : X.RadialLaws P) (hy : Y.RadialLaws P) : (X ⊞ Y).RadialLaws P :=
  .of_models (hx.valid.plus hy.valid) fun _ h ↦
    (hx.models h).plus (hy.models h) hx.valid hy.valid

theorem zero (P : GoodSet) : (0 : C.Radial).RadialLaws P :=
  .of_models valid_zero fun _ _ ↦ models_zero _

theorem map (φ : C.Map D) [φ.Total] (hx : X.RadialLaws P) : (φ.table X).RadialLaws P :=
  .of_models (hx.valid.map φ) fun _ h ↦ (hx.models h).map φ hx.valid

theorem of_map (φ : C.Map D) [φ.Total] [φ.Faithful] (hx : X.Valid)
    (h : (φ.table X).RadialLaws P) : X.RadialLaws P :=
  .of_models hx fun _ hr ↦ (h.models hr).of_map φ hx

theorem right [C.Tensor] (hx : X.RadialLaws P) (Z : C.Ob) : (X.right Z).RadialLaws P :=
  hx.map Z.tensorRight

theorem left [C.Tensor] (hx : X.RadialLaws P) (Z : C.Ob) : (X.left Z).RadialLaws P :=
  hx.map Z.tensorLeft

end RadialLaws

namespace RFLaws

variable {X Y : C.RF}

theorem plus (hx : X.RFLaws P) (hy : Y.RFLaws P) : (X ⊞ Y).RFLaws P :=
  .of_models (hx.valid.plus hy.valid) fun _ h ↦
    (hx.models h).plus (hy.models h) hx.valid hy.valid

theorem zero (P : GoodSet) : (0 : C.RF).RFLaws P :=
  .of_models valid_zero fun _ _ ↦ models_zero _

theorem map (φ : C.Map D) [φ.Total] (hx : X.RFLaws P) : (φ.table X).RFLaws P :=
  .of_models (hx.valid.map φ) fun _ h ↦ (hx.models h).map φ hx.valid

theorem of_map (φ : C.Map D) [φ.Total] [φ.Faithful] (hx : X.Valid)
    (h : (φ.table X).RFLaws P) : X.RFLaws P :=
  .of_models hx fun _ hr ↦ (h.models hr).of_map φ hx

theorem right [C.Tensor] (hx : X.RFLaws P) (Z : C.Ob) : (X.right Z).RFLaws P :=
  hx.map Z.tensorRight

theorem left [C.Tensor] (hx : X.RFLaws P) (Z : C.Ob) : (X.left Z).RFLaws P :=
  hx.map Z.tensorLeft

end RFLaws

section
variable (X Y : C.Radial) (F G : C.RF)

theorem rad_plus (p u v) : (X ⊞ Y).rad p u v = X.rad p u v ⊞ Y.rad p u v := rfl

theorem tape_plus : (F ⊞ G).tape = F.tape ⊞ G.tape := rfl

theorem slot_plus (B) : (F ⊞ G).slot B = F.slot B ⊞ G.slot B := rfl

theorem eval_plus (B w) : (F ⊞ G).eval B w = F.eval B w ⊞ G.eval B w := rfl

theorem res_plus (B A w) : (F ⊞ G).res B A w = F.res B A w ⊞ G.res B A w := rfl

theorem S_plus (B w) : (F ⊞ G).S B w = F.S B w ⊞ G.S B w := rfl

theorem T_plus (w) : (F ⊞ G).T w = F.T w ⊞ G.T w := rfl

end

section
variable (φ : C.Map D) (X : C.Radial) (F : C.RF)

theorem rad_table (p u v) : (φ.table X).rad p u v = φ.arr (X.rad p u v) := rfl

theorem tape_table : (φ.table F).tape = φ.table F.tape := rfl

theorem slot_table (B) : (φ.table F).slot B = φ.table (F.slot B) := rfl

theorem eval_table (B w) : (φ.table F).eval B w = φ.arr (F.eval B w) := rfl

theorem res_table (B A w) : (φ.table F).res B A w = φ.arr (F.res B A w) := rfl

theorem S_table (B w) : (φ.table F).S B w = φ.ob (F.S B w) := rfl

theorem T_table (w) : (φ.table F).T w = φ.ob (F.T w) := rfl

end

section
variable [C.Tensor] (Z : C.Ob) (X : C.Radial) (F : C.RF)

theorem rad_right (p u v) : (X.right Z).rad p u v = X.rad p u v * Z.id := rfl

theorem tape_right : (F.right Z).tape = F.tape.right Z := rfl

theorem slot_right (B) : (F.right Z).slot B = (F.slot B).right Z := rfl

theorem eval_right (B w) : (F.right Z).eval B w = F.eval B w * Z.id := rfl

theorem res_right (B A w) : (F.right Z).res B A w = F.res B A w * Z.id := rfl

theorem S_right (B w) : (F.right Z).S B w = F.S B w * Z := rfl

theorem T_right (w) : (F.right Z).T w = F.T w * Z := rfl

end

section
variable [C.Tensor] (Z : C.Ob) (X : C.Radial) (F : C.RF)

theorem rad_left (p u v) : (X.left Z).rad p u v = Z.id * X.rad p u v := rfl

theorem tape_left : (F.left Z).tape = F.tape.left Z := rfl

theorem slot_left (B) : (F.left Z).slot B = (F.slot B).left Z := rfl

theorem eval_left (B w) : (F.left Z).eval B w = Z.id * F.eval B w := rfl

theorem res_left (B A w) : (F.left Z).res B A w = Z.id * F.res B A w := rfl

theorem S_left (B w) : (F.left Z).S B w = Z * F.S B w := rfl

theorem T_left (w) : (F.left Z).T w = Z * F.T w := rfl

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table

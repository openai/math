module

public import OAI.NumberTheory.BSD.C03.ExtD.Input
public import OAI.NumberTheory.BSD.C03.ExtD.CostTens
public import OAI.NumberTheory.BSD.Cat.Gen.TensorBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C03.ExtD.Pull

/-!
# Restriction of costs

Restrict costs after an exact rank-preserving functor to old cuts.
The basic laws, grid property, and variations restrict as well.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.BSD
open scoped OAI.NumberTheory.ShaFiniteness.AddSeed

variable {S : AddSeed} {G H : Stage} {x y x' y' : S.Obj}

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

variable [S.Tensor] [G.Tensor] [H.Tensor] (m : S.Model G) [m.Monoidal]
         (J : Stage.AddFun G H) [J.Monoidal]

private theorem postTens (x y : S.Obj) :
    (m.post J).tensIso x y = (J.mapIso (m.tensIso x y)).trans (J.tensIso ..) := rfl

theorem map_tensMap (f : m.obj x ⟶ₒ m.obj x') (g : m.obj y ⟶ₒ m.obj y') :
    J.map (m.tensMap f g) = (m.post J).tensMap (J.map f) (J.map g) := by
  apply (Obj.Hom.cancel_left ((m.post J).tensIso x' y').bijective.1).mp
  rw [(m.post J).tensIso_tensMap, m.postTens, Obj.Iso.trans_hom, Obj.Hom.assoc,
      J.mapIso_hom, ← J.map_comp, m.tensIso_tensMap, J.map_comp, ← Obj.Hom.assoc,
      J.tensIso_nat, Obj.Hom.assoc]
  rfl

theorem mapIso_tensMapIso (e : m.obj x ≅ₒ m.obj x') (f : m.obj y ≅ₒ m.obj y') :
    J.mapIso (m.tensMapIso e f) =
      (m.post J).tensMapIso (J.mapIso e) (J.mapIso f) :=
  Obj.Iso.ext_hom (m.map_tensMap J e.hom f.hom)

variable [G.TensorFlat] [G.TensorVol] [H.TensorFlat] [H.TensorVol] [J.Exact]

theorem cut_rect_box (U : (m.obj x).Cut) (V : (m.obj y).Cut) :
    J.cut ((m.rect x y).box U V) = ((m.post J).rect x y).box (J.cut U) (J.cut V) := by
  rw [m.rect_box, J.cut_map, J.cut_tens, ← J.mapIso_hom, J.mapIso_symm,
      (m.post J).rect_box, m.postTens, Obj.Iso.symm_trans, Obj.Iso.trans_hom,
      Obj.Hom.comp_map]

theorem cut_rect_left (x y : S.Obj) (U) :
    J.cut ((m.rect x y).left U) = ((m.post J).rect x y).left (J.cut U) := by
  rw [← Rect.box_top_right, m.cut_rect_box, J.cut_top, Rect.box_top_right]

theorem cut_rect_right (x y : S.Obj) (V) :
    J.cut ((m.rect x y).right V) = ((m.post J).rect x y).right (J.cut V) := by
  rw [← Rect.box_top_left, m.cut_rect_box, J.cut_top, Rect.box_top_left]

theorem cut_rect_cross (U : (m.obj x).Cut) (V : (m.obj y).Cut) :
    J.cut ((m.rect x y).cross U V) = ((m.post J).rect x y).cross (J.cut U) (J.cut V) := by
  rw [Rect.cross_eq_sup, J.cut_sup, m.cut_rect_left, m.cut_rect_right, Rect.cross_eq_sup]

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model

namespace OAI.NumberTheory.BSD.C03.ExtD.Costs

variable [G.Full] [H.Full] {m : S.Model G}
         (J : Stage.AddFun G H) [J.Exact] [J.Vol]
         (c : Costs (m.post J))

/-- Costs restricted to old cuts. -/
def restrict : Costs m :=
  c.pull (fun x => J.root (m.obj x)) (fun f => J.root_map (m.map f))

theorem restrict_reg (x : S.Obj) (U) :
    ((c.restrict J).d x).reg U ↔ (c.d x).reg (J.cut U) := by
  rw [← J.root_cut]
  rfl

theorem restrict_d (x : S.Obj) (U) :
    ((c.restrict J).d x).d U = (c.d x).d (J.cut U) := by
  rw [← J.root_cut]
  rfl

theorem restrict_var {e : m.obj x ≅ₒ m.obj y} {L} (h : c.Var x y (J.mapIso e) L) :
    (c.restrict J).Var x y e L :=
  c.pull_var _ (fun f => J.root_map (m.map f)) e (J.mapIso e) (J.root_map e.hom) h

variable [S.Tensor] [G.Tensor] [H.Tensor] [m.Monoidal] [J.Monoidal]

theorem restrict_stableVar {e : m.obj x ≅ₒ m.obj y} {L}
    (h : c.StableVar x y (J.mapIso e) L) :
    (c.restrict J).StableVar x y e L := by
  refine ⟨c.restrict_var J h.toVar, fun z => c.restrict_var J ?_⟩
  rw [m.mapIso_tensMapIso, J.mapIso_refl]
  exact h.tens z

variable [G.TensorFlat] [G.TensorVol] [H.TensorFlat] [H.TensorVol]

theorem restrict_grid (g : c.Grid) : (c.restrict J).Grid := by
  intro x y
  constructor <;> intro U V hU hV <;> rw [c.restrict_reg] at hU hV
  · rw [c.restrict_reg, m.cut_rect_box]
    exact (g x y).reg_box hU hV
  · rw [c.restrict_d, c.restrict_d, c.restrict_d, m.cut_rect_box,
        (g x y).d_box hU hV, J.len_cut, J.len_cut]
  · rw [c.restrict_d, c.restrict_d, c.restrict_d, c.restrict_d, m.cut_rect_cross,
        m.cut_rect_left, m.cut_rect_right, m.cut_rect_box]
    exact (g x y).d_cross hU hV

end OAI.NumberTheory.BSD.C03.ExtD.Costs

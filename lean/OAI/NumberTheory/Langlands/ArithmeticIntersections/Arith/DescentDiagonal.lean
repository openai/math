module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.WireSys.Shadow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-!
# Wire shadows on diagonal ultrapowers
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open WireSys

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]

lemma Map.Strong.neutral_mul_obj {m : Map R S} (h : m.Strong) (X Y : R.N) :
    S.nObj.map (h.neutral.mul X Y).hom =
      (m.tc.mul (R.nObj X) (R.nObj Y)).hom := by
  rfl

namespace Diagonal
variable {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S} {m : Map R S}
  (d : Diagonal p m) {X Y : R.N}

private theorem gen (f : Mor X Y) :
    (d.bridge (R.ofN X)).GenMor (d.bridge (R.ofN Y))
      (fun _ => R.nGen.map f)
      (S.nGen.map (d.strong.neutral.map f)) := by
  have h := (d.bridge (R.ofN X)).GenMor_mor (d.bridge (R.ofN Y)) (fun _ => R.nObj.map f)
  rw [d.mor] at h
  exact h


local notation "T" => S.wires.pull d.strong.neutral

private theorem rect
    {x : I → R.wires.pred X} {u : (T).pred X}
    {y : I → R.wires.pred Y} {v : (T).pred Y}
    (hx : (d.bridge _).Cut x u) (hy : (d.bridge _).Cut y v) :
    (d.bridge _).Cut (fun i => R.wires.ten.rect (x i) (y i)) ((T).ten.rect u v) := by
  rw [pull_rect, S.wires_rect]
  simp_rw [R.wires_rect]
  change (d.bridge ((R.ofN X).tensor (R.ofN Y))).Cut _ _
  rw [d.tensor]
  exact (hx.tensor hy).via _

def shadow : Shadow U (fun _ => R.wires) (T) where
  cut {X} := (d.bridge (R.ofN X)).Cut
  top := Bridge.Cut_top _
  bot := Bridge.Cut_bot _
  sup := Bridge.Cut.sup
  inf := Bridge.Cut.inf
  map f := (d.gen f).push
  pre f := (d.gen f).pull
  tendsto_rk := Bridge.Cut.tendsto_rk
  cyl Y {_} {_} {_} h := by
    have hr := d.rect (Y := Y) (y := fun _ => ⊤) (v := ⊤) h (Bridge.Cut_top _)
    simp_rw [TensorPP.rect_top] at hr
    exact hr

theorem shadow_cut (x : I → R.wires.pred X) (u : (T).pred X) :
    d.shadow.cut x u ↔ (d.bridge _).Cut x u := Iff.rfl

end Diagonal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Session
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Pull
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Roll cuts to target sessions
-/

namespace Session
open scoped Ac

variable {A B : Ac.{0}} [Tensor A] [Tensor B]
    [Abel B] [Measured B] [TensorMeasured B] [Serre.Available.{0}]
    {T : Store.{0}} {V : Stock B T} {v : V.F.Scales 1}
    {I : Type} {D : UFrame I} (p : Session D V v) (j : TFun A B)
    (X Y : A)

abbrev toDiag (D : UFrame I) (j : TFun A B) := j.seq (D.rankedDiagT B)

abbrev via := p.stock.pull (toDiag D j)


theorem via_map (f : Mor X Y) :
    (p.via j).F.map f =
      (Stack D V.C).map _ _ (fun _ => (V.pull j).F.map f) := by
  change p.stock.F.map ((D.rankedDiag B).map (j.map f)) = _
  rw [D.rankedDiag_map,p.raw]
  rfl

theorem via_mul :
    p.stock.F.map ((toDiag D j).mul X Y).hom =
      (Stack D V.C).map _ _ (fun _ => V.F.map (j.mul X Y).hom) := by
  change p.stock.F.map
    (((D.rankedDiagT B).mul (j X) (j Y)).hom ≫ₐ (D.rankedDiag B).map (j.mul X Y).hom) = _
  erw [D.rankedDiagT_mul,IsoA.refl_hom,Mor.aid_seq,D.rankedDiag_map,p.raw]
  rfl

theorem cyl_via (k : I → Sb ((V.pull j).F X)) :
    (p.via j).port.cyl Y ((Stack D V.C).sub _ k) =
      (Stack D V.C).sub _ (fun i => (V.pull j).port.cyl Y (k i)) := by
  change (p.stock.port.pull (toDiag D j)).cyl Y _ = _
  rw [p.stock.port.pull_cyl,p.via_mul]
  have h := p.cyl_sub (toDiag D j X) (toDiag D j Y) k
  refine (congrArg _ h).trans ?_
  erw [← ULPlan.sub_push]
  exact (Stack D V.C).sub_congr _ (fun _ => (V.port.pull_cyl j Y _).symm)

def cutUL [V.Sound] :
    WireSys.UL D (fun _ => V.sys.pull j) (p.via j).sys where
  cls {X} := (Stack D V.C).sub ((p.via j).F X)
  surj {X} := (Stack D V.C).sub_surjective ((p.via j).F X)
  tendsto_len {X} k := by
    change Filter.Tendsto (fun i =>
      (len _).sb (X := (V.pull j).F X) (k i) / V.port.W) _
        (nhds ((len _).sb (X := (p.via j).F X) _ / p.stock.port.W))
    simp only [Stock.Sound.unit,div_one]
    exact (D.ranked_transfers _).sb ((p.via j).F X) k
  cls_top {X} := (Stack D V.C).sub_top ((p.via j).F X)
  cls_bot {X} := (Stack D V.C).sub_bot ((p.via j).F X)
  cls_sup {X} := (Stack D V.C).sub_sup ((p.via j).F X)
  cls_inf {X} := (Stack D V.C).sub_inf ((p.via j).F X)
  cls_map {X Y} f k := by
    change _ = ((p.via j).F.map f).push _
    rw [p.via_map, ← ULPlan.sub_push]
    rfl
  cls_pre {X Y} f k := by
    change _ = ((p.via j).F.map f).pull _
    rw [p.via_map, ← ULPlan.sub_pull]
    rfl
  cls_cyl Y X k := (p.cyl_via j X Y k).symm

omit [Serre.Available] in
private theorem graph_ker {N C : Ac} [Abel C] (F : AF N C) {X Y}
    (f : Mor (F X) (F Y)) :
    F.graphSb f =
      (F.map bip.fst ≫ₐ f - F.map bip.snd).ker := by
  ext
  simp [sub_eq_zero]

variable [V.Sound]

theorem cls_move (m : I → T.Move) (k : I → (V.pull j).sys.pred X) :
    ((p.via j).ctrl.storage X).move (D.cls m) ((p.cutUL j).cls k) =
      (p.cutUL j).cls (fun i => ((V.pull j).ctrl.storage X).move (m i) (k i)) :=
  p.move_sub m (toDiag D j X) k

theorem cls_graph (f : I → (V.pull j).arr X Y) :
    (p.cutUL j).cls (fun i => (V.pull j).F.graphSb (f i)) =
      (p.via j).F.graphSb (p.roll (toDiag D j X) (toDiag D j Y) f) := by
  simp only [graph_ker]
  change (Stack D V.C).sub ((p.via j).F (bip X Y)) _ = _
  unfold roll
  erw [via_map,via_map,← ULPlan.map_seq, ← ULPlan.map_sub, ← ULPlan.sub_ker]

end Session
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

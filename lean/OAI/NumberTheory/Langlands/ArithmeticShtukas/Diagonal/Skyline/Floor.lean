module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Transfer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score.ScoreVoice
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Horizontal records
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  {G H : Stock K S} {t : Tie G H} {O : Orchestra σ G H} {s : Stage σ S}
variable (p : s.Score O.motif)

def floor : s.Floor H.F where
  hmat X Y f := p.play X Y fun i => O.ho (f i)

section
variable (tie : t.Laws) (ho : O.Laws t)
include tie ho

theorem move_ho {X Y} (f : H.arr X Y) (m : S.Move) :
    O.ho (H.stored.move m f) = O.stored.move m (O.ho f) := by
  apply ho.inj
  rw [ho.horizontal, ho.move, ho.horizontal]
  apply G.F.graphSb_inj.mp
  rw [← G.ctrl.move_graph, ← t.inc.graph, ← t.inc.graph,
    ← tie.move_inc, H.ctrl.move_graph]

variable [Wires.ExtensionKit.{0,0}]
variable {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
  {v : O.motif.Voice B F}

theorem floor_laws [H.Sound] (hw : w.Laws t) (sings : O.Sings w v) :
    (floor p).Laws H.stored where
  wire {X Y} f := by
    refine Eq.trans (congrArg (p.play X Y) ?_) (p.map f)
    funext i
    apply ho.inj
    dsimp only [Library.motif]
    rw [ho.horizontal, ho.map, t.inc.map_map]
  seq X Y Z f g := by
    refine Eq.trans (congrArg (p.play X Z) ?_)
      (p.seq X Y Z (fun i => O.ho (f i)) (fun i => O.ho (g i)))
    funext i
    apply ho.inj
    dsimp only [Library.motif]
    rw [ho.seq, ho.horizontal, ho.horizontal, ho.horizontal, t.inc.map_seq]
  add X Y f g := by
    refine Eq.trans (congrArg (p.play X Y) ?_)
      (p.add X Y (fun i => O.ho (f i)) (fun i => O.ho (g i)))
    funext i
    apply ho.inj
    dsimp only [Library.motif]
    rw [ho.add, ho.horizontal, ho.horizontal, ho.horizontal]
    exact t.inc.hom.mapWire_add _ _
  whisker X Y f Z := by
    refine Eq.trans (congrArg (p.play (X ⊗ₒ Z) (Y ⊗ₒ Z)) ?_)
      (p.wr X Y (fun i => O.ho (f i)) Z)
    funext i
    apply ho.inj
    dsimp only [Library.motif]
    rw [ho.wr, ho.horizontal, ho.horizontal, t.inc.map_wr]
  rk X Y f d := (p.crk X Y (fun i => O.ho (f i)) d).congr fun i =>
    cost_ho ho sings hw (f i) d
  move X Y f m := by
    refine Eq.trans (congrArg (p.play X Y) ?_) (p.move X Y (fun i => O.ho (f i)) m)
    funext i
    exact move_ho tie ho _ _

end

variable [Serre.Available.{0}] [Brew]

theorem respects : p.replay.Respects (floor p) :=
  fun X Y f => p.replay_mat X Y (fun i => O.ho (f i))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

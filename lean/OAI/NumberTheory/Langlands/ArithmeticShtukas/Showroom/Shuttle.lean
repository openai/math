module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Downstairs
import OAI.NumberTheory.Langlands.GraphSquare

/-! # A frame that also handles center arrows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  {I : Type} {B : Cloud} [B.Central] {U : UFrame I}

section

variable {A : Cloud} [A.Central] (S : Stage A) (d : ℝ) {X Y Z : A.N}

omit [Serre.Available] [Brew]

abbrev Stage.graph (f : Mid A X Y) : S.Cut d (bip X Y) :=
  (eval S.F d).graphSb (S.edge d f)

lemma Stage.edge_wire (u : Mor X Y) :
    S.edge d (A.intoCenter.F.map u) = (eval S.F d).map u :=
  congrArg (win d).map (S.door.lift.wire u)

lemma Stage.edge_seq (f : Mid A X Y) (g : Mid A Y Z) :
    S.edge d (f ≫ₐ g) = S.edge d f ≫ₐ S.edge d g :=
  (eval S.door.recenter d).map_seq f g

lemma Stage.edge_add (f g : Mid A X Y) :
    S.edge d (f + g) = S.edge d f + S.edge d g :=
  (eval S.door.recenter d).map_add f g

lemma Stage.graph_range (f : Mid A X Y) :
    S.graph d f =
      (S.edge d (A.intoCenter.F.map bip.inl + f ≫ₐ A.intoCenter.F.map bip.inr)).range := by
  rw [S.edge_add, S.edge_seq, S.edge_wire, S.edge_wire]
  exact AF.graphSb_eq_range _ _

end

structure Shuttle (R : Stage B.op) (U : UFrame I) where
  ends : Stage (loft B U)
  frame : Frame ends R U (room B U)
  full : R.Full
  pair {d} (hd : 0 < d) {X} {u : Raw R (room B U) d X} {p : FloorSub B U d X}
    (h : ∀ i, R.door.Pair hd (u i) (p i)) :
    ends.door.Pair hd (frame.stitch u) (sendSub B U d X p)

namespace Shuttle

variable {R : Stage B.op} (s : Shuttle R U) {d : ℝ} (hd : 0 < d)
  {X Y : (loft B U).N} (f : FloorMid B U X Y)

include hd

lemma push (u : Raw R (room B U) d X) :
    s.frame.stitch (fun i => (R.edge d (f i)).push (u i)) =
      (s.ends.edge d (send B U X Y f)).push (s.frame.stitch u) := by
  have h i := (s.full hd (u i)).pair
  refine Door.Pair.eq (s.pair hd fun i => (R.door.arrow_decode (f i) hd).push (h i))
    ((s.ends.door.arrow_decode _ hd).push (s.pair hd h)) |>.mp ?_
  exact sendSub_push B U X Y (fun i => B.op.R.stored.coeArrow (f i)) d _

lemma pull (u : Raw R (room B U) d Y) :
    s.frame.stitch (fun i => (R.edge d (f i)).pull (u i)) =
      (s.ends.edge d (send B U X Y f)).pull (s.frame.stitch u) := by
  have h i := (s.full hd (u i)).pair
  refine Door.Pair.eq (s.pair hd fun i => (R.door.arrow_decode (f i) hd).pull (h i))
    ((s.ends.door.arrow_decode _ hd).pull (s.pair hd h)) |>.mp ?_
  exact sendSub_pull B U X Y (fun i => B.op.R.stored.coeArrow (f i)) d _


lemma range :
    s.frame.stitch (fun i => (R.edge d (f i)).range) =
      (s.ends.edge d (send B U X Y f)).range := by
  rw [← Mor.push_top,← s.frame.top,← s.push hd]
  exact congrArg s.frame.stitch (funext fun _ => (Mor.push_top _).symm)

lemma ker :
    s.frame.stitch (fun i => (R.edge d (f i)).ker) =
      (s.ends.edge d (send B U X Y f)).ker := by
  rw [← Mor.pull_bot,← s.frame.bot,← s.pull hd]
  exact congrArg s.frame.stitch (funext fun _ => (Mor.pull_bot _).symm)

lemma graph :
    s.frame.stitch (X := bip X Y) (fun i => R.graph d (f i)) =
      s.ends.graph d (send B U X Y f) := by
  rw [s.ends.graph_range,← send_wire,← send_wire,← send_seq,← send_add,← s.range hd]
  exact congrArg s.frame.stitch (funext fun i => R.graph_range d (f i))

end Shuttle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

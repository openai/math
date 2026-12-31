module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Shuttle
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows

/-!
# A sight on a display

A specialization out of a minus display stage. Typically reindex
then visit an endpoint. This is a convenient interface for the
gear side (the minus, passive, centered system).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  {I : Type} {B : Cloud} [B.Central] {U : UFrame I} [Blend]
open Display
variable {M J : Type} {V : UFrame M} {D : DiskChart} {S : Slots B D V} {a : Band D}
  {W : UFrame J} {A : Rig S a U}

abbrev route (B : Cloud) [B.Central] (r : W.Reindex U) :
    TFun (loft B U).N (loft B W).N :=
  (r.brook fun _ => B).F.op

set_option backward.isDefEq.respectTransparency.types false in
structure Sight (T : Stage A.actor.op) (R : Stage B.op) (r : W.Reindex U)
    extends Shuttle R W where
  wash : Door.Wash T.door ends.door (route B r)

abbrev Via (R : Stage B.op) (r : W.Reindex U) (d) (X) :=
  Raw R (room B W) d (route B r X)

abbrev ViaMat (B : Cloud) [B.Central] (r : W.Reindex U) (X Y) :=
  FloorMat B W (route B r X) (route B r Y)

abbrev ViaMid (B : Cloud) [B.Central] (r : W.Reindex U) (X Y) :=
  FloorMid B W (route B r X) (route B r Y)

abbrev midMat {C : Cloud} {X Y} (f : Mid C X Y) : C.W.Mat X Y :=
  C.R.stored.coeArrow f

abbrev stepMid {C : Cloud} {X Y} (d : ℝ) (f : Mid C X Y) :
    Mor (C.W.eval d X) (C.W.eval d Y) :=
  C.W.coeff (midMat f) d

section
variable {C : Cloud} [C.Central] (R : Stage C)
  {d : ℝ} (hd : 0 < d) {X Y : C.N} (f : Mid C X Y)

omit [Serre.Available] [Brew] [Blend]

lemma Stage.arrow :
    R.door.Arrow hd (R.edge d f) (stepMid d f) :=
  R.door.arrow_decode f hd

lemma Stage.graph_pair :
    R.door.Pair hd (R.graph d f) ((C.W.eval d).graphSb (stepMid d f)) :=
  R.arrow hd f

lemma Stage.range_pair :
    R.door.Pair hd (R.edge d f).range (stepMid d f).range := by
  rw [← Mor.push_top,← Mor.push_top]
  exact (R.arrow hd f).push (R.door.top hd _)

lemma Stage.ker_pair :
    R.door.Pair hd (R.edge d f).ker (stepMid d f).ker := by
  rw [← Mor.pull_bot,← Mor.pull_bot]
  exact (R.arrow hd f).pull (R.door.bot hd _)

end

namespace Sight

variable {T : Stage A.actor.op} {R : Stage B.op} {r : W.Reindex U}
  (q : Sight T R r)
  {d : ℝ} {X Y Z : A.actor.op.N}

/-- A passive cut claims recognition and a particular raw representative here. -/
structure Matches (hd : 0 < d) (u : T.Cut d X) (us : Via R r d X) : Prop where
  on : T.door.On hd u
  eq : q.wash.wash hd u = q.frame.stitch us

def MatchesMat (d : ℝ) (f : A.actor.op.W.Mat X Y) (fs : ViaMat B r X Y) : Prop :=
  q.wash.s.Rel d (A.actor.op.W.coeff f d)
    ((loft B W).W.coeff (sendMat B W (route B r X) (route B r Y) fs) d)

/-- For positive width this is equivalent to matching passive graphs. -/
def MatchesArrow (d : ℝ) (f : Mid A.actor.op X Y) (fs : ViaMid B r X Y) : Prop :=
  q.MatchesMat d (midMat f) (fun j => midMat (fs j))

lemma matchesArrow_rel (d : ℝ) (f : Mid A.actor.op X Y) (fs : ViaMid B r X Y) :
    q.MatchesArrow d f fs ↔
      q.wash.s.Rel d (stepMid d f)
        (stepMid d (send B W (route B r X) (route B r Y) fs)) :=
  Iff.rfl

lemma matches_pair_iff {hd : 0 < d} {u : T.Cut d X} {p} (h : T.door.Pair hd u p)
    {us : Via R r d X} {ps} (k : q.ends.door.Pair hd (q.frame.stitch us) ps) :
    q.Matches hd u us ↔ q.wash.s.sp p = ps :=
  Iff.trans ⟨Matches.eq, fun g => ⟨h.on,g⟩⟩ ((q.wash.pair h).eq k).symm

lemma matchesArrow_graph (hd : 0 < d) (f : Mid A.actor.op X Y) (fs : ViaMid B r X Y) :
    q.MatchesArrow d f fs ↔ q.Matches hd (T.graph d f) (fun j => R.graph d (fs j)) := by
  have h := q.ends.graph_pair hd (send B W (route B r X) (route B r Y) fs)
  rw [← q.toShuttle.graph hd] at h
  exact (q.matches_pair_iff (T.graph_pair hd f) h).symm

variable {q} {f : Mid A.actor.op X Y} {fs : ViaMid B r X Y}

lemma MatchesArrow.rel (h : q.MatchesArrow d f fs) :
    q.wash.s.Rel d (stepMid d f)
      (stepMid d (send B W (route B r X) (route B r Y) fs)) :=
  h

lemma MatchesArrow.range (h : q.MatchesArrow d f fs) (hd : 0 < d) :
    q.Matches hd (T.edge d f).range (fun j => (R.edge d (fs j)).range) ↔
      q.wash.s.Covers d (stepMid d f) := by
  have k := q.ends.range_pair hd (send B W (route B r X) (route B r Y) fs)
  rw [← q.toShuttle.range hd] at k
  rw [h.rel.covers_iff_range, q.matches_pair_iff (T.range_pair hd f) k, eq_comm]

lemma MatchesArrow.ker (h : q.MatchesArrow d f fs) (hd : 0 < d) :
    q.Matches hd (T.edge d f).ker (fun j => (R.edge d (fs j)).ker) ↔
      q.wash.s.Covers d (stepMid d f) := by
  have k := q.ends.ker_pair hd (send B W (route B r X) (route B r Y) fs)
  rw [← q.toShuttle.ker hd] at k
  rw [h.rel.covers_iff_ker, q.matches_pair_iff (T.ker_pair hd f) k, eq_comm]

end Sight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

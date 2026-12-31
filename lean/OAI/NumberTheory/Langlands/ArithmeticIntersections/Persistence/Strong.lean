module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagLoc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GenericLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.LMS.Bend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.HorizonRange
import OAI.NumberTheory.Langlands.LMS.Sections.Good.SectionNorm

/-! # The actual strong extension comparison -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith

variable {I : Type} {U : UFrame I}

section
variable {R S : Arith} [LengthComplete R.G] [LengthComplete S.G]
    {p : Passage U (fun _ => R) S} {m : Map R S} (d : Diagonal p m)

lemma Levels.compare {A B} {q : RowBridge p (fun _ => A) B}
    {x : R.generic A} {y : S.generic B} (h : Levels q (fun _ => x) y) :
    S.generic.act (d.compare q) (m.generic x) = y := by
  apply B.toScore.injective
  ext t : 2
  rw [Row.toScore_act, Map.generic_toScore, IsoA.ge_score, AF.Scales.ge_score]
  have k := (d.cut A.bdl ((A.toScore x).ge t)).via ((d.row A).comp q)
  erw [(d.row A).via_comp] at k
  exact k.unique (h t)

end

namespace Portable.Transfer

variable [HaveSun] {A B : Base} [Full A.R] [Full B.R]
    {r : Base.Relay U (fun _ => A) B} {m : Map A.R B.R}
    {T T' : PlaceTower} {P : Portable A T} {Q : Portable B T'}
    (t : Transfer r (fun _ => P) Q)
    (d : Diagonal r.p m)

open PhysSG

def frame := t.junction.compare d

variable (w : PosReal)

theorem line_map (L a) :
    B.R.generic.act ((t.frame d).app (slot w L))
      (m.generic ((P.run w).line L a)) =
      (Q.run w).line L a :=
  (t.line w L a).compare d

theorem shot_map (j) :
    B.R.generic.act ((t.frame d).app (slot w _))
      (m.generic ((P.run w).shot j)) =
      (Q.run w).shot j :=
  (t.shot w j).compare d

variable (p : Nat.Primes) (h : m.place (A.prime p) = B.prime p)

def send {L} (x : (A.prime p).system (P.row w L)) :
    (B.prime p).system (Q.row w L) :=
  (B.prime p).system.act ((t.frame d).app (slot w L)) (m.loc h x)

variable [GoodModelAPI]

theorem sample_map (j : Meters.Physical.samples.Name p) :
    t.send d w p h ((P.run w).sample j) = (Q.run w).sample j :=
  (d.compare_loc (r.prime p) h _ _).agree (t.sample w p j).loc (.of_forall fun _ => rfl)
variable (hp : P.Correct)
include hp

theorem send_regular {L x} (hx : (P.states w p).Regular (A := L) x) :
    (Q.states w p).Regular (t.send d w p h x) := by
  obtain ⟨M,hM⟩ := ((hp.states w p).good_regular hx).bound_norm
  obtain ⟨y,hy,g⟩ := (t.regular w p L).1 (fun _ => x) ⟨fun _ => hx,M,fun _ => hM⟩
  rw [show t.send d w p h x = y from
    (d.compare_loc _ h _ x).agree g.loc (.of_forall fun _ => rfl)]
  exact hy

variable [Unique I] [LMS.DichotomyAPI.{0}] [EvalExtreme]

/-- Through a strong extension: exactly transport all regular states. -/
theorem image_regular (hq : Q.Correct) (L) :
    (t.send d w p h) '' {x | (P.states w p).Regular (A := L) x} =
      {y | (Q.states w p).Regular y} := by
  let F := t.send d w p h (L := L)
  have i : Isometry F := Isometry.of_dist_eq fun x y =>
    ((B.prime p).system.dist_act _ _ _).trans ((m.loc h).dist_map x y)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩; exact t.send_regular d w p h hp hx
  intro y hy
  have g : y ∈ F '' {x | (P.states w p).Integrated x} := by
    rw [(hp.states w p).integrated]
    refine closure_minimal ?_ (i.isClosedEmbedding.isClosedMap _ isClosed_closure)
      ((t.regular w p L).2 hy)
    rintro _ ⟨x,⟨hx,_⟩,l⟩
    exact ⟨x default,subset_closure (hx default),(d.compare_loc _ h _ _).agree l.loc
      (.of_forall fun j => congrArg x (Subsingleton.elim _ _))⟩
  obtain ⟨x,hx,rfl⟩ := g
  obtain ⟨_,M,hM⟩ := ((hq.states w p).regular_iff _).mp hy
  refine ⟨x,((hp.states w p).regular_iff _).mpr ⟨hx,M,?_⟩,rfl⟩
  have (e : (A.prime p).Eval) := e.pure
  have (e : (B.prime p).Eval) := e.pure
  exact ((m.loc h).ae_bound_iff
    (A.prime p).sections.toDisintegration (B.prime p).sections.toDisintegration
    ((t.frame d).app (slot w L)) x M).mpr hM

end Portable.Transfer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence


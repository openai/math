module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Link

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Theater

variable (t r)

abbrev sourcePile := t.fountain (t.S r)

/-- Gate base input, displayed diagonally at the ordinary layer. -/
def twin : Pile t r (t.Pair r) where
  packet := (t.sourcePile r).packet.map (fun x i => (x i,x i))
    (fun _ _ h => funext fun i => congrArg Prod.fst (congrFun h i))
  tone := by
    rintro i (z|z) <;> exact (t.sourcePile r).tone i z

lemma twin_e : (t.twin r).e = (t.S r).vol := t.fountain_e (t.S r)
lemma twin_cost : (t.twin r).ht = 0 := t.fountain_ht (t.S r)

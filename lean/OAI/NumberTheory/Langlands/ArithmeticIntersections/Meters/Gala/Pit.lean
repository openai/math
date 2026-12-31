module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState

/-!
# Pit: joint criterion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Reel Node Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {p : E} {S : StudyOf p} {V : Region p}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

namespace Gala

/-- The seats at one prime and one domain. -/
structure Pit (g : Gala B E) (s : Story.Schedule) (T : PlaceTower) (a : Archive B)
    (p : E) (S : StudyOf p) (V : Region p) where
  hg : g.Valid s T a
  hv : S.Domain V
  cue (j : g.d.Step p) : g.d.Cues a S V j.n j.ω

namespace Pit

open Jensen

variable (q : g.Pit s T a p S V) (e : (g.A.prime p).Eval)

include q in
lemma ready : g.d.Ready := q.hg.venue.booth.press.ready

abbrev gens (j : g.d.Step p) : Rack.Gens j.src (Ground p) :=
  (q.cue j).gens

/-- All motions with tame target, harmonic rank and finance. -/
def guests : Rack.Gens e.system (Ground p) :=
  fun _ => { x | TameOn V x ∧ HarmOn V (fun z => rk (x z)) ∧
    (g.t.read p e).flue.Finances V q.gens x }

/-- A marking consists of guests. -/
def Hosts (m : Marking g.A) : Prop := m p e S V ≤ q.guests e

lemma union {m m' : Marking g.A} (h : q.Hosts e m) (k : q.Hosts e m') :
    q.Hosts e (m ⊔ m') := sup_le h k

lemma iUnion {I : Sort*} {m : I → Marking g.A} (h : ∀ i, q.Hosts e (m i)) :
    q.Hosts e (⨆ i, m i) := by

  simp only [Hosts, iSup_apply]
  exact iSup_le h

lemma joint [DebtTransfer.{0,0,0,0,0,0}] [IsAlgClosed (Ground p)]
    (conv : e.system.Convolution) {m} (h : q.Hosts e m) :
    On e.system V (m p e S V) := by
  let r := g.t.read p e
  have legal : r.flue.Legal := ⟨r.gap, r.shift, r.inf, r.mul⟩
  refine DebtTransfer.on conv legal q.hv.isOpen (g := q.gens) ?_
    (fun _ _ hx => (h _ hx).1) (fun _ _ hx => (h _ hx).2.1)
    (fun _ _ hx => (h _ hx).2.2)
  exact .of_forall fun j => ⟨(q.ready.shines j.m j.n j.ω).pure, (q.cue j).joint⟩

end Pit

lemma joint_of_hosts [CueAPI] [Jensen.DebtTransfer.{0,0,0,0,0,0}] [IsAlgClosed (Ground p)]
    [EvalExtreme] [LMS.DichotomyAPI.{0}] (conv : LMS.ConvolutionAPI.{0})
    (hg : g.Valid s T a) {m : Marking g.A}
    (h : ∀ {S V} (q : g.Pit s T a p S V) (e), q.Hosts e m) :
    m.JointAt p := by
  intro e S V hv
  let q : g.Pit s T a p S V := ⟨hg, hv, fun j =>
    (CueAPI.cues hg.venue.booth.press.ready hg.host hv _ _).some⟩
  exact q.joint e ((conv _).mpr e.pure) (h q e)

end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


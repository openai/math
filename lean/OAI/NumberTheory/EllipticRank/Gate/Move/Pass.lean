module
public import OAI.NumberTheory.EllipticRank.Gate.Move.Tune
public import OAI.NumberTheory.EllipticRank.Gate.Cert.Use
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Path

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Housing Apex.Drum
variable (t : Theater) (r : Shard)

/-- Translate fuel. One digit per physical row. -/
abbrev Oil := Unit → t.RowLabel r → Dig

def refinery : Station t.C (t.Oil r) :=
  fuel (t.space r) (t.hopAct (t.S r)) Unit

lemma refinery_height : (t.lab r).ht (t.refinery r) = 0 := by
  rw [Env.ht, show (t.refinery r).ready.ht = 0 from (fuel_open (t.space r) (t.hopAct (t.S r)) Unit).height]
  simp

/-- Seat providing translator fuel. -/
abbrev Motor := (t.lab r).Seat (t.refinery r)

variable {r} (w : t.Motor r) {a : Shape (t.g r)}

abbrev gas (i : t.RowLabel r) : t.Ω r → Dig := fun u => w.sym u () i

lemma gas_typed (i : t.RowLabel r) : Typed (t.fuelSite i.2) (t.gas w i) :=
  fuel_typed (E := t.space r) (A := t.hopAct (t.S r)) w () i

/-- Hop operator on an input; drops last input row instead of wrapping. -/
def pass (a : Shape (t.g r)) (f : t.Ω r → a.Label) (u : t.Ω r) : a.Label :=
  (t.see a).symm fun x =>
    if x.1.2 = 0 then 0
    else beam (t.air a x) (t.ear a (t.prevWire a x) f) (t.gas w x.1) u

variable {t}
variable {f g : t.Ω r → a.Label}

lemma pass_ear (x) :
    t.ear a x (t.pass w a f) =
    if x.1.2 = 0 then 0 else beam (t.air a x) (t.ear a (t.prevWire a x) f) (t.gas w x.1) := by
  funext
  unfold ear pass
  rw [AddEquiv.apply_symm_apply]
  split <;> rfl

lemma Tune.pass (h : t.Tune a f) : t.Tune a (t.pass w a f) := by
  intro x
  rw [pass_ear]
  split
  · exact .zero
  · exact beam.typed _ (h.color _) (t.gas_typed w _).color

lemma pass_live (h : t.Tune a f) {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (l : τ.Live G f) (m : τ.Live G w.sym) :
    τ.Live G (t.pass w a f) := by
  refine ear_live fun x => ?_
  rw [pass_ear]
  split
  · exact live_zero
  · exact beam.live _ (h.color _) (t.gas_typed w _).color (live_ear l _) (m.map fun y => y () x.1)

lemma pass_add (h : t.Tune a f) (j : t.Tune a g) :
    Agree (t.pass w a (f+g)) (t.pass w a f + t.pass w a g) := by
  refine ear_agree fun x => ?_
  rw [pass_ear,ear_add,ear_add,pass_ear,pass_ear]
  split
  · rw [add_zero]
  · exact beam.add _ (h.color _) (j.color _) (t.gas_typed w _).color

lemma pass_perm (π : (t.lab r).Perm) :
    t.pass (w.perm π) a (f ∘ π.act) = t.pass w a f ∘ π.act := by
  funext u
  unfold pass
  rw [Function.comp_apply]
  congr 1
  funext x
  split
  · rfl
  · exact congrFun (proj_perm (t.air a x)
      (t.ear a (t.prevWire a x) f * lamp t.k (t.gas w x.1)) π).symm u

/-- Translation commutes with wiring, up to agreement. -/
lemma pass_map (h : t.Tune a f) {b : Shape (t.g r)} (e : a.Hom b) :
    Agree (t.pass w b (fun u j => e (f u j))) (fun u j => e (t.pass w a f u j)) := by
  refine ear_agree fun x => ?_
  rw [pass_ear,ear_map,ear_map]
  have ty := (t.gas_typed w x.1).color
  split
  next he =>
    let := Fintype.ofFinite (Fiber a (b.cell x.2))
    rw [finsum_eq_sum_of_fintype]
    refine Agree.of_eq (Finset.sum_eq_zero fun z _ => ?_).symm
    rw [pass_ear,ite_eq_left he]
    funext; simp
  next he =>
    refine (beam.fin _ (fun z : Fiber a (b.cell x.2) => (h.color (t.prevWire a (x.1,z))).map (cf e x.2 z * ·)) ty).trans ?_
    refine agree_fin fun z => ?_
    rw [pass_ear,ite_eq_right he, show t.air a (x.1,z) = t.air b x from congrArg (t.site x.1.2) z.2]
    exact beam.mul _ (h.color _) ty _

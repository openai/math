module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Wash
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Readout
public import OAI.NumberTheory.RankCircuits.Flow.Rank
import OAI.NumberTheory.RankCircuits.DeskTheory.Current

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open DeskTheory
namespace Production
variable (P : Production) {R S T : P.Shape} (x : P.Ore R)

/-- A physical tap row: attend and have good reveal-kernel data
for f. See `Backrow`, `Feedback` for use with pins. -/
structure StepsTo (f : R.Hom S) (d : P.Row x) : Prop where
  attends : P.Attends x d
  off : d.Vanish (P.hear x f)
  pays : d.H (P.hear x f) = 0
  dom : d.ctx.Dom id (P.floor x) id
  eq : d.e + (P.floor x).ent (P.hear x f) = (P.floor x).ent id

theorem steps [Laws P.theater.P] (f : R.Hom S) :
    ∃ d, P.StepsTo x f d := by
  have : Grading P.script.P := (‹Laws P.theater.P›).toGrading
  obtain ⟨a,h⟩ := Grading.merge (P.floor x)
  obtain ⟨k,_,t,_⟩ := Grading.reveal a (P.hear x f)
  refine ⟨k, fun i => ?_, t.vanish, t.trivial,
    t.dom.trans (h.dom id), ?_⟩
  · exact (h.carry i).trans (t.carry.comp ((P.floor x).sym i))
  · rw [t.e, ←h.H, ←h.H, sub_add_cancel]

/-- Normalized sum-signal entropy (doubling test). -/
def crowd :=
  ((P.floor x).prod (P.floor x)).ent (fun a => P.call x a.1 + P.call x a.2) / P.stage.E P.shard

/-- Normalized hearing cost at a desk. -/
def tOh (d : P.Row x) (g : R.Hom T) :=
  d.H (P.hear x g) / P.stage.E P.shard

variable {P x} [Laws P.theater.P] {f : R.Hom S} {d : P.Row x}

/-- Increment of bundle entropy on going from f to (f,g) is controlled by the doubling
 defect on the bundle plus g cost at the desk. Key to `Feedback`. -/
theorem StepsTo.bounds (h : P.StepsTo x f d) (g : R.Hom T) :
    P.heardEnt x LinearMap.id +
      P.heardEnt x (show R.Hom (Gems.Shape.prod S T) from f.prod g)
      ≤ P.heardEnt x f + P.crowd x + P.tOh x d g := by
  have : Flow.Laws P.script.P.flow := DeskTheory.Proof.Kit.flow_laws P.script.kit
  simp only [heardEnt,crowd,tOh,←add_div]
  apply div_le_div_of_nonneg_right _ (P.stage.E_pos _).le
  change (P.floor x).ent (P.call x) + _ ≤ _
  rw [show (P.floor x).ent (P.call x) = (P.floor x).ent id
      from (P.floor x).ent_comp_eq (P.call_injective x) id,
      ←h.eq, add_comm (Desk.e d), add_assoc, add_assoc]
  apply add_le_add le_rfl
  have low := Flow.Deck.ent_change
    (Flow.Deck.mk d.ctx 0 (P.call x))
    (Flow.Deck.mk (P.floor x) 0 (P.call x))
    (show R.Label →+ (Gems.Shape.prod S T).Label from {
      toFun a i := f.prod g (a i)
      map_zero' := by funext; simp
      map_add' _ _ := by funext; simp })
  simp only [Flow.Deck.map_mk, Flow.Deck.add_mk, Flow.Deck.ent_mk] at low

  rw [show d.e = d.ctx.ent (P.call x)
      from (d.ctx.ent_comp_eq (P.call_injective x) id).symm]
  apply low.trans
  apply add_le_add
  · exact h.dom.2 _ (fun a b => P.call x a + P.call x b)
  · apply (d.ctx.ent_comp_le (fun c : S.Label × T.Label => fun i => (c.1 i,c.2 i))
      (fun a => (P.hear x f a,P.hear x g a))).trans
    simpa only [show d.ctx.ent (P.hear x f) = 0 from h.pays, zero_add]
      using d.ctx.ent_pair_le (P.hear x f) (P.hear x g)

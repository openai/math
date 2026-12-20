module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.SampleGoal
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Camp
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Concert

/-!
# Graph sample task, specialized to concerts
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.CT.Concert

open Tape Stamp

open scoped OAI.NumberTheory.RankCircuits

lemma hasSample [Graph.SampleGoal] {F M A} {c : Camp F M A}
    {τ : Type} {D : Decor τ} (t : Concert (c.venue D))
    (G : Grammar (world F M A)) (h : G.TakesPaid) :
    Graph.HasSample F (fun v : Local F A => fun x => ‖v.val.2 x‖)
      (fun a : c.rhythm.outer.Beat => a.v) (c.rhythm.outer.zoom (t.U.room G)) :=
  let := t.works
  Graph.SampleGoal.get (w := (c.venue D).w) t.U G (fun a => ⟨_, _, t.tested a⟩)
    (M := M) (σ := fun _ v => v.val.2) {
      u _ _ := rfl
      cost := world_cost F M A
      paid := h
    }

end OAI.NumberTheory.BSD.RADCOM.CT.Concert

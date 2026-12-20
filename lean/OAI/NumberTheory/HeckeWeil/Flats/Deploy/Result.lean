module

public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Divide

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale
namespace Theater

variable {c : Scale} (t : c.Tasks)

@[oom_inline] abbrev Tickets := Bits t.bits × Tree c t.n

@[wire_rule] def issue {n : ℕ} (k : c.Keypad) (r : c.Roster n) (x : Tree c n) : Option c.Cmd :=
  let a := assign r x
  let l := pack r a.2
  if a.1 ∧ l.1 then some (compile r l.2 k) else none

@[wire_rule] def mapTickets (k : c.Keypad) (v : Option (Tickets t)) : Option c.Cmd :=
  if hv : v.isSome then
    let p := v.get hv
    let r := t.plan p.1
    if h : r.isSome then issue k (r.get h) p.2 else none
  else none

/-- Plan sums over task plan bits and bisection transcript. -/
def schedule (k : c.Keypad) : c.Plan where
  bits := width (Tickets t)
  small := by oom
  cmd v := mapTickets t k (dec le_rfl v)
  gates := by
    wire [assign_gates t.small, pack_gates t.small, compile_gates k t.small, t.gates]
    oom

lemma schedule_eval {k : c.Keypad} (hk : k.Opens t.dictionary)
    {w : c.Worker} (hw : Presents w) (y : c.Exterior) :
    t.eval y = (schedule t k).eval w y := by
  symm
  let perform := fun d : c.Cmd => d.eval w y
  refine (sum_dec le_rfl (fun v => (mapTickets t k v).elim 0 perform) rfl).trans ?_
  rw [Fintype.sum_prod_type]
  unfold Tasks.eval
  refine sum_congr rfl (fun b _ => ?_)
  cases e : t.plan b with
  | none => simp [mapTickets, e]
  | some r =>
    simp only [mapTickets, Option.isSome_some, dite_true, Option.get_some, e, Option.elim_some]
    obtain ⟨x, hx, ux⟩ := assign_unique r
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp only [issue, hx, true_and]
      split
      · exact ((pack_safe _ _ ‹_›).eval_eq hk hw y).symm
      · rename_i fail
        -- Discarded roster: if evaluation nonzero the quota
        -- bound would hold and hence packing would succeed.
        symm
        by_contra hn
        exact fail (pack_ok _ _ (balanced _ t.small _ hx (fun p => t.uses _ _ _ p e hn)))
    · intro z _ ne
      have : ¬(assign r z).1 := fun h => ne (ux z h)
      simp [issue, this]

end Theater

/-- One worker, universal across Tasks via choice of Plan. -/
lemma deploy (c : Scale) : c.Deploy := by
  refine ⟨_, Player.taggable, fun t => ?_⟩
  obtain ⟨_, k⟩ := keypad t.dictionary
  exact ⟨_, Theater.schedule_eval t k Player.presents⟩

instance deployAPI : DeployAPI where
  large _ := by
    unfold Large
    exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ =>
      .of_forall fun _ _ _ _ _ _ _ => deploy _

end OAI.NumberTheory.HeckeWeil.Flats.Scale

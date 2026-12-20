module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Representation
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Finish

/-!
# Starting representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

/-- At initial height and one tick per block. Use a single public term;
each block guesses also the call pins, so we have the finish format. -/
lemma start {c : Scale} (w : c.Worker) (tag : c.Taggable w)
    (l : Level c) (d : l.d = c.h) (t : l.t = 1) :
    ∃ r : Rep l, ∀ x, r.eval x = ∏ a, w (x a) := by
  have tag' : Tagged w l.n l.w c.s c.workerCost c.workerCost := by
    rw [Level.n, Level.w, d]
    exact tag
  obtain ⟨m, hm, F, ⟨g, hg, s, gs, hs⟩, hw⟩ := tag'
  have mc : m ≤ l.calls := by oom
  let one : Bank := { α := Unit }
  let e : l.Block ≃ c.Tick := Fintype.equivOfCardEq (by oom)
  let u : l.Time := ⟨0, by oom⟩
  let r : Rep l := {
    index := one
    key := one
    bank := { α := (Fin m → Call l.n l.w) × Bits g }
    small := width_unit.le.trans (Nat.zero_le _)
    size_key := width_unit.le.trans (Nat.zero_le _)
    size_bank := by dsimp; oom
    issue := fun _ => ⟨true, ⟨0, Nat.zero_le _⟩, fun b => ⟨(), fun _ => e b⟩⟩
    gates_issue := by wire; oom
    run := fun p => (s ((p.1.2 u, p.2.1), p.2.2),
      resize l.calls (fun i => some (p.2.1 i)))
    gates := by
      dsimp
      wire [gs]
      oom
  }
  refine ⟨r, fun x => ?_⟩
  dsimp [Rep.eval, Rep.term, r, one, Rep.block, weight, Command.frame]
  rw [Fintype.sum_unique, one_mul]
  apply Fintype.prod_equiv e
  intro b
  refine Eq.trans ?_ (hw _).symm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cs _
  rw [hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [prod_resize _ _ (fun i h => (h (i.isLt.trans_le mc)).elim)]
  rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

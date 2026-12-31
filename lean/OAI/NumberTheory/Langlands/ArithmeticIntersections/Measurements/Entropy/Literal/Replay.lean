module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Route

/-!
# Replaying a recipe

To handle changes of presentation and of recipe indexing. In `Law.replay`,
every input can be replaced by a reproduction (same pad data after
pullbacks and port centering); expense is the same by resolution independence
and cancellation of the old cap expenditures. Designations still payable:
terminal rods must come from the new records written by the recipe, so
transport of responses does not require an individual rod matching for the inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

open Filter

lemma Step.expense_zero {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)
    (sl : StripLaw V special) (hu : ∀ i, Generated special (u i).file)
    (h : s.added = 0) : s.expense = 0 := by
  let := sl
  exact sub_eq_zero.mpr ((StripLaw.settled (special := special) s hu).nil h)

lemma StripLaw.resolved (sl : StripLaw V special) (F : File V) (g : Generated special F)
    (ρ) (h : F.A.Realizes ρ) (p) :
    F.deficit p = limUnder through (fun σ => (F.pad ρ σ).loss p) := by
  let := sl
  exact ((StripLaw.edged g).deficit_tends p h).limUnder_eq.symm

namespace Step

variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)

/-- Suppressing the new records retains the scale frame and projections. -/
abbrev dry : Step u :=
  { s with added := 0, reads := by intro _ hm; simp at hm }

lemma dry_q : s.dry.file.q = s.incoming := by
  rw [file_q, outputs_route, show s.dry.added = 0 from rfl, map_zero, add_zero]
  rfl

lemma expense_eq (sl : StripLaw V special)
    (hu : ∀ i, Generated special (u i).file) :
    s.expense = s.added.cost - (∑' p, s.file.deficit p) + ∑' p, s.dry.file.deficit p := by
  have hd := s.dry.expense_zero sl hu rfl
  rw [expense, sub_eq_zero] at hd
  rw [expense, ←hd, File.phi, File.phi]
  have drycap : s.dry.file.cap + s.added.cost = s.file.cap := by simp [dry, Quiver.cost]
  rw [← drycap]
  abel

lemma cargo_cell (i : I) (σ) :
    ((s.leg i).route (u i).file.q).board σ =
      (((u i).centered (σ ∘ s.slot i)).pull (s.pr i)).vert (s.pos i (σ ∘ s.extra)) := by
  rw [Route.board, Bundle.centered, ← Pad.vert_pull, Pad.vert_vert]
  simp only [leg, offset, LinearMap.sub_apply, Dial.wire_apply]
  rw [sub_eq_add_neg, add_comm]

end Step

lemma Step.cargo_board {I : Type} [Finite I] {u : I → Bundle V} (s : Step u) (σ) :
    s.incoming.board σ = ⨆ i, ((s.leg i).route (u i).file.q).board σ := by
  rw [s.cargo, Quiver.board_finsum]

variable {I J : Type}

/-- Reproduction data. -/
structure Replay (u : I → Bundle V) (v : J → Bundle V) where
  e : I ≃ J
  read (i) : (v (e i)).file.L ≃ (u i).file.L
  slot (i) : (u i).file.A.C → (v (e i)).file.A.C
  lt (i) (a b) : (u i).file.A.lt a b → (v (e i)).file.A.lt (slot i a) (slot i b)
  sign (i) : (u i).port.code.pull (read i) = (v (e i)).port.code
  center (i) (σ) :
    ((u i).centered (σ ∘ slot i)).pull (read i) = (v (e i)).centered σ

namespace Replay

variable [Finite I] [Finite J] {u : I → Bundle V} {v : J → Bundle V}
variable (x : Replay u v) (s : Step u)

def proj : s.L ≃ ∀ j, (v j).file.L :=
  s.proj.trans (x.e.piCongr (fun i => (x.read i).symm))

omit [Finite I] [Finite J] in
lemma proj_eq (i) :
    (x.read i) ∘ (fun l => x.proj s l (x.e i)) = fun l => s.proj l i := by
  funext l
  simp [proj, Equiv.piCongr_apply_apply]

omit [Finite I] [Finite J] in
lemma code (i) :
    (v (x.e i)).port.code.pull (fun l => x.proj s l (x.e i)) =
      (u i).port.code.pull (fun l => s.proj l i) := by
  rw [← x.sign, ← x.proj_eq]
  rfl

/-- Replay the step, verbatim except inputs and projections. -/
abbrev step : Step v where
  L := s.L
  proj := x.proj s
  tail := s.tail
  total := s.total
  pos j := s.pos (x.e.symm j)
  added := s.added
  reads := by rw [← x.e.iSup_comp, iSup_congr (x.code s)]; exact s.reads

omit [Finite I] [Finite J] in
lemma pos (i) : (x.step s).pos (x.e i) = s.pos i :=
  congrArg s.pos (x.e.symm_apply_apply i)

def wire : s.frame.C → (x.step s).frame.C :=
  Sum.elim (fun p => .inl ⟨x.e p.1, x.slot p.1 p.2⟩) Sum.inr

lemma strict (a b) (h : s.frame.lt a b) :
    (x.step s).frame.lt (x.wire s a) (x.wire s b) := by
  cases a <;> cases b
  · obtain ⟨i, h⟩ := h
    exact Frame.Parallel.earlier (x.e i) (x.lt _ _ _ h)
  · trivial
  · exact False.elim h
  · exact h

def link : Route s.frame.C s.L (x.step s).frame.C s.L :=
  ⟨x.wire s, id, 0⟩

lemma linked (q : Quiver V s.frame.C s.L) (σ) :
    ((x.link s).route q).board σ = q.board (σ ∘ x.wire s) := by
  rw [Route.board]
  change (Pad.pull _ id).vert 0 = _
  rw [Pad.vert_zero]
  exact pad_pull_id _

lemma outputs : (x.step s).outputs = (x.link s).route s.outputs := by
  rw [Step.outputs_route, Step.outputs_route, Route.route_route]
  have rt : s.edge.via (x.link s) = (x.step s).edge := by
    unfold Route.via Step.edge
    congr 1
    exact add_zero _
  rw [rt]

lemma cargo (σ) :
    (x.step s).incoming.board σ = s.incoming.board (σ ∘ x.wire s) := by
  rw [Step.cargo_board, Step.cargo_board, ← x.e.iSup_comp]
  apply iSup_congr
  intro i
  rw [Step.cargo_cell, Step.cargo_cell, ← x.center, x.pos]
  refine congrArg₂ Pad.vert ?_ rfl
  rw [show s.pr i = (x.read i) ∘ ((x.step s).pr (x.e i)) from (x.proj_eq s i).symm]
  exact pad_pull_comp ..

lemma board (σ) :
    (x.step s).file.q.board σ = s.file.q.board (σ ∘ x.wire s) := by
  rw [Step.file_q, Step.file_q, Quiver.board_add, Quiver.board_add, cargo, outputs, linked]

lemma expense (sl : StripLaw V special)
    (hu : ∀ i, Generated special (u i).file)
    (hv : ∀ j, Generated special (v j).file) :
    (x.step s).expense = s.expense := by
  have same (s : Step u) (p) : (x.step s).file.deficit p = s.file.deficit p := by
    let A := (x.step s).frame
    have hr : s.frame.Realizes (A.pick ∘ x.wire s) :=
      fun a b h => A.realizes_pick _ _ (x.strict s a b h)
    rw [sl.resolved s.file (.step _ s hu) _ hr]
    unfold File.deficit File.pad
    simp only [x.board, Function.comp_assoc, A]
  rw [Step.expense_eq _ sl hv, Step.expense_eq _ sl hu]
  have dry : (x.step s).dry = x.step s.dry := rfl
  rw [dry]
  simp_rw [same]

lemma response (r) (hr : r ∈ s.outputs) (o e) (h : s.file.Response r o e) :
    (x.step s).file.Response ((x.link s).pass r) o e := by
  let r' := (x.link s).pass r
  obtain ⟨p, hp⟩ := exists_add_of_le (Multiset.singleton_le.mpr hr)
  have left : s.file.q - {r} = s.incoming + p := by
    rw [Step.file_q, hp, add_left_comm, add_tsub_cancel_left]
  have right :
      (x.step s).file.q = {r'} + ((x.step s).incoming + (x.link s).route p) := by
    rw [Step.file_q, outputs, hp, map_add, Route.singleton, add_left_comm]
  have move σ d :
      (x.step s).file.q.moved r' σ d = s.file.q.moved r (σ ∘ x.wire s) d := by
    unfold Quiver.moved
    rw [left, right, add_tsub_cancel_left, Quiver.board_add, Quiver.board_add, cargo, linked,
      show r'.y = Dial.wire (x.wire s) r.y from add_zero _]
    rfl
  constructor
  · rw [right]; exact Multiset.singleton_le.mp le_self_add
  · change Dial.wire _ _ = _; rw [h.axial]; rfl
  · change r.flags.map _ = _; rw [h.free, List.map_nil]
  · intro ρ hρ d
    have ht := h.tends (ρ ∘ x.wire s) (fun a b e => hρ _ _ (x.strict s a b e)) d
    apply ht.congr' (.of_forall (fun σ => ?_))
    unfold File.pad
    rw [move, board]
    rfl

lemma holds (p : Quiver V s.frame.C s.L)
    (r) (hr : r ∈ p + s.ports) (hx : r.x = 0) :
    ((x.link s).route p + (x.step s).ports).Holds
      (Dial.wire (x.wire s) r.y + 0) (r.code.pull id) := by
  rcases Multiset.mem_add.mp hr with hr | hr
  · exact (x.link s).holds le_self_add _ hr hx
  obtain ⟨i, hi⟩ := Quiver.mem_finsum.mp hr
  obtain rfl := Multiset.mem_singleton.mp hi
  let r' := (x.step s).pass (x.e i) (v (x.e i)).port
  have mem : r' ∈ (x.step s).ports :=
    Multiset.singleton_le.mp (part_fin (fun j =>
      ({(x.step s).pass j (v j).port} : Quiver _ _ _)) (x.e i))
  change Quiver.Holds _ _ ((u i).port.code.pull (fun l => s.proj l i))
  rw [← x.code]
  intro _ _ test
  refine test r' (Multiset.mem_add.mpr (.inr mem)) ?_ ?_
  · change Dial.wire _ _ = _; rw [Bundle.axial]; rfl
  · unfold r'
    rw [Step.y_port, Step.y_port, pos, add_zero]
    rfl

lemma carry {l : Law special} (b : l.Batch s.file) (ok : Law.Designates s b) :
    ∃ b' : l.Batch (x.step s).file, Law.Designates (x.step s) b' ∧ b'.reward = b.reward := by
  have inc σ : ((s.file.q.board (σ ∘ x.wire s)).pull id).vert 0 ≤
      (x.step s).file.q.board σ := by
    rw [Pad.vert_zero, board]
    exact le_of_eq (pad_pull_id _)
  obtain ⟨b', rod, reward, hb⟩ := b.copy (F' := (x.step s).file)
    (x.wire s) id 0 (x.strict s) Function.surjective_id inc
    (fun r hr => x.response s r (Multiset.mem_of_le ok.used hr))
  change b'.rods = (x.link s).route b.rods at rod
  obtain ⟨p, hp⟩ := exists_add_of_le ok.used
  refine ⟨b', ⟨?_, ?_⟩, reward⟩
  · rw [rod, outputs]
    exact (x.link s).mono ok.used
  · have left : b.Behind (p + s.ports) := by
      have := ok.behind
      rwa [Step.stage, hp, add_assoc, add_tsub_cancel_left] at this
    rw [Step.stage, outputs, hp, rod, map_add, add_assoc, add_tsub_cancel_left]
    exact hb _ _ left (x.holds s p)

end Replay

/-- Replaying a recipe on reproductions: we can still make the same claims
at exactly the same expense (and permute input indices).
For normalizing the occurrence list in extraction, and proving automatic
height invariance under renaming of stock presentations. -/
theorem Law.replay (sl : StripLaw V special) {l : Law special} [Finite I] [Finite J]
    {u : I → Bundle V} {v : J → Bundle V}
    (hu : ∀ i, Generated special (u i).file)
    (hv : ∀ j, Generated special (v j).file)
    (e : I ≃ J)
    (rep : ∀ i, (u i).Reproduced (v (e i)))
    (s : Step u) (b : l.Batch s.file) (ok : Law.Designates s b) :
    ∃ (s' : Step v) (b' : l.Batch s'.file),
      Law.Designates s' b' ∧ s'.expense = s.expense ∧ b'.reward = b.reward := by
  choose f g lt code eqn using rep
  let x : Replay _ _ := ⟨e, f, g, lt, code, eqn⟩
  obtain ⟨b', ok', rew⟩ := x.carry s b ok
  exact ⟨_, _, ok', x.expense s sl hu hv, rew⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

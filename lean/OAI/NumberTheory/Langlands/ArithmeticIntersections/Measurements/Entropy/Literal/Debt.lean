module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Replay

/-!
# Minimality and extractor recipe

As in the proof of `measurements:K:splitbudget`.
As a bonus: height invariance under mutual reproduction (e.g., renaming).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

lemma Bundle.reproduced_refl (a : Bundle V) : a.Reproduced a := by
  refine ⟨Equiv.refl _, id, fun _ _ e => e, ?_, ?_⟩
  · rfl
  · intro σ; exact pad_pull_id _

/-! ## Records on stage -/

section

variable {I : Type} [Finite I] {u : I → Bundle V}

/-- Information available to write new records. -/
def Step.credit (s : Step u) : Code s.L :=
  ⨆ i, (u i).port.code.pull (s.pr i)

/-- Every record on stage is payable by input symbols, and positioned
vertically on the fresh scales. -/
lemma Step.stage_spec (s : Step u) (r : Rod V s.frame.C s.L) (h : r ∈ s.stage) :
    r.code ≤ s.credit ∧ ∃ y, r.y = Dial.wire s.extra y := by
  rcases Multiset.mem_add.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp h
    refine ⟨s.reads a ha, a.y, ?_⟩
    exact add_zero _
  · obtain ⟨i, hi⟩ := Quiver.mem_finsum.mp h
    obtain rfl := Multiset.mem_singleton.mp hi
    refine ⟨le_iSup (fun j => (u j).port.code.pull (s.pr j)) i, s.pos i, ?_⟩
    exact s.y_port i

lemma Step.stage_in_file (s : Step u) : s.stage ≤ s.file.q := by
  rw [stage, add_comm, file_q]
  exact add_le_add s.ports_le le_rfl

end

namespace Law

variable {l : Law special}

lemma Ticket.result (t : l.Ticket) : Generated special t.step.file :=
  .step _ t.step t.generated

namespace Ticket

variable (t : l.Ticket)

lemma pool_le : t.pool ≤ t.step.stage := tsub_le_self

lemma in_pool_safe : t.batch.rods + t.pool = t.step.stage :=
  add_tsub_cancel_of_le (t.allowed.used.trans le_self_add)

lemma claim_safe : t.batch.rods + t.pool ≤ t.step.file.q := by
  rw [t.in_pool_safe]
  exact t.step.stage_in_file

lemma reads : t.pool.Reads t.step.credit :=
  fun _ h => (t.step.stage_spec _ (Multiset.mem_of_le t.pool_le h)).1

/-- Position of a pool record on just the fresh scales. -/
def loc (r : Rod V t.step.frame.C t.step.L) (h : r ∈ t.pool) : Dial t.step.tail.C :=
  (t.step.stage_spec _ (Multiset.mem_of_le t.pool_le h)).2.choose

lemma loc_eq (r : Rod V t.step.frame.C t.step.L) (h : r ∈ t.pool) :
    Dial.wire t.step.extra (t.loc r h) = r.y :=
  (t.step.stage_spec _ (Multiset.mem_of_le t.pool_le h)).2.choose_spec.symm

end Ticket
end Law

private lemma back_mono {F : File V} {rigid : Bool} {r o} {w w' : Quiver V F.A.C F.L}
    (h : F.Back rigid w r o) (le : w ≤ w') : F.Back rigid w' r o := by
  refine ⟨fun ρ hρ => ?_, fun hh => ?_⟩
  · obtain ⟨y, h1, h2⟩ := h.1 ρ hρ; exact ⟨y, h1.mono le, h2⟩
  · obtain ⟨y, good⟩ := h.2 hh
    exact ⟨y, fun ρ hρ => ⟨(good ρ hρ).1.mono le, (good ρ hρ).2⟩⟩

namespace Law

variable {l : Law special}

/-- Claims are payable by validity of the reward schedule. -/
lemma Valid.pays (hl : l.Valid) (t : l.Ticket) :
    t.batch.reward ≤ t.step.file.phi :=
  hl _ t.result _ (le_self_add.trans t.claim_safe) fun i j =>
    back_mono (t.allowed.behind i j) (tsub_le_tsub_right t.step.stage_in_file _)

/-! ## Existence and descent -/

open Filter
open scoped Topology

variable (l)

private lemma chain_lb (c : Set (Bundle V → ℝ)) (ok : c ⊆ {h | l.Feasible h})
    (hc : IsChain (· ≥ ·) c) (y) (hy : y ∈ c) :
    ∃ h, l.Feasible h ∧ ∀ z ∈ c, h ≤ z := by
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have : IsDirected c (· ≥ ·) := ⟨hc.directedOn.directed_val⟩
  have ho (i : c) : l.Feasible i.val := ok i.2
  have bd a : BddBelow (Set.range (fun i : c => i.val a)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (ho i).nonneg _
  let h := fun a => ⨅ i : c, i.val a
  have t a : Tendsto (fun i : c => i.val a) atBot (𝓝 (h a)) :=
    tendsto_atBot_ciInf (fun _ _ e => e a) (bd a)
  have hh (i : c) a : h a ≤ i.val a := ciInf_le (bd a) i
  have ny : l.Feasible y := ok hy
  have nn a : 0 ≤ h a := le_ciInf fun i => (ho i).nonneg a
  refine ⟨h, ⟨?_, nn, ?_, ?_⟩, fun z hz => hh ⟨z, hz⟩⟩
  · intro a na
    exact ((hh ⟨y, hy⟩ a).trans (ny.zero a na).le).antisymm (nn a)
  · exact fun a ga => (hh ⟨y, hy⟩ a).trans (ny.le_phi a ga)
  · intro r
    have lim : Tendsto (fun i : c => r.budget i.val) atBot (𝓝 (r.budget h)) := by
      let := Fintype.ofFinite r.I
      simp only [Ticket.budget, finsum_eq_sum_of_fintype]
      exact ((tendsto_finsetSum _ fun j _ => t (r.u j)).add_const _).sub_const _
    exact ge_of_tendsto lim (.of_forall fun i => (ho i).budget_nonneg r)

lemma descend {h} (ok : l.Feasible h) : ∃ h', h' ≤ h ∧ l.MinimalHeight h' :=
  zorn_le_nonempty₀ (α := (Bundle V → ℝ)ᵒᵈ) _ l.chain_lb _ ok

/-- Existence, starting at the potential. -/
lemma existence (l : Law special) (hl : l.Valid) : ∃ h, l.MinimalHeight h := by
  let h (a : Bundle V) := if Generated special a.file then a.file.phi else 0
  have ok : l.Feasible h := by
    refine ⟨fun _ na => ite_eq_right na, ?_, ?_, ?_⟩
    · intro a
      unfold h
      split
      · exact hl.phi_nonneg ‹_›
      · exact le_rfl
    · intro a ga; simp [h, ga]
    · intro t
      simp only [Ticket.budget, h, t.generated, ite_true, Step.expense]
      rw [add_sub_cancel, sub_nonneg]
      exact hl.pays t
  obtain ⟨h', _, hh⟩ := l.descend ok
  exact ⟨_, hh⟩

/-! ## Consequences of minimality -/

private lemma by_identity (sl : StripLaw V special) (h)
    (budget : ∀ t : l.Ticket, 0 ≤ t.budget h) (a) (ha : Generated special a.file) :
    0 ≤ h a := by
  let u : Unit → Bundle V := fun _ => a
  let s : Step u := {
    L := ∀ i, (u i).file.L
    proj := Equiv.refl _
    tail := Frame.seq 0
    total := Frame.total_seq _
    pos := fun _ => 0
    added := 0
    reads := by intro _ hm; simp at hm
  }
  have b := budget (l.ticketBare s (fun _ => ha))
  rw [l.budget_ticketBare, s.expense_zero sl (fun _ => ha) rfl, add_zero] at b
  simpa [finsum_eq_sum_of_fintype, u] using b

/-- At a minimal height, lowering just one entry causes a budget violation. -/
lemma lowering (sl : StripLaw V special) {h} (hh : l.MinimalHeight h)
    (a) (ha : Generated special a.file) (z : ℝ) (hz : z < h a) :
    ∃ t : l.Ticket, t.budget (fun b => if b = a then z else h b) < 0 := by
  let g := fun b => if b = a then z else h b
  have le : g ≤ h := by
    intro b
    by_cases hb : b = a
    · simpa [g, hb] using hz.le
    · simp [g, hb]
  by_contra! no
  have zero b (hb : ¬Generated special b.file) : g b = 0 := by
    have : b ≠ a := by rintro rfl; exact hb ha
    simp [g, this, hh.1.zero b hb]
  have ok : l.Feasible g := by
    refine ⟨zero, ?_, ?_, no⟩
    · intro b
      by_cases hb : Generated special b.file
      · exact l.by_identity sl _ no b hb
      · exact (zero b hb).ge
    · exact fun b hb => (le b).trans (hh.1.le_phi b hb)
  apply hz.not_ge
  simpa [g] using hh.2 ok le a

lemma behavior (sl : StripLaw V special) {h} (hh : l.MinimalHeight h)
    (a b) (ha : Generated special a.file) (hb : Generated special b.file)
    (rep : a.Reproduced b) : h a ≤ h b := by
  by_contra! lt
  obtain ⟨t, bad⟩ := l.lowering sl hh a ha (h b) lt
  -- Exchange occurrences of a for b at no change in expense.
  let u i := if t.u i = a then b else t.u i
  have hu i : Generated special (u i).file := by
    unfold u
    split
    · exact hb
    · exact t.generated i
  have r i : (t.u i).Reproduced (u i) := by
    unfold u
    split
    · rename_i e; exact e.symm ▸ rep
    · exact Bundle.reproduced_refl _
  obtain ⟨s, q, d, cost, reward⟩ :=
    replay sl t.generated hu (Equiv.refl _) r t.step t.batch t.allowed

  have ok : 0 ≤ (∑ᶠ i, h (u i)) + s.expense - q.reward :=
    hh.1.budget_nonneg ⟨_, u, hu, s, q, d⟩
  rw [cost, reward] at ok
  have aux i : h (u i) = if t.u i = a then h b else h (t.u i) := by
    unfold u
    split <;> rfl
  exact bad.not_ge (by simpa only [Ticket.budget, aux] using ok)

/-- A normalized recipe taking some number of copies of the same stock. -/
structure Socket (a : Bundle V) where
  count : ℕ
  I : Type
  [finite : Finite I]
  other : I → Bundle V
  generated i : Generated special (other i).file
  step : Step (I := Fin count ⊕ I) (Sum.rec (motive := fun _ => Bundle V) (fun _ => a) other)
  batch : l.Batch step.file
  allowed : Designates step batch

attribute [instance] Socket.finite

variable {l} {a : Bundle V}

abbrev Socket.ticket (s : l.Socket a) (ha : Generated special a.file) : l.Ticket where
  I := Fin s.count ⊕ s.I
  u := Sum.rec (motive := fun _ => Bundle V) (fun _ => a) s.other
  generated := Sum.rec (fun _ => ha) s.generated
  step := s.step
  batch := s.batch
  allowed := s.allowed

lemma Socket.budget_ticket (s : l.Socket a) (ha : Generated special a.file) (h) :
    (s.ticket ha).budget h =
      s.count * h a + (∑ᶠ i, h (s.other i)) + s.step.expense - s.batch.reward := by
  let := Fintype.ofFinite s.I
  change (∑ᶠ i : Fin s.count ⊕ s.I,
      h (Sum.rec (motive := fun _ => Bundle V) (fun _ => a) s.other i)) + _ - _ = _
  simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

variable (l)

/-- K's extractor. -/
lemma extract (sl : StripLaw V special) {h} (hh : l.MinimalHeight h)
    (a) (ha : Generated special a.file) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : l.Socket a, 0 < s.count ∧ (s.ticket ha).budget h < s.count * δ := by
  let g := fun b => if b = a then h a - δ else h b
  obtain ⟨t, bad⟩ := l.lowering sl hh a ha (h a - δ) (sub_lt_self _ hδ)
  let := Fintype.ofFinite t.I
  let A := {i // t.u i = a}
  let B := {i // ¬t.u i = a}
  let n := Fintype.card A
  let e : Fin n ⊕ B ≃ t.I :=
    (Equiv.sumCongr (Fintype.equivFin A).symm (.refl B)).trans (Equiv.sumCompl _)
  let v : B → Bundle V := fun i => t.u i.val
  let u : Fin n ⊕ B → Bundle V := Sum.rec (motive := fun _ => Bundle V) (fun _ => a) v
  have eqn i : t.u (e i) = u i := by
    cases i with
    | inl j => exact ((Fintype.equivFin A).symm j).property
    | inr _ => rfl

  have hu i : Generated special (u i).file := by
    rw [← eqn]
    exact t.generated _
  have rep i : (t.u i).Reproduced (u (e.symm i)) := by
    rw [← eqn, e.apply_symm_apply]
    exact Bundle.reproduced_refl _
  obtain ⟨step, b, d, cost, reward⟩ :=
    replay sl t.generated hu e.symm rep t.step t.batch t.allowed
  let s : l.Socket a := ⟨n, B, v, fun i => t.generated i.val, step, b, d⟩
  have lt : (s.ticket ha).budget g < 0 := by
    change (∑ᶠ i, g (u i)) + step.expense - b.reward < 0
    rw [reward, cost]
    simp_rw [← eqn]
    rw [finsum_comp_equiv e (f := fun i => g (t.u i))]
    exact bad
  have ga : g a = h a - δ := by simp [g]
  have gv (i : s.I) : g (s.other i) = h (s.other i) := ite_eq_right i.property
  have lt' : (s.ticket ha).budget h < s.count * δ := by
    rw [s.budget_ticket, ga, mul_sub] at lt
    simp only [gv] at lt
    rw [s.budget_ticket]
    linarith only [lt]
  have := lt_of_le_of_lt (hh.1.budget_nonneg _) lt'
  have c := pos_of_mul_pos_left this hδ.le
  exact ⟨s, by exact_mod_cast c, lt'⟩

end Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan.Node
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteCaps

/-!
Validity and gate-separated feedback via oscillator DAG.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

variable {P} {A B Z : Bundle s}

namespace Venue
variable (v : Venue P)

lemma target_runs [DAGTheorem] (t) :
    Runs (localBudget f p) (v.side true) (v.side false) (v.target t) := by
  obtain ⟨n,hn⟩ := v.exists_matches
  exact (DAGTheorem.runs _ (v.forward n) _ (v.valid n t)).congr (hn t)

/-- At a possible return pair: production and consumption are on opposite
sides of the cut around gate. -/
private lemma split_cut (early : Bool) (h : P.OrderGate early)
    (i : (v.side true).Slot) (j : (v.side false).Slot)
    (ht : (v.side true).time i = (v.side false).time j)
    (hi : i.isLeft = early) (hj : j.isRight = early) :
    if early then v.when false j = P.gate ∧ P.gate < v.when true i
    else v.when false j < P.gate ∧ P.gate = v.when true i := by
  cases early
  · rcases i with _|k
    · cases hi
    rcases j with (o|j)|_
    · have he : (M.port o).hi = P.time P.gate :=
        ht.symm.trans (v.at_gate true k)
      exact ⟨h.1 _ o.property he,rfl⟩
    · have he : (R.cell j.1).time = P.time P.gate :=
        (P.clock false j.1 j.2).symm.trans (ht.symm.trans (v.at_gate true k))
      exact ⟨h.2 _ he,rfl⟩
    · cases hj
  · rcases j with _|k
    · cases hj
    rcases i with (o|j)|_
    · have he : (M.port o).lo = P.time P.gate :=
        ht.trans (v.at_gate false k)
      exact ⟨rfl,h.1 _ o.property he⟩
    · have he : (R.cell j.1).time = P.time P.gate :=
        (P.clock true j.1 j.2).symm.trans (ht.trans (v.at_gate false k))
      exact ⟨rfl,h.2 _ he⟩
    · cases hi

variable (early : Bool) (h : P.OrderGate early)
  (I : Iso (A ⊗ᵦ Z.opp) (v.side true))
  (J : Iso (B ⊗ᵦ Z) (v.side false))
  (hs : ∀ k, (I.slot.symm (.inr k)).isLeft = early ∧
    (J.slot.symm (.inr k)).isRight = early)

include h hs

lemma cut (x y) :
    v.when false (J.slot.symm (.inr x)) < v.when true (I.slot.symm (.inr y)) := by
  have ht (k) : (v.side true).time (I.slot.symm (.inr k)) =
      (v.side false).time (J.slot.symm (.inr k)) :=
    (I.symm.time (.inr k)).trans (J.symm.time (.inr k)).symm
  have hh k := v.split_cut early h _ _ (ht k) (hs k).1 (hs k).2
  split_ifs at hh
  · exact (hh x).1.trans_lt (hh y).2
  · exact (hh x).1.trans_eq (hh y).2

lemma returns [DAGTheorem] (t) :
    Returns (localBudget f p) A B Z
      (fun i b a ↦ v.target t i (J.row i b) (I.row i a)) ∧
    Runs (localBudget f p) A B
      (fun i b a ↦ ∑ᶠ z, v.target t i (J.row i (b,z)) (I.row i (a,z))) := by
  obtain ⟨n,hn⟩ := v.exists_matches
  have hc := v.cut early h I J hs
  constructor
  · obtain ⟨K,g,m,hg,hm,he⟩ := DAGTheorem.returns _ (v.forward n) _
      (v.valid n t) I.route J.route hc
    refine ⟨K,g,m,hg,hm,?_⟩
    filter_upwards [hn t,he] with i hit hie b z a w
    exact (hit _ _).symm.trans (hie b z a w)
  · apply (DAGTheorem.runs_feedback _ (v.forward n) _
      (v.valid n t) I.route J.route hc).congr
    filter_upwards [hn t] with i hit b a
    exact finsum_congr fun z ↦ hit _ _

end Venue

variable {T : Stamp s p N L} {G : Gate s p L}

/-- Instantiate with a Stamp entry. -/
abbrev castGate (P : Plan f M d l R) (c : Caps) (hg : G.Legal M) (ht : P.time P.gate = G.time) :
    Venue P := ⟨c,G,hg,ht⟩

lemma target_entries (P : Plan f M d l T.rack) (c : Caps) (hg : G.Legal M)
    (ht : P.time P.gate = G.time) {a : T.tag.Val} (he : P.raw = T.val l a) :
    (fun t ↦ f.entriesGate M c T G l (a,t)) = (P.castGate c hg ht).target := by
  funext t i y x
  unfold Venue.target
  rw [he]
  rfl

variable [DAGTheorem]

lemma valid_gate (f : Frame s) (d : Penalty) (c : Caps)
    (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M) :
    Valid (localBudget f p) (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag) (f.entriesGate M c T G) := by
  constructor
  · simp only [Frame.src,Frame.dst,Bundle.grade_pair,hg.grade,ht.1.grade]
    rfl
  · rintro l ⟨a,t⟩
    obtain ⟨P,htm,_,he⟩ := schedule f d hm (ht.2 l a) ht.1 G.time true
    rw [show f.entriesGate M c T G l (a,t) = _ from
      congrFun (P.target_entries c hg htm he) t]
    exact (P.castGate c hg htm).target_runs t

lemma valid_plain (f : Frame s) (d : Penalty) (c : Caps)
    (hm : M.Valid) (ht : T.Legal M) :
    Valid (localBudget f p) (f.src M d c T) (f.dst M d c T) T.tag
      (f.entries M c T) :=
  Frame.valid_of_one (valid_gate f d c hm ht (Gate.legal_one 0 M))

variable (d) (c : Caps) (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
  (u : Iso (A ⊗ᵦ Z.opp) (f.src M d c T ⊗ᵦ G.src))
  (v : Iso (B ⊗ᵦ Z) (f.dst M d c T ⊗ᵦ G.dst))
  (sep : Separated u v)
include hm ht hg sep

lemma returns_gate (l : L) (a : T.tag.Val) (t : G.I) :
    Returns (localBudget f p) A B Z
      (fun i b x ↦ f.entriesGate M c T G l (a,t) i (v.row i b) (u.row i x)) ∧
    Runs (localBudget f p) A B
      (fun i b x ↦ ∑ᶠ z, f.entriesGate M c T G l (a,t) i
        (v.row i (b,z)) (u.row i (x,z))) := by
  obtain ⟨early,hs⟩ : ∃ early : Bool, ∀ k,
      (u.slot.symm (.inr k)).isLeft = early ∧ (v.slot.symm (.inr k)).isRight = early := by
    rcases sep with h|h
    · exact ⟨true,h⟩
    refine ⟨false,fun k ↦ ?_⟩
    specialize h k
    revert h; cases u.slot.symm (.inr k) <;> cases v.slot.symm (.inr k) <;> simp
  obtain ⟨P,htm,h,he⟩ := schedule f d hm (ht.2 l a) ht.1 G.time early
  rw [show f.entriesGate M c T G l (a,t) = _ from
    congrFun (P.target_entries c hg htm he) t]
  exact (P.castGate c hg htm).returns early h u v hs t

lemma feedback [Helpers] [Finite L]
    {r : Reader s (QpBar p) N D} (law : r.Law (localBudget f p))
    (e : Entries (QpBar p) L A B (T.tag ⊗ₜₛ G.tag))
    (he : ∀ l t, ∀ᶠ i in s.U, ∀ b a,
      e l t i b a = ∑ᶠ z, f.entriesGate M c T G l t i (v.row i (b,z)) (u.row i (a,z))) :
    Valid (localBudget f p) A B (T.tag ⊗ₜₛ G.tag) e ∧
    r.read A B (T.tag ⊗ₜₛ G.tag) e ≤ f.capGate r M d c T G := by
  let e' : Entries _ L (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) (T.tag ⊗ₜₛ G.tag) :=
    fun l t i b a ↦ f.entriesGate M c T G l t i (v.row i b) (u.row i a)
  obtain ⟨hv,hr⟩ := Helpers.iso law (valid_gate f d c hm ht hg)
    u v (Equiv.refl _) (fun _ _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
    (g := e') (fun _ _ ↦ .of_forall fun _ _ _ ↦ rfl)
  have hret := returns_gate d c hm ht hg u v sep
  have hv' : Valid (localBudget f p) A B (T.tag ⊗ₜₛ G.tag) e := by
    constructor
    · simpa using hv.grade
    · rintro l ⟨a,t⟩
      exact (hret l a t).2.congr ((he _ _).mono fun _ h b x ↦ (h b x).symm)
  exact ⟨hv', (law.feedback hv hv' (fun l t ↦ (hret l t.1 t.2).1) he).trans_eq hr⟩

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

module

public import OAI.NumberTheory.Langlands.BlochKato.Value
public import OAI.NumberTheory.Langlands.BlochKato.Test.LotteryTest

/-!
# Engine plans: test laws

Admissibility, and projection laws when available, survive the lotteries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  (E : Engine B) {A : Lab finiteKit} {P : Plan E.remote A}

namespace Plan.Log

variable (L : P.Log) (i : Bool)

/-- One branch of a plan's test forest (on one axis). -/
@[instance_reducible]
def branch (k : P.L i) : Test E.X :=
  (E.remote.test i).append (E.test i (L.rel.plus (L.axis i k)).d)

/-- Select references among the tests of this axis. -/
def cut {C : Lab finiteKit}
    (z : (L.test E i).Refs C) (k : P.L i) : (L.branch E i k).Refs C
  | .inl p => z (.inl p)
  | .inr (.inl j) => z (.inr (.inl j))
  | .inr (.inr j) => z (.inr (.inr ⟨k,j⟩))

lemma sample : (L.test E i).Sample (P.L i) (L.branch E i) (L.cut E i) := by
  constructor
  · intro _ _ _ _ _
    funext j
    rcases j with p|(j|j) <;> rfl
  intro C z x
  let r := (E.remote.test i).value (fun p => z (.inl p)) x
  let s := (E.test i L.rel.d).value (fun j => z (.inr (.inl j))) x
  let w k j := z (.inr (.inr ⟨k,j⟩))
  let t k := (E.test i (L.axis i k).d).value (w k) x
  have br (k) : (L.branch E i k).value (L.cut E i z k) x = r + (s + t k) := by
    unfold branch
    rw [Test.append_value]
    refine congrArg (r + ·) ?_
    unfold Test.value
    change ∑ _ : L.rel.ι ⊕ (L.axis i k).ι, _ = _
    rw [Fintype.sum_sum_type]
    rfl
  simp_rw [br, Lottery.avg_add, Lottery.avg_const]
  unfold test near
  erw [Test.append_value, Test.append_value]
  exact congrArg (fun a => r + (s + a)) (Test.extract_value (P.L i)
    (fun k => E.test i (L.axis i k).d) w x)

variable {E L}

lemma Good.plus (hl : L.Good) (k) : (L.rel.plus (L.axis i k)).Good :=
  hl.rel.1.plus (hl.axis i k).1 (hl.sep _ _)

end Plan.Log

namespace Engine

variable {E}

lemma CoreLaw.log_test (h : E.CoreLaw) (L : P.Log) (hl : L.Good) (i) :
    (L.test E i).Law :=
  Test.Law.append (h.remote_test i) (Test.Law.append (h.test i hl.rel.1.slots)
    (Test.extract_law _ _ fun k => h.test i (hl.axis i k).1.slots))

lemma CoreLaw.log_admits (h : E.CoreLaw) (L : P.Log) (hl : L.Good) (i) :
    (E.free.side i).Admits (L.test E i) :=
  (L.sample E i).admits fun k => h.admits i (hl.plus i k).slots

lemma Works.branch (h : E.Works) (L : P.Log) (hl : L.Good) (i k) :
    (E.free.side i).Works (L.branch E i k) :=
  h.works i (hl.plus i k).slots

lemma Works.remote_adds (h : E.Works) (i) : (E.remote.test i).Adds := by
  let slots : Empty → B.D := 0
  have hs : B.Slots slots := ⟨fun j => j.elim, fun {j} => j.elim⟩
  exact fun p => (h.works i hs).testAdds (.inl p)

lemma Works.test_adds (h : E.Works) (i) {ι : Type} [Fintype ι] {d : ι → B.D} (hd : B.Slots d) :
    (E.test i d).Adds := fun j => (h.works i hd).testAdds (.inr j)

/-- Laws for the single test in `CoreLaw.objective`. -/
lemma Works.log_works (h : E.Works) (L : P.Log) (hl : L.Good) (i) :
    (E.free.side i).Works (L.test E i) := by
  refine (L.sample E i).works (h.log_test L hl i) ?_ (h.branch L hl i)
  exact Test.Adds.append (h.remote_adds i)
    (Test.Adds.append (h.test_adds i hl.rel.1.slots)
      (Test.extract_adds _ _ fun k => h.test_adds i (hl.axis i k).1.slots))

end Engine
end OAI.NumberTheory.Langlands.BlochKato

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.Power
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Sample tests suffice
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

open Rack Jensen BLine Filter Set Topology

variable {K V : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype V] [IsAlgClosed K] {E : Edge K V}
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
  {g : Gens S (Parts K V)} {A : Row C} {i : Side}

open Power

-- As in ../../../Jensen/Power/Criterion, expand using a sufficiently large finite deck.
omit [IsAlgClosed K] in
lemma expand {x : Parts K V → S A} (hx : Expr S (E.Prescribe) g x) (i : Side)
    {f} (hf : E.Prescribe f) (y : S A) :
    ∃ D : Deck S (Parts K V), Fits E g D ∧
      ∃ k, D.Expands i (fun z => shift (i.bound (x z) y) (f z)) k 2 := by
  let d (p : Finset (Σ A, (Parts K V) → S A) × Finset ((Parts K V) → ℝ)) : Deck S (Parts K V) := {
    letters := fun A => {a | ⟨A, a⟩ ∈ p.1 ∧ a ∈ g A}
    tones := {h | h ∈ p.2 ∧ E.Prescribe h}
  }
  classical
  have hl {A} {a} (ha : a ∈ g A) : ∀ᶠ p in atTop, a ∈ (d p).letters A :=
    eventually_atTop.2 ⟨({⟨A, a⟩}, ∅), fun _ hp => ⟨hp.1 (Finset.mem_singleton_self _), ha⟩⟩
  have ht {h} (hh : E.Prescribe h) : ∀ᶠ p in atTop, h ∈ (d p).tones :=
    eventually_atTop.2 ⟨(∅, {h}), fun _ hp => ⟨hp.2 (Finset.mem_singleton_self _), hh⟩⟩
  obtain ⟨p, hf, k, hk⟩ := ((ht hf).and (Deck.eventually_expands (i := i) hx hl ht)).exists
  refine ⟨d p, ⟨⟨p.1.finite_toSet.subset (fun _ ha => ha.1),
      p.2.finite_toSet.subset (fun _ hh => hh.1)⟩, fun _ _ ha => ha.2, fun hh => hh.2⟩, k+1, ?_⟩
  rw [← one_add_one_eq_two]
  exact (hk.bound (.const y)).tone hf

variable [CompleteSpace K]

/-- With PowerReady instead of Primitive. -/
public theorem PowerReady.strong (p : E.PowerReady g i) (hc : S.Convolution) :
    E.Strong g i := by
  refine ⟨p.toReady, ?_⟩
  intro A x hx y
  let φ z := i.gap (x z) y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- A prescription dominating φ near each vertex.
  let a v := extend (φ ∘ read v) (E.x v)
  let h z := E.split a z + ε
  have hh : E.Prescribe h := (E.prescribe_split a).add (E.prescribe_const ε)
  let f z := -i.orient (h z + value i y)
  have hf : E.Prescribe f := by
    have u := hh.add (E.prescribe_const (value i y))
    cases i
    · simpa [f] using u.mul (-1)
    · simpa [f] using u
  obtain ⟨D, hD, k, he⟩ := expand hx i hf y
  have key z : value i (shift (i.bound (x z) y) (f z)) ≤ 0 ↔ i.gap (x z) y ≤ h z := by
    have hi : i.orient (f z) = -(h z + value i y) := by cases i <;> simp [f]
    rw [value_shift, hi, ← sub_eq_add_neg, gap_value, sub_nonpos, sub_le_iff_le_add]
  refine (key none).mp (center p hc hD he fun v => ?_)
  have wp := collar_wpsh (p.collar v) (expr_read hx v) i y _ (E.mem v)
  filter_upwards [wp.boundedAt.eventually_lt (show a v < a v + ε by linarith)]
    with z hz using (key _).mpr hz.le

/-- Paper 1 `mixed:samples`: sample tests suffice for joint tests.
Thus also for all the expression comparisons via `Strong.joint`. -/
public theorem Primitive.strong (p : E.Primitive g i) (hc : S.Convolution) :
    E.Strong g i :=
  (p.powerReady hc).strong hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

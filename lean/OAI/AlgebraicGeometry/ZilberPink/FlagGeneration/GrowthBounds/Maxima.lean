module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Elementary

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

/-!
# Finite maxima of bills

Credits as GrowthBounds.
-/

variable {I : Type*} [Finite I]

theorem GrowthTerm.cap (t : I → GrowthTerm) :
    ∃ u : GrowthTerm, ∀ i, (t i).eval ≤ u.eval := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ S : Finset I, ∃ u : GrowthTerm, ∀ i ∈ S, (t i).eval ≤ u.eval by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨.base, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(t i).join u, ?_⟩
    intro j hj m
    rw [GrowthTerm.eval]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_max_left ..
    · exact (hu j hj m).trans (le_max_right ..)

/-- Dominate a fixed finite family of bills. -/
def GrowthTerm.gather (t : I → GrowthTerm) := (GrowthTerm.cap t).choose

lemma GrowthTerm.le_gather (t : I → GrowthTerm) (i : I) : (t i).eval ≤ (GrowthTerm.gather t).eval :=
  (GrowthTerm.cap t).choose_spec i

lemma WithinBound.gather (t : I → GrowthTerm) (i : I) {X : Type*} [HeightBound X] {r} {x : X}
    (h : WithinBound r x (t i)) : WithinBound r x (GrowthTerm.gather t) :=
  h.widen (GrowthTerm.le_gather t i _)

lemma WithinBound.piGather {X : I → Type*} [∀ i, HeightBound (X i)] {r} {x : ∀ i, X i} {t : I → GrowthTerm}
    (h : ∀ i, WithinBound r (x i) (t i)) : WithinBound r x (GrowthTerm.gather t) :=
  WithinBound.pi (fun i => (h i).gather _ i)

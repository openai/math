module

public import OAI.NumberTheory.Langlands.Concave
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Making concave functions from extended real values
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]
variable (F : X → EReal) (ht : ∀ x, F x ≠ ⊤)
variable (hb : ∃ x, F x ≠ ⊥) (hu : UpperSemicontinuous F) (hc : EGeoConcave F)

omit [PseudoMetricSpace X] in
private lemma level (ht : ∀ x, F x ≠ ⊤) {x : X} {a : ℝ} :
    ↑a ≤ F x ↔ F x ≠ ⊥ ∧ a ≤ (F x).toReal := by
  constructor
  · intro h
    have hx := ((EReal.bot_lt_coe a).trans_le h).ne'
    refine ⟨hx, EReal.coe_le_coe_iff.mp ?_⟩
    rwa [EReal.coe_toReal (ht x) hx]
  · rintro ⟨hx, h⟩
    exact (EReal.coe_le_coe_iff.mpr h).trans_eq (EReal.coe_toReal (ht x) hx)

/-- View an extended value proper usc concave function as real on its finite domain. -/
noncomputable def ofEReal (F : X → EReal) (ht : ∀ x, F x ≠ ⊤)
    (hb : ∃ x, F x ≠ ⊥) (hu : UpperSemicontinuous F) (hc : EGeoConcave F) :
    Concave X where
  dom := {x | F x ≠ ⊥}
  val := fun x ↦ (F x).toReal
  nonempty := hb
  concave := by
    constructor
    · intro x hx y hy t h h'
      exact ((level F ht).mp (hc (EReal.coe_toReal (ht x) hx).le
        (EReal.coe_toReal (ht y) hy).le h h')).1
    · intro x hx y hy t h h'
      exact ((level F ht).mp (hc (EReal.coe_toReal (ht x) hx).le
        (EReal.coe_toReal (ht y) hy).le h h')).2
  isClosed a := by
    simp only [Set.mem_ofPred_eq, ← level F ht]
    exact hu.isClosed_preimage _

lemma level_ofEReal (x : X) (a : ℝ) :
    ↑a ≤ F x ↔ x ∈ (ofEReal F ht hb hu hc).dom ∧ a ≤ ofEReal F ht hb hu hc x :=
  level F ht

end OAI.NumberTheory.Langlands.Concave

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! Promote comparable estimates to Lipschitz continuity. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R S : Arith} {P : R.G} {Q : S.G}

/-- Local estimate via comparable pairs. -/
theorem edist_le_of_comparable {X : Type*} [PseudoEMetricSpace X] (f : Form P → X) (c : ENNReal)
    (hc : ∀ ⦃L M⦄, L ≤ M → edist (f L) (f M) ≤ c * edist L M)
    {L M : Form P} (h : edist L M < ⊤) :
    edist (f L) (f M) ≤ c * edist L M := by
  obtain ⟨I, hi⟩ := exists_glb_of_edist_lt h
  rw [edist_glb hi, mul_add]
  exact (edist_triangle_left _ _ (f I)).trans
    (add_le_add (hc (hi.1 (by simp))) (hc (hi.1 (by simp))))

theorem lipschitz_of_local {X : Type*} [PseudoEMetricSpace X] (f : Form P → X)
    {c : NNReal} (hc : 0 < c)
    (h : ∀ ⦃L M⦄, edist L M < ⊤ → edist (f L) (f M) ≤ c * edist L M) :
    LipschitzWith c f := by
  intro L M
  rcases lt_or_eq_of_le (le_top (a := edist L M)) with hl | hl
  · exact h hl
  rw [hl, ENNReal.mul_top (by exact_mod_cast hc.ne')]
  exact le_top

variable (f : Form P → Form Q) (c : ℝ)

theorem edist_le_of_mono (hm : Monotone f)
    (h : ∀ ⦃L M⦄, L ≤ M → (f M).deg - (f L).deg ≤ c * (M.deg - L.deg))
    {L M : Form P} (hl : edist L M < ⊤) :
    edist (f L) (f M) ≤ ENNReal.ofReal c * edist L M := by
  refine edist_le_of_comparable f _ ?_ hl
  intro L M he
  rw [edist_of_le (hm he), edist_of_le he,
    ← ENNReal.ofReal_mul' (sub_nonneg.mpr (deg_mono he))]
  exact ENNReal.ofReal_le_ofReal (h he)

theorem lipschitz_of_mono (hm : Monotone f)
    (h : ∀ ⦃L M⦄, L ≤ M → (f M).deg - (f L).deg ≤ c * (M.deg - L.deg)) :
    LipschitzWith (c.toNNReal + 1) f := by
  apply lipschitz_of_local f (add_pos_of_nonneg_of_pos bot_le one_pos)
  intro L M hl
  refine (edist_le_of_mono f c hm h hl).trans (mul_le_mul' ?_ le_rfl)
  rw [ENNReal.coe_add]
  exact le_self_add

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

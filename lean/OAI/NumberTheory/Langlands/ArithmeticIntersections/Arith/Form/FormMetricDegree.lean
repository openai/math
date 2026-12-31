module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! Continuity of cut degree in the form. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac
open Filter Topology

variable {R : Arith} {P : R.G} {L M : Form P}

theorem rational_iff_of_edist_lt (h : edist L M < ⊤) (X : Sb P) :
    L.Rational X ↔ M.Rational X := by
  obtain ⟨I, hi⟩ := exists_domain (edist_lt_top.mp h)
  rw [← rational_iff_of_le hi.le, ← rational_iff_of_le hi.flip.le]

theorem d_le_add_pole (h : edist L M < ⊤) (X : Sb P) :
    L.d X ≤ M.d X + ↑(L.pole M (aid P)).toReal := by
  obtain ⟨I, hi⟩ := exists_domain (edist_lt_top.mp h)
  rw [hi.pole_toReal]
  exact (d_le_add hi.le X).trans (add_le_add (d_mono hi.flip.le X) le_rfl)

theorem toReal_d_sub_le_pole (h : edist L M < ⊤) (X : Sb P) :
    (L.d X).toReal - (M.d X).toReal ≤ (L.pole M (aid P)).toReal := by
  have iff' : L.d X ≠ ⊥ ↔ M.d X ≠ ⊥ := by
    rw [d_ne_bot, d_ne_bot, rational_iff_of_edist_lt h]
  by_cases hl : L.d X = ⊥
  · have hm : M.d X = ⊥ := by simpa using iff'.not.mp (not_not.mpr hl)
    simp [hl, hm]
  rw [sub_le_iff_le_add', ← EReal.coe_le_coe_iff, EReal.coe_add,
    EReal.coe_toReal (d_ne_top _ _) hl, EReal.coe_toReal (d_ne_top _ _) (iff'.mp hl)]
  exact d_le_add_pole h X

theorem lipschitz_toReal_d (X : Sb P) :
    LipschitzWith 1 (fun L : Form P => (L.d X).toReal) := by
  intro L M
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  rcases lt_or_eq_of_le (le_top (a := edist L M)) with h | h
  swap; · simp [h]
  rw [← ENNReal.ofReal_toReal h.ne]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_le_iff]
  constructor
  · exact (toReal_d_sub_le_pole h X).trans (ENNReal.toReal_mono h.ne (pole_aid_le_edist ..))
  · rw [edist_comm] at h ⊢
    exact (toReal_d_sub_le_pole h X).trans (ENNReal.toReal_mono h.ne (pole_aid_le_edist ..))

theorem continuous_d (X : Sb P) : Continuous (fun L : Form P => L.d X) := by
  rw [continuous_iff_continuousAt]
  intro L
  have hn : ∀ᶠ M in 𝓝 L, (M.d X ≠ ⊥ ↔ L.d X ≠ ⊥) := by
    filter_upwards [Metric.eball_mem_nhds L (by simp : (0 : ENNReal) < ⊤)] with M hM
    rw [d_ne_bot, d_ne_bot, rational_iff_of_edist_lt hM]
  by_cases hl : L.d X = ⊥
  · refine continuousAt_const (y := (⊥ : EReal)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hn] with M hM
    simpa using hM.not.mpr (not_not.mpr hl)
  · refine (continuous_coe_real_ereal.comp (lipschitz_toReal_d X).continuous).continuousAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hn] with M hM
    exact (EReal.coe_toReal (d_ne_top _ _) (hM.mpr hl)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

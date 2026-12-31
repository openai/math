module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Upper bounds for commensurable forms

More generally, a finite pole can be removed by enlarging the target form.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q : R.G} {L K : Form P} {M : Form Q} {f : Mor P Q}

private theorem exists_quotient (hf : f.Epic) (hr : L.Rational f.ker) :
    ∃ M, L.Integral M f := by
  let B := L.rep.quotient _ hr.isSat.2 f hf hr.fiber_sat
  have hj : L.rep.form.Integral B.form f :=
    (L.rep.integral_form ..).mpr ⟨_, L.rep.quotient_map ..⟩
  rw [form_rep] at hj
  exact ⟨_, hj⟩

theorem exists_pole_clear (hp : L.pole M f < ⊤) :
    ∃ N, M ≤ N ∧ L.Integral N f := by
  have he : (bip.desc (-f) (aid Q)).Epic :=
    .of_seq (f := bip.inr) (by simpa using (Mor.IsIso.aid Q).epic)
  have hk : (bip.desc (-f) (aid Q)).ker = f.graph := by
    ext
    simp [neg_add_eq_zero]
  obtain ⟨N, hi⟩ := exists_quotient he (L := L.bip M) (hk.symm ▸ pole_lt_top.mp hp)
  exact ⟨N, (le_iff _ _).mpr (by simpa using (integral_inr L M).seq hi),
    by simpa using ((integral_inl L M).seq hi).neg⟩

theorem exists_upper_of_edist_lt (h : edist L K < ⊤) : ∃ I, L ≤ I ∧ K ≤ I := by
  obtain ⟨I, hi, h⟩ := exists_pole_clear (edist_lt_top.mp h)
  exact ⟨I, (le_iff _ _).mpr h, hi⟩

theorem exists_lub_of_edist_lt (h : edist L K < ⊤) : ∃ I, IsLUB {L, K} I := by
  obtain ⟨I, hl, hk⟩ := exists_upper_of_edist_lt h
  exact exists_lub hl hk

theorem pole_aid_lub {I} (h : IsLUB {L, K} I) :
    L.pole K (aid P) = edist K I := by
  have hk : K ≤ I := h.1 (by simp)
  obtain ⟨J, hj⟩ := exists_glb (show L ≤ I from h.1 (by simp)) hk
  rw [(domain_aid_iff.mpr hj).pole_eq, edist_of_le hk]
  rw [sub_eq_sub_iff_add_eq_add.mpr ((deg_lub_add_deg_glb h hj).symm)]

theorem edist_lub {I} (h : IsLUB {L, K} I) :
    edist L K = edist L I + edist K I := by
  rw [edist_eq, pole_aid_lub h, pole_aid_lub (show IsLUB {K, L} I by rwa [Set.pair_comm]),
    add_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# Identification of the pole domain with the graph domain
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen} {L : Form A.gen}

theorem Bundle.pole_lt_top : A.form.pole B.form f < ⊤ ↔ A.Rat B f := by
  rw [Form.pole_lt_top, Bundle.bip_form, Bundle.rational_form]
  rfl

namespace Bundle.Rat

variable (hf : A.Rat B f)
include hf

theorem shadow_le_domain (hl : L ≤ A.form) :
    A.shadow L ≤ A.domain B f ↔ L.Integral B.form f := by
  rw [← A.range_fromForm hl, ← Mor.push_top, Mor.push_le_iff, ← hf.domain_pre (C := L.rep),
    top_le_iff, ((L.rep.rat_map A _).seq hf).domain_eq_top, map_fromForm,
    Mor.aid_seq, ← integral_form, L.form_rep]

theorem isDomain_iff (hl : L ≤ A.form) :
    A.form.IsDomain B.form f L ↔ A.shadow L = A.domain B f := by
  constructor
  · intro h
    obtain ⟨M, hm, e⟩ := A.exists_shadow _ hf.fiber_domain
    refine le_antisymm ((hf.shadow_le_domain hl).mpr h.integral) ?_
    rw [← e, A.shadow_le_shadow hm hl]
    exact h.greatest hm ((hf.shadow_le_domain hm).mp e.le)
  · intro e
    refine ⟨hl, (hf.shadow_le_domain hl).mp e.le, ?_⟩
    intro M hm hi
    rw [← A.shadow_le_shadow hm hl, e]
    exact (hf.shadow_le_domain hm).mpr hi

end Bundle.Rat

namespace Form.IsDomain

variable (h : A.form.IsDomain B.form f L)
include h

theorem rat : A.Rat B f :=
  Bundle.pole_lt_top.mp h.pole_lt

theorem shadow_eq : A.shadow L = A.domain B f :=
  (h.rat.isDomain_iff h.le).mp h

end Form.IsDomain
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

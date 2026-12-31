module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI

/-!
# Axis additivity of degree changes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]
variable [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] [OrdinaryAPI]

theorem axis_glue {d e} (hde : d ⊓ e = 0) {M N P Q : F.Model}
    (hmn : Near d M N) (hmp : Near e M P) (hg : Glue d e N P Q)
    (i x) : Q.axis i x + M.axis i x = N.axis i x + P.axis i x := by
  have pf (M : F.Model) := (M.axis i).pf (M.axis_l2 i)
  have dom (N : F.Model) : Score2.ind x ∈ (M.pot i).dom ↔ N.axis i x ≠ ⊥ := by
    rw [F.ord.pot_dom M N]
    exact (pf N).ind_mem _
  by_cases h : Score2.ind x ∈ (M.pot i).dom
  · have eq (N : F.Model) : N.axis i x = ↑(N.pot i (.ind x)) := by
      rw [Model.pot, (pf N).ind_val, EReal.coe_toReal _ ((dom N).mp h)]
      exact (N.axis i).ne_top x
    rw [eq, eq M, eq N, eq P, ← EReal.coe_add, ← EReal.coe_add,
      F.ord.pot_glue hde hmn hmp hg h]
  · have eq (N : F.Model) : N.axis i x = ⊥ := not_ne_iff.mp (mt (dom N).mpr h)
    rw [eq, eq M, eq N, eq P]

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

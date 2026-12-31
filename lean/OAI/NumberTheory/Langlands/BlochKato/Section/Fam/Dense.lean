module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.NumberTheory.Langlands.Score2.IndicatorDense

/-!
# Density of the joint degree domain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]
variable [AxisAPI] [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

omit [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] in
theorem Good.axis {x} (hx : F.Good x) (M : F.Model) (i) : M.axis i x ≠ ⊥ := by
  have h := F.ax.charge_le_axis M i hx.1
  rw [← F.ax.good_charge M i hx] at h
  exact ((EReal.bot_lt_coe _).trans_le h).ne'

theorem Good.ind_mem {x} (hx : F.Good x) (M : F.Model) : Score2.ind x ∈ M.pair.dom :=
  have h i := (((M.axis i).pf (M.axis_l2 i)).ind_mem x).mpr (hx.axis M i)
  ⟨h _, h _⟩

theorem Model.dense_pair (M : F.Model) : Dense M.pair.dom := by
  have pf i := (M.axis i).pf (M.axis_l2 i)
  apply Score2.dense_of_ind_dense
  · exact fun _ hx _ hy _ ht ht' =>
      ⟨M.pair.h.concave.1 hx.1 hy.1 ht ht', M.pair.v.concave.1 hx.2 hy.2 ht ht'⟩
  · exact fun _ hx _ ht =>
      ⟨((pf _).dilate_mem _ ht).mpr hx.1, ((pf _).dilate_mem _ ht).mpr hx.2⟩
  · intro a
    have eq : (0 : Score2 F.Generic).addConst a = .constant a :=
      Score2.toScore_injective (by simp [Score.addConst_eq_add])
    rw [← eq]
    exact ⟨((pf _).addConst_mem _ a).mpr (Degree.zero_mem_dom _),
      ((pf _).addConst_mem _ a).mpr (Degree.zero_mem_dom _)⟩
  · exact F.ax.dense_good.mono fun _ hx => Good.ind_mem hx M

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

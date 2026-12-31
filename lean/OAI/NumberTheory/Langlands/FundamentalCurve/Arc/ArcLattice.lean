module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.WalkCompare

/-!
# Lattice behavior of windows in the date variable
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory
open scoped Ac

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a b d : Ω → ℝ}

theorem Earlier.inf (ha : Earlier a d) (hb : Earlier b d) : Earlier (a ⊓ b) d :=
  ⟨le_inf ha.nonneg hb.nonneg, ha.measurable.min hb.measurable, inf_le_of_left_le ha.le⟩

theorem Earlier.sup (ha : Earlier a d) (hb : Earlier b d) : Earlier (a ⊔ b) d :=
  ⟨ha.nonneg.trans le_sup_left, ha.measurable.max hb.measurable, sup_le ha.le hb.le⟩

theorem Earlier.of_le {b d} (ha : Earlier a d) (hab : a ≤ b) : Earlier a b :=
  { ha with le := hab }

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C}
variable {j : Arc S T Ω} {w : NNReal} {X : C}
variable {p : Ω → ℝ → WinRead S}

namespace Shows

variable (h : j.Shows μ w d p) (ha : Earlier a d) (hb : Earlier b d)
include h ha hb

theorem den_inf (X) :
    j.den w (a ⊓ b) X = j.den w a X ⊔ j.den w b X := by
  obtain ⟨W⟩ := h.walk_zero
  have hc := ha.inf hb
  refine le_antisymm (W.le_of_ae (W.mark X hc.nonneg hc) (W.sup
    (W.mark X ha.nonneg ha) (W.mark X hb.nonneg hb)) ?_)
    (sup_le ((h.earlier ha).den_le (hc.of_le inf_le_left) _)
      ((h.earlier hb).den_le (hc.of_le inf_le_right) _))
  refine Filter.Eventually.of_forall fun z => ?_
  obtain hab | hba := le_total (a z) (b z)
  · rw [Pi.inf_apply, inf_eq_left.mpr hab]; exact le_sup_left
  · rw [Pi.inf_apply, inf_eq_right.mpr hba]; exact le_sup_right

theorem den_sup (X) :
    j.den w (a ⊔ b) X = j.den w a X ⊓ j.den w b X := by
  obtain ⟨W⟩ := h.walk_zero
  have hc := ha.sup hb
  refine le_antisymm (le_inf ((h.earlier hc).den_le (ha.of_le le_sup_left) _)
    ((h.earlier hc).den_le (hb.of_le le_sup_right) _))
    (W.le_of_ae (W.inf (W.mark X ha.nonneg ha) (W.mark X hb.nonneg hb))
      (W.mark X hc.nonneg hc) ?_)
  refine Filter.Eventually.of_forall fun z => ?_
  obtain hab | hba := le_total (a z) (b z)
  · rw [Pi.sup_apply, sup_eq_right.mpr hab]; exact inf_le_right
  · rw [Pi.sup_apply, sup_eq_left.mpr hba]; exact inf_le_left

theorem wCut_inf_den (x : S.pred X) :
    j.wCut w (a ⊓ b) x = j.wCut w a x ⊔ j.den w b X := by
  rw [← h.restrict (ha.inf hb) h.self, h.den_inf ha hb, ← sup_assoc, h.restrict ha h.self]

theorem wCut_inf (x : S.pred X) :
    j.wCut w (a ⊓ b) x = j.wCut w a x ⊔ j.wCut w b x := by
  rw [h.wCut_inf_den ha hb, ← h.restrict hb h.self, ← sup_assoc,
    sup_eq_left.mpr (h.wCut_le ha x)]

theorem wCut_sup (x : S.pred X) :
    j.wCut w (a ⊔ b) x = j.wCut w a x ⊓ j.wCut w b x := by
  obtain ⟨W⟩ := h.walk_zero
  have cut (c : Ω → ℝ) (hc : Earlier c d) :
      W.rel (j.wCut w c x) (fun z =>
        (p z (d z)).sp x ⊔ (p z (d z)).mark (c z - 0) X) := by
    rw [← h.restrict hc h.self, ← h.gCut_zero]
    exact W.sup (W.cut x) (W.mark X hc.nonneg hc)
  have hc := ha.sup hb
  refine le_antisymm (le_inf ((h.earlier hc).wCut_le (ha.of_le le_sup_left) _)
    ((h.earlier hc).wCut_le (hb.of_le le_sup_right) _))
    (W.le_of_ae (W.inf (cut _ ha) (cut _ hb)) (cut _ hc) ?_)
  refine Filter.Eventually.of_forall fun z => ?_
  obtain hab | hba := le_total (a z) (b z)
  · rw [Pi.sup_apply, sup_eq_right.mpr hab]; exact inf_le_right
  · rw [Pi.sup_apply, sup_eq_left.mpr hba]; exact inf_le_left

end Shows
end OAI.NumberTheory.Langlands.FundamentalCurve.Arc

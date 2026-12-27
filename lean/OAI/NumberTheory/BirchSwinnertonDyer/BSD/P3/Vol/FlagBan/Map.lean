module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.WSys.Preserves.Reflect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex

/-!
# Mapping propagators on flags

`propU`, `entU`, `pmU` forget flags in static/entire/moment propagators.
Faithful; moreover reflect all weight bounds.
`propQ`, `entQ`, `pmQ` take subquotients.
Also functors for high subobject, trivial flags, and complexification.
All via `WSys.Preserves`.
Compositions taking trivial flags then forgetting / taking subquotient
are identity. Complexification commutes with all these functors.
These assertions are by definitional equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.FlagBan

open Probe Probe.RAb

open Depth

universe w

variable (𝕜 : Type) [RCLike 𝕜] (P : Probe) [P.Saturated]

theorem U_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (U 𝕜 P) id where
  continuous _ _ := hom_isometry.continuous
  good h := h

theorem U_reflects : (U_preserves.{w} 𝕜 P).Reflects where
  good h := h

theorem entU_reflects : (U_preserves.{w} 𝕜 P).pentire.Reflects where
  good h := h

theorem pmU_reflects : (U_preserves.{w} 𝕜 P).pmoment.Reflects where
  good h := (PMWeight.map_iff (fun _ => U 𝕜 P)).mp h.pmweight

theorem triv_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (triv 𝕜 P) id where
  continuous _ _ := Isometry.continuous (fun _ _ => rfl)
  good h := h

theorem Q_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (Q 𝕜 P) id where
  continuous X Y := by
    apply continuous_iff_continuousAt.mpr
    intro f
    refine tendsto_iff_ocost.mpr fun t => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ((tendsto_iff_ocost.mp tendsto_id) (t-1))
      (fun _ => zero_le) (fun g => ocost_minor_le (g-f) t)
  good {I A B F} _ _ _ h := by
    obtain ⟨G,hG⟩ := weight_iff.mp h.weight
    apply of_weight
    refine weight_iff.mpr ⟨G+1, fun i t ht => (ocost_minor_le (F i) _).trans ?_⟩
    rw [Bound.Growth.add_apply, Bound.Growth.one_apply, ← add_assoc, add_sub_cancel_right]
    exact hG i t ht

theorem high_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (high 𝕜 P) id where
  continuous X Y := by
    apply continuous_iff_continuousAt.mpr
    intro f
    refine tendsto_iff_ocost.mpr fun t => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ((tendsto_iff_ocost.mp tendsto_id) t)
      (fun _ => zero_le) (fun g => ocost_restr_le (g-f) t)
  good h := ScaledWeight.of_ocost_le h.weight (fun _ => ocost_restr_le _)

theorem complexify_preserves :
    (weightSys.{w} _).Preserves (weightSys _) (complexify P) id where
  continuous _ _ :=
    hom_isometry.isEmbedding.continuous_iff.mpr
      (Ban.continuous_complex.comp hom_isometry.continuous)
  good h := (PropCat.complexify_preserves P).good ((U_preserves ℝ P).good h)

abbrev propU : PropCat (FlagBan 𝕜 P) ⥤ PropCat (Ban 𝕜 P) :=
  (U_preserves 𝕜 P).lift

abbrev propQ : PropCat (FlagBan 𝕜 P) ⥤ PropCat (Ban 𝕜 P) :=
  (Q_preserves 𝕜 P).lift

abbrev propHigh : PropCat (FlagBan 𝕜 P) ⥤ PropCat (Ban 𝕜 P) :=
  (high_preserves 𝕜 P).lift

abbrev propTriv : PropCat (Ban 𝕜 P) ⥤ PropCat (FlagBan 𝕜 P) :=
  (triv_preserves 𝕜 P).lift

abbrev propComplexify : PropCat (FlagBan ℝ P) ⥤ PropCat (FlagBan ℂ P) :=
  (complexify_preserves P).lift

abbrev entU : EntCat (FlagBan 𝕜 P) ⥤ EntCat (Ban 𝕜 P) :=
  (U_preserves 𝕜 P).pentire.lift

abbrev entQ : EntCat (FlagBan 𝕜 P) ⥤ EntCat (Ban 𝕜 P) :=
  (Q_preserves 𝕜 P).pentire.lift

abbrev entHigh : EntCat (FlagBan 𝕜 P) ⥤ EntCat (Ban 𝕜 P) :=
  (high_preserves 𝕜 P).pentire.lift

abbrev entTriv : EntCat (Ban 𝕜 P) ⥤ EntCat (FlagBan 𝕜 P) :=
  (triv_preserves 𝕜 P).pentire.lift

abbrev entComplexify : EntCat (FlagBan ℝ P) ⥤ EntCat (FlagBan ℂ P) :=
  (complexify_preserves P).pentire.lift

abbrev pmU : PMCat (FlagBan 𝕜 P) ⥤ PMCat (Ban 𝕜 P) :=
  (U_preserves 𝕜 P).pmoment.lift

abbrev pmQ : PMCat (FlagBan 𝕜 P) ⥤ PMCat (Ban 𝕜 P) :=
  (Q_preserves 𝕜 P).pmoment.lift

abbrev pmHigh : PMCat (FlagBan 𝕜 P) ⥤ PMCat (Ban 𝕜 P) :=
  (high_preserves 𝕜 P).pmoment.lift

abbrev pmTriv : PMCat (Ban 𝕜 P) ⥤ PMCat (FlagBan 𝕜 P) :=
  (triv_preserves 𝕜 P).pmoment.lift

abbrev pmComplexify : PMCat (FlagBan ℝ P) ⥤ PMCat (FlagBan ℂ P) :=
  (complexify_preserves P).pmoment.lift

end BSD.P3.Vol.FlagBan

end OAI.NumberTheory.BirchSwinnertonDyer

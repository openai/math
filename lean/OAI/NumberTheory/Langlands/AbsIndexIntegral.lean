module

public import OAI.NumberTheory.Langlands.AbsGal.AbsIndex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
open Filter Set MeasureTheory

lemma OAI.NumberTheory.Langlands.Antitone.integrableOn_Ioi_of_eventually_zero {f : ℝ → ℝ} (hf : Antitone f)
    (hz : ∀ᶠ x in atTop, f x = 0) (a : ℝ) : IntegrableOn f (Ioi a) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hz.and (eventually_ge_atTop a))
  have hab := (hb b le_rfl).2
  have hc : IntegrableOn f (Icc a b) :=
    (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have ht : IntegrableOn f (Ioi b) :=
    integrableOn_zero.congr_fun (fun x hx => (hb x (le_of_lt hx)).1.symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hab]
  exact (hc.mono_set Ioc_subset_Icc_self).union ht

namespace OAI.NumberTheory.Langlands.AbsGal

lemma integrableOn_upper_exterior (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] {J : Subgroup (AbsGal K)}
    (hj : IsOpen (J.subgroupOf (inertia K) : Set (inertia K))) (a : ℝ) :
    IntegrableOn (fun r => 1 - (J.relIndex (upper K r) : ℝ)⁻¹) (Ioi a) := by
  apply Antitone.integrableOn_Ioi_of_eventually_zero
  · intro r s hrs
    exact sub_le_sub_left (inv_anti₀
      (Nat.cast_pos.mpr (upper_relIndex_pos K hj s))
      (Nat.cast_le.mpr (antitone_upper_relIndex K hj hrs))) _
  · filter_upwards [eventually_upper_relIndex_one K hj] with r hr
    simp [hr]

end OAI.NumberTheory.Langlands.AbsGal

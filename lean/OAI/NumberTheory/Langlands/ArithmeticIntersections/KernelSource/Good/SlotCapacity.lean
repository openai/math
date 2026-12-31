module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SlotRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityDeviation

/-!
# Capacity transport through a slot

Via concentration of slopes on the slot bundle.
-/


public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter TimeGroup
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ} {z : TimeGroup G}

namespace Good

variable [T2Space G] [SecondCountableTopology G] [R.Ambient] [FocusSlopeAPI]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (hk : k.Good s m) (hw : 0 < w) (hF : F ≤ k.focusing w z)
include hk hw hF

theorem tendsto_dAbs_residue :
    Tendsto (fun f ↦ (k.residue w f).dAbs (w * scale z) / f.mass) F (𝓝 0) :=
  hk.concentration (aims_of_le hF) hw tendsto_const_nhds

theorem tendsto_slot_of_abs
    (a : Profile G → R.C → ℝ) {b : Profile G → ℝ} {x : ℝ} (hb : Tendsto b F (𝓝 x))
    (C : ℝ) (h : ∀ f (A : R.Bundle), |a f A.obj - R.rk A.obj * b f| ≤ A.dAbs (w * scale z) * C) :
    Tendsto (fun f ↦ a f (k.slot w f).obj / f.mass) F (𝓝 (k.mult * x)) := by
  have ht : Tendsto (fun f ↦ a f (k.slot w f).obj / f.mass - k.mult * b f) F (𝓝 0) := by
    have hc := (hk.tendsto_dAbs_residue hw hF).mul_const C
    rw [zero_mul] at hc
    refine squeeze_zero_norm' ?_ hc
    have ha := aims_of_le hF
    filter_upwards [ha.mass_pos, ha.rational hk.toRankLaws hw tendsto_const_nhds,
      hk.eventually_rk_slot hw hF] with f hp hr he
    rw [Real.norm_eq_abs, div_sub' hp.ne', ← mul_assoc, mul_comm f.mass k.mult, ← he,
      slot_eq_residue hr, abs_div, abs_of_pos hp, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h f _) hp.le
  simpa only [sub_add_cancel, zero_add] using ht.add (hb.const_mul k.mult)

theorem tendsto_zero_slot_of_abs (a : R.C → ℝ)
    (h : ∀ A : R.Bundle, |a A.obj| ≤ A.dAbs (w * scale z)) :
    Tendsto (fun f ↦ a (k.slot w f).obj / f.mass) F (𝓝 0) := by
  rw [← mul_zero k.mult]
  exact hk.tendsto_slot_of_abs hw hF (fun _ ↦ a) tendsto_const_nhds 1
    (fun _ A ↦ by simpa using h A)

theorem tendsto_capacity_neg_slot :
    Tendsto (fun f ↦ R.capacity (-(w * scale z)) (k.slot w f).obj / f.mass) F (𝓝 0) :=
  hk.tendsto_zero_slot_of_abs hw hF _ (fun A ↦ by
    rw [abs_of_nonneg (R.capacity_nonneg ..)]
    exact A.capacity_neg_le (w * scale z))

theorem tendsto_chi_neg_slot :
    Tendsto (fun f ↦ R.chi (-(w * scale z)) (k.slot w f).obj / f.mass) F (𝓝 0) :=
  hk.tendsto_zero_slot_of_abs hw hF _ (fun A ↦ A.abs_chi_neg_le (w * scale z))

variable {t : Profile G → ℝ} {x : ℝ}

theorem tendsto_capacity_slot [DeviationAPI] (X : R.C) (ht : Tendsto t F (𝓝 x)) :
    Tendsto (fun f ↦ R.capacity (t f) ((k.slot w f).obj ⊗ₒ X) / f.mass)
      F (𝓝 (k.mult * R.capacity (x + w * scale z) X)) :=
  hk.tendsto_slot_of_abs hw hF (fun f D ↦ R.capacity (t f) (D ⊗ₒ X))
    ((R.continuous_capacity X).continuousAt.tendsto.comp (ht.add_const (w * scale z)))
    (R.rk X) (fun f A ↦ A.abs_capacity_tensor_sub_le (w * scale z) (t f) X)

theorem tendsto_chi_slot (X : R.C) (ht : Tendsto t F (𝓝 x)) :
    Tendsto (fun f ↦ R.chi (t f) ((k.slot w f).obj ⊗ₒ X) / f.mass)
      F (𝓝 (k.mult * R.chi (x + w * scale z) X)) :=
  hk.tendsto_slot_of_abs hw hF (fun f D ↦ R.chi (t f) (D ⊗ₒ X))
    (((ht.add_const (w * scale z)).mul_const (R.rk X)).const_add (R.deg X))
    (R.rk X) (fun f A ↦ A.abs_chi_tensor_sub_le (w * scale z) (t f) X)

theorem tendsto_capacity_moment_slot [DeviationAPI] (X : R.C) :
    Tendsto (fun f ↦ R.capacity f.moment ((k.slot w f).obj ⊗ₒ X) / f.mass)
      F (𝓝 (k.mult * R.capacity (w * scale z) X)) := by
  simpa only [zero_add] using hk.tendsto_capacity_slot hw hF X (aims_of_le hF).moment

end Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

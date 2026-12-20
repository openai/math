module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set

namespace OAI.NumberTheory.BSD.RADCOM.Rotation

variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

open Classical in
/-- The vague ultralimit along `U` of the measures `R.window n`. -/
def σ (U : Ultrafilter ℝ) : Measure (Z G) :=
  if h : ∃ μ, IsFiniteMeasureOnCompacts μ ∧ VagueTendsto R.window U μ then h.choose else 0

instance (U : Ultrafilter ℝ) : IsFiniteMeasureOnCompacts (R.σ U) := by
  unfold σ
  split
  · next h => exact h.choose_spec.1
  · infer_instance

/-- Excess locus for a profile. -/
def Excess (U : Ultrafilter ℝ) (w : ℝ) (P : Profile G) : Set (Z G) :=
  {z | w < ∫ y, P (z / y) ∂(R.σ U)}

lemma mem_excess {U : Ultrafilter ℝ} {w : ℝ} {P : Profile G} {z : Z G} :
    z ∈ R.Excess U w P ↔ w < ∫ y, P (z / y) ∂(R.σ U) := Iff.rfl

/-- Cheap enlargement for profile kernels of rank `r` at width `w`. -/
def Cheap (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P →
    ∀ (b : Profile G), (∀ z, b z ≤ 1) → closure b.support ⊆ R.Excess U w P →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in U.toFilter,
      r P - r (P ⊔ (b.rt (Z.tau n)).scale h) ≤ ε * h

/-- Annihilation in case of full-band excess. -/
def BandKill (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P → Z.t ⁻¹' Icc 0 1 ⊆ R.Excess U w P → r P = 0

/-- Annihilation in case of any excess. -/
def ExcessKill (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P → (R.Excess U w P).Nonempty → r P = 0

/-- Support of *each* limit measure generates. -/
def Generates : Prop :=
  ∀ (U : Ultrafilter ℝ), U.toFilter ≤ atTop →
  ∀ (H : Subgroup (Z G)), IsClosed (H : Set (Z G)) → (R.σ U).support ⊆ (H : Set _) → H = ⊤

end OAI.NumberTheory.BSD.RADCOM.Rotation

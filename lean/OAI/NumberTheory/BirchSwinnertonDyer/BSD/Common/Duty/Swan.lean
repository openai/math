module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute

/-!
# Integrality in the presence of monodromy

Reduce to finite image on inertia by semisimplifying.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty

open MeasureTheory BSDSpec.Trace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

variable (U : Rho (GalAbs K)) {N : Subgroup (GalAbs K)} [N.Normal]
    (tr : ∀ g ∈ N ⊓ localInertia K, U.char g = U.char 1)
    (wild : (N ⊓ localInertia K) ⊓ localWild K ≤ U.ρ.ker)
    (op : IsOpen (N : Set (GalAbs K)))

local notation "I" => localInertia K

include tr op in
private theorem ss : Whole (fun r ↦ fee (FiniteRep.of U.ss.ρ) (localUpper K r)) := by
  simp_rw [← on_inertia]
  apply inertia
  apply Subgroup.isOpen_mono (H₁ := N.subgroupOf I) _ (op.preimage continuous_subtype_val)
  let J := N ⊓ I
  let T : Rho J := Rho.of (Representation.trivial ℂ J U)
  have e : (U.ss.pull J.subtype).Iso T := by
    apply (U.semisimple_ss.normal J).iso_of_char_eq
    · exact Representation.IsSemisimpleRepresentation.trivial
    · funext g
      change U.ss.char g = T.char 1
      rw [U.char_ss, tr g g.2, U.char_one, T.char_one]
      rfl
  intro g hg
  change (⟨g.1, hg, g.2⟩ : J) ∈ (U.ss.pull J.subtype).ρ.ker
  rw [e.ker_eq]
  rfl

omit [N.Normal] in
include wild op in
private theorem fee_ss {r : ℝ} (hr : 0 < r) :
    fee (FiniteRep.of U.ρ) (localUpper K r) =
      fee (FiniteRep.of U.ss.ρ) (localUpper K r) := by
  let S := localUpper K r
  have : N.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (N.quotient_finite_of_isOpen op)
  have : (U.pull S.subtype).ρ.ker.FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := N.subgroupOf S) (fun g hg ↦
      wild ⟨⟨hg,localUpper_le_inertia K r g.2⟩,localUpper_le_wild K hr g.2⟩)
  have e := (U.semisimple_ss.normal S).iso_of_char_eq
    (U.pull S.subtype).semisimple_of_kernel (funext fun g ↦ U.char_ss g.1)
  change (U.dim : ℝ) - (U.pull S.subtype).invDim = U.ss.dim - (U.ss.pull S.subtype).invDim
  rw [U.dim_ss, e.invDim_eq]

include tr wild op in
public theorem monodromy :
    ∃ m : ℕ, (∫ r in Set.Ioi (-1 : ℝ),
      (U.dim : ℝ) - (U.pull (localUpper K r).subtype).invDim) = m := by
  let V := FiniteRep.of U.ρ
  let W := FiniteRep.of U.ss.ρ
  suffices Whole (fun r ↦ fee V (localUpper K r)) from this.nat (fun _ ↦ fee_nonneg ..)
  obtain ⟨a,ha⟩ := fee_int V I
  obtain ⟨b,hb⟩ := fee_int W I
  have eq r : fee V (localUpper K r) = fee W (localUpper K r) +
      (Set.Iic 0).indicator (fun _ ↦ (a : ℝ) - b) r := by
    by_cases hr : r ≤ 0
    · simp [hr, localUpper_nonpos _ hr, ha, hb]
    · rw [Set.indicator_of_notMem (show r ∉ Set.Iic 0 from hr), add_zero]
      exact fee_ss U wild op (lt_of_not_ge hr)
  have hi : IntegrableOn ((Set.Iic 0).indicator (fun _ ↦ (a : ℝ) - b)) (Set.Ioi (-1 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrableOn_const measure_Ioc_lt_top.ne
  simp_rw [eq]
  have h : Whole (fun r ↦ fee W (localUpper K r)) := ss U tr op
  obtain ⟨z,hz⟩ := h.area
  refine ⟨h.integrable.add hi, z + (a - b), ?_⟩
  rw [integral_add h.integrable hi, hz, setIntegral_indicator measurableSet_Iic,
    Set.Ioi_inter_Iic, setIntegral_const]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty

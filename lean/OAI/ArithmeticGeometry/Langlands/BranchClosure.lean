module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI

import OAI.NumberTheory.Langlands.NormCp
import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchProof.BranchProduct

/-!
# Closure of global branch API
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberField
namespace AinfOrder.BranchProof

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem match_exists {σ τ : K →+* Cp p} {j k : ℤ} (h : σ ≠ τ ∨ j ≠ k) :
    ∃ r, BoxMatch p (branch p σ j) (branch p τ k) r := by
  obtain rfl|hne := eq_or_ne j k
  · have he := (dvd σ j _).not.mp (not_dvd (h.resolve_right (not_not.mpr rfl)) j)
    obtain ⟨q,hq⟩ := Cp.exists_depth_rat he
    use radius p j * q
    rw [(boxEval σ j).match_iff, Rat.cast_mul, ← mul_assoc, rad_mul, one_mul, hq]
  · obtain hs|hs := eq_or_ne (sheet p σ j) (sheet p τ k)
    · obtain ⟨π,e,hu⟩ := uniform_exists σ
      exact ⟨_, match_diff_index hu hs hne⟩
    · exact ⟨_, match_diff hs⟩

theorem branch_info (σ : K →+* Cp p) (j : ℤ) : BoxBranchInfo σ j where
  letter := letter σ j
  dvd := dvd σ j
  eval_le := bound σ j
  phi := phi_branch σ j
  mem_slice := (boxEval σ j).slice
  match_iff := (boxEval σ j).match_iff
  match_p := match_p σ j
  match_diff := match_diff
  match_exists := match_exists
  sheet_iff := sheet_iff σ j
  idem := (iso σ j).idem
  isolates := (iso σ j).isolates
  eval_idem_same := idem_same σ j
  eval_idem_diff := idem_diff σ j
  phi_idem := phi_idem σ j
  sheet_represent := sheet_represent σ j

theorem sheet_info {σ : K →+* Cp p} {π : 𝓞 K} {e : ℕ}
    (hu : Uniform σ π e) (j : ℤ) : BoxSheetInfo σ j π e where
  match_diff_index := match_diff_index hu
  match_eq_index := match_eq_index hu
  max_diff := max_diff hu
  multiplicity := multiplicity j hu
  uniform := uniform hu
  monic := (model j hu).monic
  degree := (model j hu).degree
  equation := (model j hu).equation
  eis := (model j hu).eis
  generate := (model j hu).generate
  motionInfo hd hy := (model j hu).motionInfo hd hy
  assoc := assoc j hu
  digit_dvd := digit_dvd j hu
  digit_assoc := digit_assoc j hu

end AinfOrder.BranchProof
open AinfOrder.BranchProof

public theorem boxBranchAPI : BoxBranchAPI where
  branch := branch_info
  uniform σ := uniform_exists σ
  sheet := sheet_info
  cover I hI j := cover j I hI
  product p _ K _ _ _ j := by
    simpa only [xi, map_sub, map_natCast, boxScale, radius] using product p K j
  extension f σ j _ := extension σ j f

end OAI.ArithmeticGeometry.Langlands

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pos
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Ratio

/-! Coefficients after positivity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common
open scoped Topology ComplexOrder



theorem Goal.coeff {E} (h : Goal E) : E.leadingCoeff = E.B := by
  rw [← h.2]
  exact (RCLike.norm_of_nonneg' E.leadingCoeff_pos.le).symm

theorem Goal.hasLead {E} (h : Goal E) :
    HasLead (fun z => E.entireL (1+z)) E.rank E.B := by
  rw [← h.1, ← h.coeff]
  exact E.hasLead_entireL

theorem Goal.coefficients {E} (h : Goal E) :
    analyticOrderAt E.entireL 1 = E.rank ∧
    iteratedDeriv E.rank E.entireL 1 / E.rank.factorial = E.B :=
  E.hasLead_entireL_iff _ _ |>.mp h.hasLead


variable {ι : Type*} [Fintype ι]
variable (E : ι → EC ℚ) (n : ι → ℤ)

lemma lead_pos : 0 < lead E n :=
  Finset.prod_pos fun i _ => zpow_pos (E i).leadingCoeff_pos _

lemma lead_term :
    HasLead (fun z => ∏ i, (E i).entireL (1+z) ^ n i) (an E n) (lead E n) :=
  HasLead.prod _ fun i _ => (E i).hasLead_entireL.zpow _


variable {E n}

theorem Verified.coeff (h : Verified E n) : lead E n = ∏ i, ((E i).B : ℂ) ^ n i := by
  rw [← show (‖lead E n‖ : ℂ) = lead E n from RCLike.norm_of_nonneg' (lead_pos E n).le, h.norm_eq]
  simp

theorem Verified.hasLead (h : Verified E n) :
    HasLead (fun z => ∏ i, (E i).entireL (1+z) ^ n i) (gap E n) (∏ i, ((E i).B : ℂ) ^ n i) := by
  rw [← h.order, ← h.coeff]
  exact lead_term E n


/-- Removable at one with value c ≠ 0. -/
def Extends (q : ℂ → ℂ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ ∃ f, AnalyticAt ℂ f 1 ∧ f 1 = c ∧ q =ᶠ[𝓝[≠] 1] f

theorem Verified.extends_of_gap_eq_zero (h : Verified E n) (h0 : gap E n = 0) :
    Extends (fun s => ∏ i, (E i).entireL s ^ n i) (∏ i, ((E i).B : ℂ) ^ n i) := by
  obtain ⟨f,hf,hc,he⟩ := lead_factor E n
  rw [← h.coeff]
  refine ⟨(lead_pos E n).ne', f,hf,hc,?_⟩
  filter_upwards [he] with s hs
  simpa [h.order,h0] using hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

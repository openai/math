module

public import OAI.NumberTheory.Langlands.FinPlace.Selection
public import OAI.NumberTheory.Langlands.PlacesContactSum
public import OAI.NumberTheory.Langlands.PhaseData.ContactLE
import OAI.NumberTheory.Langlands.FinPlace.Absolute

/-!
# Per-label contacts on sheets
-/

public section

namespace OAI.NumberTheory.Langlands.FinPlace

theorem contactLE [LocalContactSum]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K) (S) :
    v.phaseData.ContactLE S (logPrime v.p + Real.log (Module.finrank ℚ K)) := by
  refine PhaseData.ContactLE.subset ?_ v.phaseData_valid (Finset.subset_univ _)
  intro g _
  rw [Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft g)) (v.phaseData.contact g) v.contact
    (fun x => rfl)]
  exact v.sum_contact_le

open GField

variable {K₀ K : GField} (v : FinPlace K) (h : K₀ ≤ K)
variable {S : Finset K₀.G}

theorem contact_lifts_tame (hp : ¬ v.p.val ∣ v.relE h) (hs : (v.below h).Pickets S)
    {x y} (hx : x ∈ lifts h S) (hy : y ∈ lifts h S) (hne : x ≠ y) (hr : v.row x = v.row y) :
    v.phaseData.contact x y = v.phaseData.L / v.phaseData.e := by
  rw [phaseData_contact, phaseData_L, phaseData_e, ramIdx_rat]
  rw [← card_inertiaKer] at hp
  have hm := (v.row_eq_iff_inertiaKer h hs hx hy).mp hr
  exact v.contact_tame _ hm.1 (mul_inv_eq_one.not.mpr hne) hp hm

theorem contactLE_lifts_tame (hp : ¬ v.p.val ∣ v.relE h) (hs : (v.below h).Pickets S) :
    v.phaseData.ContactLE (lifts h S) (logPrime v.p) := by
  let P := v.phaseData
  have hP : P.Valid := v.phaseData_valid
  have hl : 0 < P.L := lt_of_lt_of_le (by norm_num) hP.L_bound
  have he : 0 < (P.e : ℝ) := by exact_mod_cast hP.e_pos
  intro x hx
  rw [← PhaseData.sum_contact_fiber hP]
  let F := P.fiber (lifts h S) (P.row x)
  have hc : F.card ≤ P.e := by
    rw [(v.regular_lifts h hs).count (show F.Nonempty from ⟨x, PhaseData.mem_fiber.mpr ⟨hx, rfl⟩⟩)]
    exact Nat.le_of_dvd hP.e_pos ⟨_, (v.relE_mul h).symm⟩
  calc
    _ ≤ ∑ _y ∈ F, P.L / P.e := Finset.sum_le_sum fun y hy => by
      obtain ⟨hy, hr⟩ := PhaseData.mem_fiber.mp hy
      by_cases hxy : x = y
      · rw [hxy, hP.contact_self]
        positivity
      exact (v.contact_lifts_tame h hp hs hx hy hxy hr.symm).le
    _ ≤ P.e * (P.L / P.e) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = P.L := mul_div_cancel₀ _ he.ne'

end OAI.NumberTheory.Langlands.FinPlace

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Series
import OAI.NumberTheory.BirchSwinnertonDyer.Unique

/-!
# All positive ordinates determine the page
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Complex Filter Set Topology
open scoped ComplexOrder
open BSDSpec.Taylor Page

variable [HalfPlane] (E F : EC ℚ)

private theorem bn : (E.page.B:ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr E.page_series.leading_pos.ne'

private theorem A_eq (h : ∀ z, E.page.H z / E.page.B = F.page.H z / F.page.B) :
    E.page.A = F.page.A := by
  apply ofReal_injective
  apply tendsto_nhds_unique E.page_ratio_lim
  refine F.page_ratio_lim.congr' (Eventually.of_forall fun x => ?_)
  have e (P : EC ℚ) : P.page.H (x+1) / ((x+1)*P.page.H x) =
      (P.page.H (x+1) / P.page.B) / ((x+1)*(P.page.H x / P.page.B)) := by
    rw [← mul_div_assoc, div_div_div_cancel_right₀ P.bn]
  dsimp only
  rw [e,e,h,h]

private theorem relate
    (h : ∀ z, E.page.u z / E.page.B = F.page.u z / F.page.B)
    (hle : E.page.r ≤ F.page.r) :
    E.page.r = F.page.r ∧ E.page.B = F.page.B := by
  let k := F.page.r - E.page.r
  have eq : F.page.r = E.page.r + k := by omega
  have lim : Tendsto (fun x : ℝ => ((x:ℂ)⁻¹)^k) atTop (𝓝 (0^k)) := by
    simpa using ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).pow k
  have e : (1:ℂ) / E.page.B = 0^k * (1 / F.page.B) := by
    apply tendsto_nhds_unique (E.page_L_lim.div_const _)
    apply (lim.mul (F.page_L_lim.div_const _)).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Page.L,Page.L,add_sub_cancel_left,mul_div_assoc,mul_div_assoc,h,eq,pow_add]
    have hx' : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [inv_pow, mul_assoc, mul_left_comm, inv_mul_cancel_left₀ (pow_ne_zero _ hx')]
  by_cases hk : k = 0
  · exact ⟨by omega, by simpa [hk] using e⟩
  · simp [hk,E.bn] at e

theorem page_of_m (hm : ∀ t, 0 < t → E.page.m t = F.page.m t) :
    E.page = F.page := by
  have h (z) : E.page.H z / E.page.B = F.page.H z / F.page.B := by
    apply (E.page_series.product z).unique
    refine (F.page_series.product z).congr_fun fun t => ?_
    rw [hm t t.prop]
  have ha := E.A_eq F h
  have hu (z) : E.page.u z / E.page.B = F.page.u z / F.page.B := by
    rw [Page.u,Page.u,ha,mul_div_assoc,mul_div_assoc,h]
  have hh : E.page.r = F.page.r ∧ E.page.B = F.page.B := by
    rcases le_total E.page.r F.page.r with hl|hl
    · exact E.relate F hu hl
    · obtain ⟨hr,hb⟩ := F.relate E (fun z => (hu z).symm) hl
      exact ⟨hr.symm,hb.symm⟩
  refine eq_page ha (by rw [page_rootNumber,page_rootNumber,hh.1]) hh.1 ?_
  funext z
  have := h z
  rwa [hh.2,div_left_inj' F.bn] at this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains

-- internal

/-!
# Inward cones on the lab domain

The domain in lab coordinates is obtained from the
stage one by a time-preserving diffeomorphism.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts

set_option autoImplicit false

open Set Filter
open scoped Topology
open Cyl ER

variable {c : Source.Config} {p : Play c} {k : ℕ∞}

/-! ## Lab domain cones -/

lemma lab_lip (h : p.Charts k) (hk : 1 ≤ k)
    {I : Set ℝ} (hI : LipDomain (p.slab I)) : LipDomain (p.lab I) := /-impl-/ by
  change LipDomain (h.homeo '' _)
  rw [h.homeo.image_eq_preimage_symm]
  refine hI.preimage (f := p.psi) (fun x _ => ?_)
  have ha := ((h.lower hk).psi_reg x).hasStrictFDerivAt (by simp)
  have hb := ((h.lower hk).phi_reg (p.psi x)).hasStrictFDerivAt (by simp)
  refine ⟨_, ha, fun y => ⟨fderiv ℝ p.phi (p.psi x) y, ?_⟩⟩
  have he := ha.hasFDerivAt
  nth_rw 2 [← h.phi_psi x] at he
  have hd := he.comp _ hb.hasFDerivAt
  rw [show p.psi ∘ p.phi = id from funext h.psi_phi] at hd
  change ((fderiv ℝ p.psi x).comp (fderiv ℝ p.phi (p.psi x))) y = _
  rw [hd.unique (hasFDerivAt_id _)]
  rfl

lemma domain_cones (h : p.Charts k) (hk : 1 ≤ k) (hs : p.Valid) :
    ∃ δ > 0, CommonCones {p.domain} δ := /-impl-/ by
  -- Compact slab with unit padding
  let I := Icc (-1) (p.L + 1)
  have hl : LipDomain (p.lab I) := h.lab_lip hk (hs.lip_Icc (by linarith only [hs.pos]))
  have hc : IsCompact (p.lab I) :=
    (hs.compact_slab isCompact_Icc).image h.homeo.continuous
  obtain ⟨δ, hd, hg⟩ := hl.commonCones hc.isBounded
  let r := min δ 1
  have hr : 0 < r := lt_min hd one_pos
  refine ⟨r/2, half_pos hr, fun x => ?_⟩
  obtain ⟨n, hlo, _⟩ := existsUnique_add_zsmul_mem_Ico hs.pos (x 0) 0
  let z := X.cons (d := 3) (n*p.L) 0
  have hm : (x + z) 0 ∈ Ico 0 p.L := by simpa [z] using hlo
  obtain ⟨v, hv, hin⟩ := hg.mono (min_le_left δ 1) (x + z)
  refine ⟨v, hv, ?_⟩
  rintro _ rfl
  refine .of_mem (half_lt_self hr) (fun y hy hyx w hw a ha => ?_)
  have he : dist (y + z) (x + z) ≤ r := by simpa only [dist_add_right] using hyx.le
  have ht := (dist_le_pi_dist _ _ 0).trans (he.trans (min_le_right ..))
  rw [Real.dist_eq] at ht
  have hy' : y + z ∈ p.lab I :=
    (Charts.lab I).mpr ⟨(h.domain_shift hs n).mpr hy, by
      constructor <;> linarith only [hm.1, hm.2, abs_le.mp ht]⟩
  apply (h.domain_shift hs n).mp
  rw [add_right_comm y]
  exact ((Charts.lab I).mp (interior_subset (hin _ rfl _ (subset_closure hy') he _ hw.le _
    ⟨ha.1, ha.2.le⟩))).1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts

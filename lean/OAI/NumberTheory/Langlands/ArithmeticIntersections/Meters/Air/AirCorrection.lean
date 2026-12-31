module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirKernel

/-!
# Digit discrepancy to the kernel is rank-zero; cost is integrated kernel colength
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open ArithmeticGeometry.Langlands

open Real Set MeasureTheory Filter
open scoped Topology
open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}
variable (xs : List (Note p D Z r)) (z : Z)

variable [Finite D] [PPower p D] [PeriodAPI]
local notation "G" => fiber p (DA p D)

theorem seam {u} (hu : u ∈ Ioc r.start (r.start + logP p)) :
    IsLat (lattice xs z u) ∧ IsLat (kernel xs z u) ∧
    (G).rank (lattice xs z u) (kernel xs z u) = 0 := by
  obtain ⟨a,b,h⟩ := ((periodic xs z).shell_iff _ |>.mpr (shell xs z)).bounded
  have h := h hu
  have L := h.isLat
  have K : IsLat (kernel xs z u) :=
    ⟨0,_,between_std_iff.mpr ⟨h.1.trans (under xs z hu),kernel_le ..⟩⟩
  refine ⟨L,K,((G).rank_eq_zero_iff L K).mpr ⟨(G).gap_of_le L K (under xs z hu),?_⟩⟩
  rw [← (G).delta_zero (kernel xs z u)]
  apply tendsto_nhds_unique ((G).continuous_gap_delta K L |>.continuousAt |>.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun e he => ?_)
  exact ((G).gap_of_le (K.shift e) L (under_eps xs z hu he)).symm

/-- Positive kernel correction in log-frequency coordinates
  (`exp u du` = `|dr|/r²`). The sensor adds minus half this cost. -/
theorem correction :
    (physical p D).cost (lattice xs z) =
      ∫ u in Ioc r.start (r.start + logP p), exp u * boxGap p (std p _) (kernel xs z u) := by
  obtain ⟨_,h⟩ := window xs
  have h := (h z).lo
  rw [(physical p D).delta_zero] at h
  rw [Geometry.cost, h, sub_zero]
  rw [show (physical p D).gap (physical p D).std (lattice xs z) =
      gapOn (fun _ => std p _) (lattice xs z) r.start (r.start + logP p) from
    (PeriodFacts.gap fPeriodic_std (periodic xs z)
      (physical p D).valid_std (shell xs z) _).symm]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  obtain ⟨L,K,h⟩ := seam xs z hu
  exact congrArg (exp u * ·) ((G).gap_congr_right (isLat_std ..) L K h)

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

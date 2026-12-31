module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathFlightSign
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Regularity for outward chamber metrics

Passing to ray clock coordinates for the laser path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight

set_option autoImplicit false

@[expose] public section

open SmoothBranching.Extensions

open Cyl Ultra
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

variable {g : Fabric} {p : ℕ}

theorem gout_period (h : Echo p g) (b : Bool) (m : ℤ) :
    Function.Periodic (gout b g) (tx (Cyl.shift (m*p)) 0) := by
  have hp : Function.Periodic (gout b g) (tx (Cyl.shift p) 0) := h.gout b
  have he : tx (Cyl.shift (m*p)) (0 : V 3) = m • tx (Cyl.shift p) 0 := by
    funext i
    cases i using Fin.cases <;> simp [shift_mul]
  rw [he]; exact hp.zsmul _

theorem gout_cd {k : ℕ∞ω} (hk : k ≤ ∞) (h : IsCd k g) (b : Bool) :
    ContDiff ℝ k (gout b g) :=
  contDiff_iff_contDiffAt.mpr fun z ↦
    (EAlg.mat.contDiff.comp_contDiffAt z
      ((h.contDiffAt (putAt_ne b z)).comp z ((contDiff_putAt b).of_le hk).contDiffAt)).pull
    ((contDiff_putJac b).of_le hk).contDiffAt

variable {k : ℕ} {f : Hy Fabric}

theorem Drift.goutC' (h : Drift k p f g) (hg : IsCd k g) (b : Bool) (z : V 4) :
    TendsCAt k uf (fun _ ↦ gout b f) (gout b g) z := by
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have ha : ContDiffAt ℝ k (putAt b) z := ((contDiff_putAt b).of_le hk).contDiffAt
  have hm := (ha.tendsCAt.andThen
    (of_cdGauge_tendsto hg h.tendsto _ (putAt_ne b z))).andThen
      EAlg.mat.contDiff.contDiffAt.tendsCAt
  exact (hm.prodMk ((contDiff_putJac b).of_le hk).contDiffAt.tendsCAt).andThen
    (contDiffAt_fst.pull contDiffAt_snd).tendsCAt

theorem Drift.goutC (h : Drift k p f g) (hg : (cdGauge k).mem g) (b : Bool) (z : V 4) :
    TendsCAt k uf (fun _ ↦ gout b f) (gout b g) z := by
  obtain ⟨_,hb⟩ := hg
  exact h.goutC' hb.isCd b z

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight

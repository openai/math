module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstHeatDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Round trip through a hot lab

The lab and inverse lab charts are smooth and invertible, jointly in
plot and coordinates. Use at a single time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

public section

open Ep Wedge Filter Topology Function

variable [Epoch]

section
variable {S : Stage} {x : X 4}

theorem lab_back (hx : S.Aligned (x 0)) (c : ℝ) : S.lab c (S.labInv c x) = x := /-impl-/ by
  unfold Stage.lab Stage.labInv
  rw [comp_apply, comp_apply, com_uncom]
  exact Source.chart_unchart hx.1

theorem back_lab (hx : S.Aligned (x 0)) (c : ℝ) : S.labInv c (S.lab c x) = x := /-impl-/ by
  have h : S.back (S.lab c x) = com Cyl.focus rates c x :=
    Source.unchart_chart hx.1
  exact (congrArg _ h).trans (uncom_com ..)

end

variable {n : ℕ} {S : ℋ (X n → Stage)} {p pc : ℋ (X n)} {R : ℋ ℝ} {x : ℋ (X 4)}

lemma Lit.round (h : Lit S p (x 0) R pc) (c : ℋ ℝ) :
    Ev (∀ᶠ z in 𝓝 (p, x),
      (S z.1).labInv c ((S z.1).lab c z.2) = z.2 ∧
      (S z.1).lab c ((S z.1).labInv c z.2) = z.2) := /-impl-/ by
  evt [h.aligned] with ha
  have cont : ContinuousAt (fun z : X n × X 4 => (z.1, z.2 0)) (p, x) := by fun_prop
  filter_upwards [cont.eventually ha] with z hz
  exact ⟨back_lab hz _, lab_back hz _⟩

variable (h : Hot S p (x 0) R pc)
include h

theorem lab_uc (c : ℋ ℝ) :
    UCAt ⊤ (uncurry fun q => (S q).lab c) (p, x) := /-impl-/ by
  let G : ℋ (X n × X 4 → X n × X 4) := fun v => (v.1, com Cyl.focus rates c v.2)
  refine (h.chart (x := com Cyl.focus rates c x) (Ev.all rfl)).comp (f := G) (x := (p, x)) ?_
  exact UCAt.of_ev (Ev.all (contDiffAt_fst.prodMk ((com_reg _ _ _ _).chain contDiffAt_snd)))

theorem inv_uc (c : ℋ ℝ) :
    UCAt ⊤ (uncurry fun q => (S q).labInv c) (p, x) := /-impl-/
  UCAt.comp (g := uncom Cyl.focus rates c) (UCAt.of_ev (Ev.all (uncom_reg _ _ _ _)))
    (h.back (x := x) (Ev.all rfl))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

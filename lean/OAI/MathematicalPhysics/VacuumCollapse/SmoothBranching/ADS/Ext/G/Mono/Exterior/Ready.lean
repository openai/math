module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Coefficient estimates in the exterior problems
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Exterior.Ready

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc AxK

variable [Zoom]

variable {E : Exterior} (h : E.Ready)

include h

theorem range : E.r ∈ Set.Icc (σG/2) wallFee :=
  ⟨le_trans (by norm_num) h.rate.1, h.rate.2.trans (by norm_num [wallFee])⟩

theorem span : E.e ∈ Set.Icc (-1) 1 :=
  ⟨le_trans (by norm_num) (h.ground.mem.1.trans h.mem.1), h.mem.2⟩

theorem physical_symm (x : KV 4) : (E.physical x).IsSymm :=
  ((h.ground.symm x).smul _).map _

section
variable [SpoolTheory]

theorem belt : G.Belt E.r wallFee (E.b.Sea E.e) :=
  belt_sea h.ground.ticks h.ground.frugal ⟨le_trans (by norm_num) h.range.1,h.range.2⟩ h.span

theorem cozy : E.sea.Cozy := h.belt.cozy

theorem full {I : Type} {D : Desk I (KV 4)} (m : D.M = E.sea) : Patch D E := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [m]
  · exact h.cozy
  · exact wallFee_pos.le
  · exact le_rfl

theorem dom : E.sea.s ⊆ E.b.Dom E.e₀ :=
  fun x hx => ice_disc_dom h.ground.ticks h.ground.frugal h.span hx.1 h.ground.mem.2
    (show High _ (x-x) by rw [sub_self]; exact .zero)

end

variable [PorchTheory]

theorem brine : Porch.Brine E.b E.g E.f E.r E.e :=
  h.ground.report.sea h.range h.mem

theorem physical : Fringe E.sea.pad (-100*σG) E.physical :=
  .matrix fun i j => ((h.brine.physical_fee.entry i j).ofK).mono (by norm_num [wallFee])

theorem physical_inv : Fringe E.sea.pad (-100*σG) (fun x => (E.physical x)⁻¹) := by
  have e : Fringe E.sea.pad 0 (fun x => ((Porch.physical E.g x)⁻¹).map KC.ofK) :=
    .matrix fun i j => (h.brine.physical_inv.entry i j).ofK
  exact (e.mono (by norm_num)).congr fun _ _ =>
    (EE.Spot.inv_map_field (algebraMap K KC) _).symm

theorem physical_det [SpoolTheory] {x} (hx : x ∈ E.sea.s) : (E.physical x).det ≠ 0 := by
  change ((algebraMap K KC).mapMatrix ((omega x ^ 2)⁻¹ • E.g x)).det ≠ 0
  rw [← RingHom.map_det, Matrix.det_smul, Ne, map_eq_zero]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (omega_pos_sea hx).ne')))
    (h.ground.report.metric (h.dom hx)).det.low.ne_zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Exterior.Ready

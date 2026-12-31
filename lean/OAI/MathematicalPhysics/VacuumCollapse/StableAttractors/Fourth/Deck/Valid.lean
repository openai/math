module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Coefficient agreement off shutter
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.Valid

set_option autoImplicit false

public section
noncomputable section

open Axial Filter Topology

variable {d : Deck} (hd : d.Valid)
include hd

lemma nhds_off (x : X 4) (hx : x ∈ d.dom) (hu : d.w < |x 0|) :
    ∀ᶠ y in 𝓝 x, y ∈ d.dom ∧ d.w < |y 0| :=
  (hd.act.open_dom.eventually_mem hx).and
    ((continuous_apply 0).abs.continuousAt.eventually (lt_mem_nhds hu))

lemma J_off (x : X 4) (hx : x ∈ d.dom) (hu : d.w < |x 0|) :
    d.act.J x = d.host.J x := by
  have h : d.act.y =ᶠ[𝓝 x] d.host.y :=
    (hd.nhds_off x hx hu).mono fun y hy => (hd.off y hy.1 hy.2).1
  unfold Box.J jac
  rw [h.fderiv_eq]

/-- Agreement for every generated coefficient (also after regular derivatives). -/
lemma generated_off {f : CF} (hf : Generated f) (x : X 4)
    (hx : x ∈ d.dom) (hu : d.w < |x 0|) :
    f d.act x = f d.host x := by
  obtain ⟨n, h⟩ := hf
  induction h generalizing x with
  | g i => unfold CF.g; rw [(hd.off x hx hu).2.1]
  | u i j => unfold CF.u ER.tensor; rw [(hd.off x hx hu).2.1]
  | inv00 =>
    change (CF.u _ _ d.act x)⁻¹ = (CF.u _ _ d.host x)⁻¹
    unfold CF.u ER.tensor
    rw [(hd.off x hx hu).2.1]
  | aux i => unfold CF.aux; rw [(hd.off x hx hu).2.2.1]
  | fr a i => unfold CF.fr; rw [hd.J_off x hx hu, (hd.off x hx hu).2.2.2.2.2 a]
  | depth => exact (hd.off x hx hu).2.2.2.1
  | depth_inv => exact congrArg Inv.inv (hd.off x hx hu).2.2.2.1
  | scale => exact (hd.off x hx hu).2.2.2.2.1
  | scale_inv => exact congrArg Inv.inv (hd.off x hx hu).2.2.2.2.1
  | @reg i n f _ ih =>
    have e : f d.act =ᶠ[𝓝 x] f d.host :=
      (hd.nhds_off x hx hu).mono fun y hy => ih y hy.1 hy.2
    unfold CF.reg Box.reg
    simp only [hd.J_off x hx hu, pd_congr _ e]
  | rat => rfl
  | add _ _ ih jh => exact congrArg₂ (·+·) (ih x hx hu) (jh x hx hu)
  | mul _ _ ih jh => exact congrArg₂ (·*·) (ih x hx hu) (jh x hx hu)
  | congr _ e ih =>
    rw [← e d.act hd.act hx, ← e d.host hd.host (show x ∈ d.host.dom by rwa [hd.same])]
    exact ih x hx hu
  | mono _ _ ih => exact ih x hx hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.Valid

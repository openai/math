module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

-- internal

/-! # Passing matrix operations to limits -/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto

set_option autoImplicit false

open _root_.Filter

open StableAttractors StableAttractors.Mat Topology

variable {ι : Type*} {l : Filter ι} {d e n : ℕ}

theorem mm {f : ι → Mat d e} {m : ι → Mat e n} {a b}
    (hf : Tendsto f l (𝓝 a)) (hm : Tendsto m l (𝓝 b)) :
    Tendsto (fun i => (f i).mm (m i)) l (𝓝 (a.mm b)) := /-impl-/
  ((smooth_mm.continuous.tendsto (a, b)).comp (hf.prodMk_nhds hm) :)

theorem mv {f : ι → Mat d e} {m : ι → X e} {a b}
    (hf : Tendsto f l (𝓝 a)) (hm : Tendsto m l (𝓝 b)) :
    Tendsto (fun i => (f i).mv (m i)) l (𝓝 (a.mv b)) := /-impl-/
  ((smooth_mv.continuous.tendsto (a, b)).comp (hf.prodMk_nhds hm) :)

theorem pull_vc {f : ι → Mat d} {m : ι → Mat d e} {a b}
    (hf : Tendsto f l (𝓝 a)) (hm : Tendsto m l (𝓝 b)) :
    Tendsto (fun i => (f i).pull (m i)) l (𝓝 (a.pull b)) := /-impl-/
  ((smooth_pull.continuous.tendsto (a, b)).comp (hf.prodMk_nhds hm) :)

theorem tp {f : ι → Mat d e} {a} (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i).tp) l (𝓝 a.tp) := /-impl-/
  ((smooth_tp.continuous.tendsto a).comp hf :)

theorem mat_inv {f : ι → Mat d} {a} (hf : Tendsto f l (𝓝 a)) (ha : a.det ≠ 0) :
    Tendsto (fun i => (f i).inv) l (𝓝 a.inv) := /-impl-/
  ((Mat.continuousAt_inv ha).tendsto.comp hf :)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto

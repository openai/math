module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Reflected delay schedule

The adjoint sensor has zeroth order because derivative reads can be
integrated by parts; in particular it still acts within the very same
window, now reflected in time.
-/

set_option autoImplicit false

public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith
open Stabilization.Branching Stabilization.Branching.Ha

open Set SmoothBranching.WJ Stabilization.Branching.WJ Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {span pad : ℝ}

lemma slabNo_neg_of_lt (h : 0 < span) {t : ℝ} (ht : (slabNo span t : ℝ) * span < t) :
    slabNo span (-t) = -(slabNo span t) - 1 := by
  rw [slabNo_eq_iff h]
  push_cast
  constructor
  · rarith [lt_slabNo_add h t]
  · rarith [ht]

variable {E : Type*} [Zero E] {u : Ground E}

lemma Early.rev (h : Early span pad u) (hs : 0 < span) (hp : 0 < pad) :
    Late span pad u.rev := by
  intro t x hx
  obtain ⟨a,b⟩ := h _ _ hx
  rw [show slabNo span t = -(slabNo span (-t)) - 1 from
    by simpa only [neg_neg] using slabNo_neg_of_lt hs (t := -t) (by rarith [a,hp])]
  push_cast
  constructor
  · rarith [b]
  · rarith [a]

lemma Late.rev (h : Late span pad u) (hs : 0 < span) (hp : 0 < pad) :
    Early span pad u.rev := by
  intro t x hx
  obtain ⟨a,b⟩ := h _ _ hx
  rw [show slabNo span t = -(slabNo span (-t)) - 1 from
    by simpa only [neg_neg] using slabNo_neg_of_lt hs (t := -t) (by rarith [a,hp,hs])]
  push_cast
  constructor
  · rarith [b]
  · rarith [a]

namespace Delay
open Stabilization.Branching.Ha.Delay
variable {I : Type} {d : Delay I} {i : ℕ}

lemma demodSensor_zero {t x} (h : (d.sensor i).uncurry =ᶠ[𝓝 (tx t x)] 0) :
    d.demodSensor i t x = 0 := by
  have hv : d.sensor i t x = 0 := by simpa using h.self_of_nhds
  simp [demodSensor, hv, pd, h.fderiv_eq]

lemma demodSensor_early (h : Early d.span pad (d.sensor i)) (hs : 0 < d.span)
    (hp : 0 < pad) : Early d.span pad (d.demodSensor i) := by
  intro t x hx
  have ht : tx t x ∈ tsupport (d.sensor i).uncurry := by
    by_contra h
    exact hx (demodSensor_zero (notMem_tsupport_iff_eventuallyEq.mp h))
  simpa only [tx_zero] using h.tsupport hs hp ht

lemma Timed.dual (h : d.Timed pad) (hs : 0 < d.span) (hp : 0 < pad) :
    d.dual.Timed pad where
  sensor i _ _ hx := (h.sender i).rev hs hp _ _ fun hz => hx (Prod.ext hz rfl)
  sender i := (demodSensor_early (h.sensor i) hs hp).rev hs hp

end Delay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

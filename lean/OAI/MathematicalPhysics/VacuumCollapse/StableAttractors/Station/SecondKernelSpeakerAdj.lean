module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Trip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelForce
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Amp

-- internal

/-!
# Adjoint fields: representation and echo of the response

Basic API for the adjoint fields in [V] I1, as weak fields on
`s.clear` (off-puncture, in aligned coordinates). See
`Trace` for the definitions, `Amplifier` for the proof.

In particular these represent the unstable-output functional on
stress inputs tested in that domain. We use the metric pairing
expression — dualizing as if they were metric variations — so
that in [V] J, under further hypotheses, we really can establish
a linearized vacuum equation for them.

See `Studio` also, for further facts including wavefront
transversality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

public section
noncomputable section

open Kernel Beat Weak ER MeasureTheory Veil Filter
variable {c : Source.Config}

/-- Representation of the unstable output by the adjoint fields on the
open punctured domain. -/
structure Adjoints (s : Station c) : Prop where
  clear_shift (n : ℤ) (x) : x + X.cons (n*s.L) 0 ∈ s.clear ↔ x ∈ s.clear
  valid (v) : WOn (s.adjointField v) s.clear
  exterior (v) {x} : x ∈ s.clear → 0 < hgap s x → WEq (s.adjointField v) 0 x
  linear [Tick] {x} : x ∈ s.clear →
    IsLinearMap ℝ (fun v => s.adjointField v x)
  acceleration_test {f} : Test s.clear f →
    Test Set.univ (s.labFromStress f)
  pairing {f} : Test s.clear f → ∀ v,
    wlim (∫ x, stressPair (s.orbit.pull x) (s.adjointField v x) (f x) (x 0)) =
      v (s.orbit.retU (s.labFromStress f))
  ret_echo {f} : Test s.clear f →
    s.orbit.act (s.orbit.retU (s.labFromStress (ER.shift (-s.L) f))) =
      s.orbit.retU (s.labFromStress f)

variable [c.Ready] {s : Station c}

theorem Good.adjoints (h : s.Good) : s.Adjoints := /-impl-/
  { clear_shift := Door.clear_shift h
    valid := Amp.valid h
    exterior := Amp.exterior h
    linear := Amp.linear
    acceleration_test := Amp.test h
    pairing := fun hf v => Amp.pairing h v hf
    ret_echo := Amp.ret_echo h }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

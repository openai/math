module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Glow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI

/-!
# Realisation contract for replay

This is pointwise, not a wave packet specification. We compare the
common-harmonic part of the four-wave source (summed over the possible
harmonics) to the intended launch, modulo the local wave equation. The
field used to pass to this equivalence is `slab`.

Thus we account for emission inside an emission
core; outside, we also account for the effective acceleration of
`slab` through its propagation on a short slab and cutting it off.
We allow an unaccounted source on a longitudinal collar here;
replay must treat that separately.

See Cs. The comparison is by page (and by writing job), to account
for page-dependent bandwidth and precision. The plate need not
remain fixed across write jobs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Code Cal Bridge Low Stab
open scoped ContDiff

variable [Device] [WriterMap] [Bench] [Stock] [Annual] [Colors] [Ribbons]

/-- A patch for emission, defined by its exponents:
displacement from the mark, longitudinal size, lower bound on
absolute value of complementary coordinate. -/
structure Core [Scale] (k : Hy ℤ) (l : Hy Lane) (p ev et : Hy ℝ) (x : Hy (V 4)) : Prop where
  mic : Mic p (gateMark k l) x
  v : (jobRed k l).V x ≲[sub] hh ^ ev
  t : hh ^ et ≲[sub] (jobRed k l).T x

structure Collar [Scale] (k : Hy ℤ) (l : Hy Lane) (x : Hy (V 4)) : Prop where
  y : ‖(jobRed k l).Y x‖ ≲[sub] hh ^ (0.87 * δ)
  v : hh ^ (0.08 : ℝ) ≲[sub] (jobRed k l).V x

variable [Drum] [RedRead] [Playback] [Low.Program] [Pulse] [Erase] [Quartic] [Glow]

def resend : Hy (ℤ → Lane → Fld → ℤ → Fld) :=
  fun k l n p => lWave n (slab k l n p) + source k l p n

structure Rewritten [Scale] (k : Hy ℤ) (l : Hy Lane) (n : Hy Fld)
    (p : Hy ℤ) (q : Hy ℝ) : Prop where
  smooth : Ev (ContDiff ℝ ∞ (slab k l n p))
  support {x : Hy (V 4)} : Ev (slab k l n p x ≠ 0) → Mic (0.45 * ρ) (gateMark k l) x
  typed (x : Hy (V 4)) : Typed q (0.999 * S) (slab k l n p) x
  core {x : Hy (V 4)} : Core k l (0.87 * δ) 0.07 (1.08 * δ) x →
    ‖resend k l n p x - bill k l n p x‖ ≲[sub] hh ^ (q * S + 1.88 * A)
  off {x : Hy (V 4)} :
    Mic (0.3 * ρ) (gateMark k l) x → ¬ Core k l (0.875 * δ) 0.071 (1.075 * δ) x →
    ¬ Collar k l x → ‖resend k l n p x‖ ≲[sub] hh ^ (q * S + 1.88 * A)

class Realise : Prop where
  mark [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l → Ev (Pulse.mark k l = gateMark k l)
  page [Scale] {k : Hy ℤ} {l : Hy Lane} {n : Hy Fld} {p : Hy ℤ} {q : Hy ℝ} :
    Job k l → ValidN n → Ev (p ∈ pages (dest k)) → PageExp k p q → Rewritten k l n p q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterAmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile

/-!
# Split coordinates for displacement tensors
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

def Amp.mirror (a : Amp) : Amp :=
  fun h => star (a h.flip)

namespace Fifth

open ER

/-- TT coordinates and lifts at one point of a trace.
`mount` is the dynamical lift recovering even the damped
tensor, possibly losing a small power. `rep` is a cheaper
right inverse to `read`, e.g. by TT representatives. -/
structure Splitter where
  read : Ten ℂ →L[ℂ] Amp
  mount : Amp →L[ℂ] Ten ℂ
  rep : Amp →L[ℂ] Ten ℂ
  read_mount (a) : read (mount a) = a
  read_rep (a) : read (rep a) = a
  read_star (h) : read (star h) = Amp.mirror (read h)
  mount_mirror (a) : mount (Amp.mirror a) = star (mount a)
  rep_mirror (a) : rep (Amp.mirror a) = star (rep a)

namespace Splitter

def debris (S : Splitter) : Ten ℂ →L[ℂ] Ten ℂ :=
  .id ℂ _ - S.mount.comp S.read

def strip (S : Splitter) : Ten ℂ →L[ℂ] Ten ℂ :=
  .id ℂ _ - S.rep.comp S.read

end Splitter

end Fifth

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

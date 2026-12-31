module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlashInputs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex

/-!
# Constraint suppression for a printing beam

The constraint is already small *before* the collision on the print
vertex. Positive fundamental displacement fired by one row, in flash
units (K⁻¹ factor omitted here).

`q` is a target cost (i.e., negative growth).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

section
variable [Cur]

abbrev lastCell (f : Fibre) (n : ℤ) : Cell :=
  Cell.print f.sender n

/-- Eulerian wave of a positive incident slot. -/
def lightWave (n : ℤ) (f : Fibre) (fast : Bool) (e : LF) (d : Profile) (J : Glyph) :
    CTenF := fun y =>
  carrier.wave (.harm f.port 1) y •
    (lastCell f n).response e f.gate 1 (flashAux e d f fast n J) y

end

class Damping : Prop where
  silence {q c : ℝ} (lo : b ≤ q) (hi : q ≤ 2*b) (hc : c ≤ -q)
      {e : ℋ LF} (he : LFGood z (0.1*b) e)
      {M : ℋ (ℤ → ℝ)} (clean : LowClean 20 c e M)
      {f : ℋ Fibre} (hf : Ev (f ∈ fibres))
      {fast : ℋ Bool} {n : ℋ ℤ} {d : ℋ Profile} {J : ℋ Glyph}
      {g : ℋ Gate} {k : ℋ Addr} {τ : ℋ (X 4)} {u : ℋ (Addr → Profile)}
      (row : FlashRow f fast n 0 e d J g k τ u)
      (prov : Ev (flashUses f fast = true) → Provenance (driveSock f.spout) e n 0 d)
      (slot : Ev (f.gate ∈ (lastCell f n).inputs ∧ (lastCell f n).port f.gate = f.port))
      (rapid : K.Rapid (0.051 - a) (-10) (flashAux e d f fast n J))
      {y : ℋ (X 4)} (hy : Ev (y ∈ work 20))
      (patch : (Cell.view (lastCell f n)).has y)
      (near : K.Bd (-a) (y - (lastCell f n).loc)) :
    K.Bd (0.020*b - q) ((frozen e).linCℂ (metric e) (lightWave n f fast e d J) y)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

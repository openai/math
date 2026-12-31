module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFace

/-!
# Sensed quantities on the printing prism

We include derivative bounds and polynomial
growth beyond Q.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

/-- Canonical low metric variation in print units. -/
@[expose] def dCanon [Cur] (i : ℤ) (l : LF) : ER.TenF :=
  (printFix i l).metric (nom false) (dPrint false i l)

/-- The calibration norm bound, for a variation at a single epoch. -/
structure SZ (s : ℝ) (i : ℋ ℤ) (l : ℋ LF) : Prop where
  metric {x : ℋ (X 4)} (hx : Prism x) :
    K.Sym j (s-q) (dCanon i l) x
  label {f : ℋ Fibre} (hf : Ev (f ∈ fibres ∧ f.sender = false))
      {x : ℋ (X 4)} (hx : Prism x) :
    K.Sym j (s-q) (printObs i l f).δY x
  response {f : ℋ Fibre} (hf : Ev (f ∈ fibres ∧ f.sender = false))
      {x : ℋ (X 4)} (hx : Prism x)
      {r : ℝ} (hr : q ≤ r) {ξ : ℋ (X 3)} (hξ : K.Bd r ξ) :
    K.Sym j (s + d0*(r-q)) (fun y => (printObs i l f).p (printBias i l) y ξ) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

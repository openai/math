module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentLine

/-!
# Estimates on nominal response tables and their variations

See `Canon.Face.Ok` for units, `Canon.Obs.Ok` for discrepancy conventions.
Linearity for the reset scalar is in powers, on the `PrintDir` ball.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

variable [Epoch]

class FaceKit : Prop where
  row {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) (fast : ℋ Bool) :
    Face.Ok (printFace f fast) (nom f.sender) (sight f)
  multiplier {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) (fast : ℋ Bool)
      {x : ℋ (X 4)} (hx : World x) :
    K.Sym (0.8 * l) 0 (printM f fast) x ∧ K.Lo 0 (printM f fast x)
  var (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {f : ℋ Fibre}
      (hf : Ev (f.sender = false)) :
    Face.OkVar (printFace f true) (dFace i l f)
  obs (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) {f : ℋ Fibre}
      (hf : Ev (f.sender = false)) :
    Obs.Ok (printObs i l f) (sight f)
  bias (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l) :
    K.Bd 1.06 (printBias i l)
  bias_sync {τ : RefTime} {l l' : ℋ LF} (hl : PrintDir l) (hl' : PrintDir l')
      (he : τ.Agrees lfView l l') :
    τ.Sync (fun i => printBias i l) (fun i => printBias i l')
  bias_add (i : ℋ ℤ) {l l' : ℋ LF} (hl : PrintDir l) (hl' : PrintDir l') :
    K.Negl (printBias i (l + l') - (printBias i l + printBias i l'))
  bias_smul (i : ℋ ℤ) {l : ℋ LF} (hl : PrintDir l)
      {r : ℋ ℝ} (hr : K.Bd 0 r) :
    K.Negl (printBias i (r • l) - r * printBias i l)
  bias_plot (i : ℋ ℤ) {l : ℋ (ℝ → LF)}
      (hl : ∀ t : ℋ ℝ, K.Bd 0 t → PrintDir (l t)) (hp : lfView.Plot .arc l) :
    K.Plot .arc (fun t => printBias i (l t))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

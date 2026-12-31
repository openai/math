module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendFlashKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitProvenance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface

/-!
# Sharp flash decomposition for polarization and constraints

With a drive input at cost zero when needed (`Fit`), an admissible
glyph yields a bare interaction with good inputs. This supports
both the sharp polarized scattering argument and (when inputs
have linear provenance) the suppression argument for the gauge
constraint.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

/-- Realization by a bare interaction, with price, provenance and
nominal positive-helicity nonvanishing properties inherited from
the beam's glyph and the drive input (if used). -/
structure FlashRow (f : ℋ Fibre) (fast : ℋ Bool) (n : ℋ ℤ)
    (c : ℝ) (e : ℋ LF) (d : ℋ Profile) (J : ℋ Glyph)
    (g : ℋ Gate) (k : ℋ Addr) (τ : ℋ (X 4)) (u : ℋ (Addr → Profile)) : Prop where
  aboard : OnBoard g
  key : Ev (k ∈ g.recipe.keys)
  cubic : Ev ((g.recipe.row k).n = 3)
  outs : Ev (g.outs = {(g.recipe.row k).out})
  prints : Ev (g.Prints (g.recipe.row k).out f.sender)
  port : Ev (g.port (g.recipe.row k).out = f.port)
  screen : SingleScreen (χ / 4) g k τ
  formula : Ev
    (flashAux e d f fast n J = K.val ^ (χ / 2) • g.bare e n k u)

  row : RowCost (g.recipe.row k) c
    (fun i p => Fit (g.consumes i) 0.91 (flashTop - a) p (u i))

  inputs (hc : c = 0) (i : ℋ Addr) (hi : Ev (i ∈ (g.recipe.row k).inputs)) :
    Fit (g.consumes i) 0.91 (flashTop - a) 0 (u i)

  provenance (hc : c = 0)
      (hd : Ev (flashUses f fast = true) →
        Provenance (driveSock f.spout) e n 0 d)
      (i : ℋ Addr) (hi : Ev (i ∈ (g.recipe.row k).inputs)) :
    Provenance (g.consumes i) e n 0 (u i)

  positive (he : Ev (e = 0))
      (hd : Ev (flashUses f fast = true) →
        Fit (driveSock f.spout) 0.91 0 0 d ∧ K.Lo 0 ((driveSock f.spout).pos d 0))
      (w : ℋ (X 3)) (hw : K.Fine 0 w)
      (hj : K.Lo 0 (J (H.val⁻¹ • w)))
      (i : ℋ Addr) (hi : Ev (i ∈ (g.recipe.row k).inputs)) :
    K.Lo 0 (g.readPos u i ((g.label i).proj.mv
      (((g.label (g.recipe.row k).out).screen τ).mv w)))

/-- Realizations for `Fit` drive at cost zero (only required when used). -/
class FlashInputs : Prop where
  row {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) (fast : ℋ Bool) (n : ℋ ℤ)
      {e : ℋ LF} (he : LFGood flashTop 1.008 e)
      {d : ℋ Profile}
      (hd : Ev (flashUses f fast = true) →
        Fit (driveSock f.spout) 0.91 (flashTop - a) 0 d)
      {c : ℝ} {J : ℋ Glyph} (hj : Glyph.Good flashTop c J) :
    ∃ g k τ u, FlashRow f fast n c e d J g k τ u

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

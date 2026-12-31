module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Neck
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exchange
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Passing to boosted coordinates

From the rail, go to the A16 cylinder in the boosted axial coordinate.
We do this for both faces (t, x and angle) and lanes (also y, q; the
target has an extra parameter, set to zero). In addition to the global
maps and their differentials, we record jet preservation on the neck
width or smaller.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField Set

variable [Scale]

namespace Neck

abbrev box (t z θ : ℝ) := (steps t ×ˢ steps z) ×ˢ steps θ

structure Shape (t z θ : ℝ) : Prop where
  t_nonneg : 0 ≤ t
  pos : 0 < z
  θ_nonneg : 0 ≤ θ
  small : z ≤ EmissionCurve.neck
  boost : ‖U‖ * t ≤ z

variable {t z θ : ℝ}

theorem Shape.id (d : Shape t z θ) (x) :
    PositiveOrderJetBound (box t z θ) (fun x => x) x (box t z θ) :=
  .id ⟨⟨zero_mem_steps d.t_nonneg, zero_mem_steps d.pos.le⟩, zero_mem_steps d.θ_nonneg⟩
    Subset.rfl

variable [EmissionCurve]

/-- Rail to cylinder. -/
abbrev up (x : Face) : Face := ((x.1.1, Schwarz.boost x.1.1 x.1.2), x.2)

variable [Params] [EmissionCurve.Props]

theorem regular_up : Regular up :=
  (RegularOn.id.fst.fst.prod ((EmissionCurve.regular_z.after RegularOn.id.fst.snd).add
    ((RegularOn.const U).mul RegularOn.id.fst.fst))).prod RegularOn.id.snd

theorem cdat_up (x v : Face) :
    HasRegularDerivAlongAt x v up
      ((v.1.1, dirDerivWithin univ v.1.2 EmissionCurve.z x.1.2 + U * v.1.1), v.2) := by
  have i := HasRegularDerivAlongAt.id (x := x) (v := v)
  have z := i.fst.snd.after EmissionCurve.z (EmissionCurve.regular_z.regAt Filter.univ_mem)
  refine (i.fst.fst.prod ?_).prod i.snd
  exact (z.add ((HasRegularDerivAlongAt.const U).mul i.fst.fst)).of_eq (by rw [zero_mul, zero_add])

variable [FarApart]

theorem up_box (d : Shape t z θ) (x) :
    PositiveOrderJetBound (box t z θ) up x (box t z θ) :=
  have i := d.id x
  have m := ((z_steps d.pos d.small _).toOffset d.pos.le).comp i.fst.snd
  have r := (i.fst.fst.toOffset d.t_nonneg).const_mul U
  (i.fst.fst.prod ((m.add r).mono (max_le le_rfl d.boost)).toMap).prod i.snd

end Neck

namespace Short
variable [EmissionCurve]

def up (x : Lane) : QSite := (((Neck.up x.1.1, 0), x.1.2), x.2)

variable [Params] [EmissionCurve.Props]

theorem regular_up : Regular up :=
  (((Neck.regular_up.after RegularOn.id.fst.fst).prod
    (.const _)).prod RegularOn.id.fst.snd).prod RegularOn.id.snd

theorem cdat_up (x v : Lane) : HasRegularDerivAlongAt x v up
    (((((v.1.1.1.1, dirDerivWithin univ v.1.1.1.2 EmissionCurve.z x.1.1.1.2 + U * v.1.1.1.1),
      v.1.1.2), 0), v.1.2), v.2) :=
  have i := HasRegularDerivAlongAt.id (x := x) (v := v)
  ((((Neck.cdat_up _ _).comp i.fst.fst).prod (.const _)).prod i.fst.snd).prod i.snd

variable [FarApart] {t z θ : ℝ} {Y Q P : Set 𝓡}

theorem up_box (d : Neck.Shape t z θ) (x : Lane)
    (hy : 0 ∈ Y) (hq : 0 ∈ Q) (hp : 0 ∈ P) :
    PositiveOrderJetBound ((Neck.box t z θ ×ˢ Y) ×ˢ Q) up x
      (((Neck.box t z θ ×ˢ P) ×ˢ Y) ×ˢ Q) :=
  have b : PositiveOrderJetBound (Neck.box t z θ ×ˢ Y) (fun y => ((Neck.up y.1, 0), y.2)) x.1
      ((Neck.box t z θ ×ˢ P) ×ˢ Y) :=
    (((Neck.up_box d _).comp_fst (fun _ h => h.1)).prod (.const _ hp)).prod
      (positiveOrderJetBound_snd hy fun _ h => h.2)
  (b.comp_fst (fun _ h => h.1)).prod (positiveOrderJetBound_snd hq fun _ h => h.2)

end Short
end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes

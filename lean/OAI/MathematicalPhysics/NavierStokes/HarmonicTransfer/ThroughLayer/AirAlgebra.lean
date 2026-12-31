module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Neck
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone

/-!
# Air operations in the through solver

Air (potential and velocity) comes in contributions which we can add
and subtract: frozen incoming air, Schwarz correction, incident.
Use the same air both sides of the layer for through contributions
(which give no jump). Here are some closure properties and the core normal
flux estimate, in the column representation.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField FiberEquations
open scoped FastPack FastEnds

variable [Scale] [EmissionCurve]
namespace Segment
variable {s : Segment} {M N : ℝ} {z : Set Face}

theorem SkySmall.mono {f} (h : s.SkySmall z f M) (l : M ≤ N) : s.SkySmall z f N :=
  fun x hx y hy => (h x hx y hy).mono l

theorem SkySmall.add {f g} (h : s.SkySmall z f M) (k : s.SkySmall z g M) :
    s.SkySmall z (f + g) M :=
  fun x hx y hy => ((h x hx y hy).add (k x hx y hy)).mono (max_le le_rfl le_rfl)

theorem WindBound.mono {a} (h : s.WindBound a M) (l : M ≤ N) : s.WindBound a N :=
  ⟨h.r.mono l, h.z.mono l, h.ang.mono l⟩

theorem WindBound.add {a b} (h : s.WindBound a M) (k : s.WindBound b M) :
    s.WindBound (a + b) M :=
  ⟨h.r.add k.r, h.z.add k.z, h.ang.add k.ang⟩

theorem AirSmall.wind {a} (h : s.AirSmall s.skin.dom s.farDirs a M) (i) :
    s.WindBound (a i) M where
  r x hx := (h i).r x hx.1
  z x hx := (h i).z x hx.1
  ang x hx := (h i).ang x hx.1

omit [EmissionCurve] in
theorem AirSmall.norm {a D} (h : s.AirSmall s.skin.dom D a M) (i) :
    ‖a i‖ ≤ M :=
  air_norm_le.mpr
    ((h i).mono fun _ hf => TrigonometricField.norm_le fun _ hx => (hf _ hx.1 _ hx.2).norm)

end Segment

theorem PairedChord.airwise {a} (h : PairedChord a) (s) :
    Airwise (fun f => star f = f) (a s) :=
  ⟨h.φ.real s, h.r.real s, h.z.real s, h.ang.real s⟩

theorem AtmosphereOK.add {a b} (h : AtmosphereOK a) (k : AtmosphereOK b) :
    AtmosphereOK (a + b) where
  vac s i := (h.vac s i).add (k.vac s i)
  chord i := (h.chord i).add (k.chord i)
  small s i := (h.small s i).add (k.small s i)

namespace Segment
variable {s : Segment}

/-! ## Jumps -/

section
variable (s)

omit [EmissionCurve] in
theorem pot_add (a b) : s.pot (a + b) = s.pot a + s.pot b := map_add s.column.tr _ _

theorem flux_add (a b) : s.flux (a + b) = s.flux a + s.flux b :=
  map_add (s.column.NMap s.surface) a.v b.v

omit [EmissionCurve] in
theorem jumpP_add (a b) : s.jumpP (a + b) = s.jumpP a + s.jumpP b := by
  simp only [jumpP, Pi.add_apply, pot_add]
  exact add_sub_add_comm ..

omit [EmissionCurve] in
theorem jumpP_through (a) : s.jumpP (fun _ => a) = 0 := sub_self _

theorem jumpF_add (a b) : s.jumpF (a + b) = s.jumpF a + s.jumpF b := by
  simp only [jumpF, Pi.add_apply, flux_add]
  exact add_sub_add_comm ..

theorem jumpF_through (a) : s.jumpF (fun _ => a) = 0 := sub_self _

end

/-! ## Normal flux -/

omit [EmissionCurve] in
theorem norm_pot (a : s.Sky) : ‖s.pot a‖ ≤ ‖a‖ :=
  (s.column.norm_tr a.φ).trans (le_max_left ..)

variable [PagesTheory]

theorem flux_eq (a : s.Sky) :
    s.flux a = s.surface.R * (TrigonometricField.dz s.surface.Z * s.column.tr a.v.r -
                               TrigonometricField.dz s.surface.R * s.column.tr a.v.z) := by
  let : CellCap s.skin := ⟨_, qBand.radius_pos, qBand.radius_le⟩
  change s.column.N .. = _
  rw [s.column.N_eq (FiberEquations.fld s.skin Face.et Face.ex Face.ea)]
  simp only [Wall.fluxH, Wall.er, Wall.ez, Wall.r, zero_mul, add_zero]
  rfl

variable [Params] [EmissionCurve.Props]
variable {x : Face}

theorem core_flux (a : s.Sky) (hx : x ∈ s.zone Core) :
    ‖s.flux a x‖ ≤ ‖a‖ := by
  rw [flux_eq, TrigonometricField.mul_apply, TrigonometricField.sub_apply,
    TrigonometricField.mul_apply, TrigonometricField.mul_apply]
  have h := (air_norm_le (a := a)).mp le_rfl
  refine um_mul_left ?_ (um_sub (um_mul_left ?_ ?_) (um_mul_left ?_ ?_))
  · rw [(EmissionCurve.stamp_R _).apply hx.1]
    simpa using! hx.2.norm_r.le
  · exact (TrigonometricField.norm_apply_le ..).trans (EmissionCurve.norm_surface_dZ _)
  · exact (TrigonometricField.norm_apply_le ..).trans ((s.column.norm_tr _).trans h.r)
  · exact (TrigonometricField.norm_apply_le ..).trans (EmissionCurve.norm_surface_dR _)
  · exact (TrigonometricField.norm_apply_le ..).trans ((s.column.norm_tr _).trans h.z)

theorem core_jumps {a : s.Atmosphere} {M : ℝ} (h : ∀ i, ‖a i‖ ≤ M)
    (hx : x ∈ s.zone Core) :
    ‖s.jumpP a x‖ ≤ M ∧ ‖s.jumpF a x‖ ≤ M := by
  have p i := (TrigonometricField.norm_apply_le (s.pot (a i)) x).trans ((norm_pot _).trans (h i))
  have f i := (core_flux (a i) hx).trans (h i)
  exact ⟨um_sub (p _) (p _), um_sub (f _) (f _)⟩

end HarmonicTransfer.ThroughLayer.Segment

end

end OAI.MathematicalPhysics.NavierStokes

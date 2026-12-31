module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Readout
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bridge.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.ViscosityDetectorWithOneIngress
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bridge.MagneticPacketCalibration
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp

/-!
# Crate: shared packet leases

Facts at saturated depth, for chapter-wide use: capsule library
and trimming, book and terminal leases, bridge and calibration
licenses. See `rent` in [Steps](Steps.lean) for the issue.
Also here: currency bounds for a rental.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField LocalizedVorticity
open ResponseSwitch (Phase)

structure License (c : Caps) (l : Reel) : Prop where
  book : Book.Workshop c l
  bridge : Bridge.Licensed c l
  terminal : Terminal.Lease c l
  glass : Glass.License c l
  mag : Bridge.Mag.Valid c

class Crate [Scale] [Params] [Rental] : Prop where
  library : Rental.Grants fun c _ => c.Library
  scissors : Rental.Grants fun c _ => c.Scissors
  lease : Rental.Grants License

/-!
## The high packet currency versus polynomial scales
-/

theorem Capstan.exhibit (x : Root) [x.Tuned] (s : Capstan) (p : Phase) :
    Real.exp (x.e 266) ≤ (s.caps x p).high := by
  apply Real.exp_le_exp.mpr
  push_cast
  weave

theorem Rental.high_rapid [Scale] [q : Params] [Root.TunedTable] [Rental] (p : Phase) :
    Rapid (fun i => (Rental.caps p i).high⁻¹) := by
  apply (PhysicalCascade.rapid_exp_neg (q.S_pos 266)).mono
  filter_upwards [Root.TunedTable.tuned] with i hi
  rw [norm_inv, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (show 0 ≤ (Rental.caps p i).high from (Real.exp_pos _).le), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (Capstan.exhibit (Root.system i) (Rental.load i) p)

theorem tax_bound (c : Caps) (hv : 1 ≤ c.V) {k} (hk : k ≤ 1000011) :
    0 < c.tax k ∧ c.tax k ≤ c.V ^ (1e40 : ℝ) := by
  constructor
  · exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  · apply Real.rpow_le_rpow_of_exponent_le hv
    have h : ((min k c.depth : ℕ) : ℝ) ≤ 1000011 := by
      exact_mod_cast (min_le_left k c.depth).trans hk
    linarith only [h]

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes

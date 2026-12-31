module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.SA.Finite
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Base
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Shooting.SliceGeometry
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Alternatives
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Steer
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync
public import OAI.MathematicalPhysics.NewtonianGravity.Two.D
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.Split.TripleBridge
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegFlow
import OAI.MathematicalPhysics.NewtonianGravity.Two.HyperProof
import OAI.MathematicalPhysics.NewtonianGravity.EpochProof
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Approximation

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

namespace Results

-- Exterior dynamics; Euler passages; scattering.

theorem epoch : EpochAPI := epochAPI

theorem hyper : HyperAPI := hyper_of_epoch epoch

theorem base : Base.Spec := Base.spec

theorem mass : Checks.Mass.Spec := Checks.Mass.verified

theorem euler : Euler.Spec := Euler.spec mass

theorem loss : Loss.Spec := Loss.spec base euler

theorem steer : Steer.Spec := Steer.spec base euler loss

-- The verified fold, tuning and the soft recurrence.

theorem vf : VF.Spec := VF.spec euler.frame

theorem fold : F.Spec := F.spec epoch steer vf

theorem soft : U.Spec := U.spec Symp.equivApprox

-- Reproduction, synchronization and forcing.

theorem kick : KickApprox := kickApprox Symp.equivApprox

theorem renewal : Renewal.Spec := Renewal.spec kick

theorem sync : Sync.Spec := Sync.spec kick

theorem spatial : D.Spec :=
  D.spec soft sync Sync.canPlace Sync.estimate renewal Symp.equivApprox kick

/-- Passages and the delay test. -/
theorem passages : Euler.Passages.ResSpec :=
  Euler.Passages.resultsSpec mass euler.ejection euler.vFinite.toDelaySpec

/-- Including polynomial density for parabolic scattering holonomy. -/
theorem portHolonomy : Loss.PortHolonomy :=
  Loss.portHolonomy base loss

/-- Verified fold. -/
theorem verifiedFold : VF.ScatteringFold :=
  VF.scatteringFold euler

/-- Lemma U. -/
theorem lemmaU : U.FullConclusion :=
  U.complete Symp.equivApprox

/-- Reproduction theorem. -/
theorem hierarchy : Renewal.Hierarchy :=
  Renewal.hierarchy kick

end Results

open Results

theorem symplecticApproximation : SymplecticApproximation :=
  SA.from_spec fold epoch spatial

theorem commonSection : Final.Main :=
  Final.spec epoch hyper fold steer.probe spatial sync Sync.estimate Sync.canPlace renewal

end OAI.MathematicalPhysics.NewtonianGravity.Two

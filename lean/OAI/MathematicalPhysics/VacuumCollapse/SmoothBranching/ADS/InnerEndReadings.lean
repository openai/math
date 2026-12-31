module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureFull

/-!
# Observer records at physical crossings

Item 4 of “Visible collapse at fixed charges”: at any regular physical
crossing, prescription of full Weyl readings and maximal extensions,
in the **physical** category (Λ = −3; no wall is required for an
extension).

We take regular physical crossings to refer to the smooth horizon in
the physical smooth extension, i.e. off the (possibly) exceptional
generator. Use launch time 0 in the physical development, exit time T;
these are not wall clock readings.

`WithReadings` gives the prescription and includes also the general
Smooth Futures result to clarify:

* `through`: all future unit timelike velocities on these panels
  are covered by crossing observers.
* `tetrad`, `carriage`: we can take an adapted frame;
  frame transportation on any of these geodesics is valid.
* Use jet order zero: these are the full Weyl readings in electric +
  magnetic STF coordinates (see `Jets`); intrinsic, and determine
  the full Weyl in that frame by `faithful`.
* For the conclusion (product of balls, continuum of maximal extensions
  per record, inequivalence) in one statement, use
  `Future.Prescribes.maximal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Future

def Runaway.scene {X : Universe} (r : Runaway X) : Scene where
  N := X.M
  M := X.phys
  P := interior r.S
  H := r.H.good
  g := X.g
  Λ := -3

def Runaway.WithReadings {X : Universe} (r : Runaway X) : Prop :=
  r.scene.Good ∧ ∃ R, Prescribes r.scene R ∧ SmoothFutures R

class ReadingsAPI : Prop where
  get {X : Universe} {r : Runaway X} : X.MG → r.IsCollapse 2 → r.WithReadings

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

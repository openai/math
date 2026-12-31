module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Extracting delayed coefficients in the linearization

There are local responses to field variation (which feed into sensors),
and to environment variation (receiving from actuators). From fields of
these two response matrices (`Duty`) we build the delay part of a linear
wave operator. Apart from actual linearization, we can also do this for a
secant.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching

open SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

structure Duty where
  feed : Ground (Jet1 G →L[ℝ] X)
  recv : Ground (Param →L[ℝ] G)

def weaveTwo {E : Type*} (n : ℕ) (x y : ℕ → E) : ℕ → E :=
  fun i => if i < n then x i else y (i - n)

/-- Concatenate channel families. Indices past the end are not used. -/
def Setup.weave {E : Type*} (s : Setup) (x c a : ℕ → E) (scale : E) : ℕ → E :=
  weaveTwo s.nx x (weaveTwo s.nc c (weaveTwo s.na a fun _ => scale))

namespace Duty

variable (d : Duty) (s : Scene)

def feel (w : Ground G) : Ground X := fun t x => d.feed t x (w.j1 t x)

def touch (w : Ground G) : Signals ℝ :=
  (s.setup.readX w, s.setup.readC (d.feel w), s.setup.readA w, s.readScale w)

def valSensor (a : Ground G) : Ground (Jet1 G) :=
  fun t x => (a t x, 0)

def jetRead (a : X) (b : Jet1 G →L[ℝ] X) : Jet1 G :=
  (fun j => a ⬝ᵥ b (Pi.single j 1, 0),
    fun i j => a ⬝ᵥ b (0, Pi.single i (Pi.single j 1)))

def jetSensor (a : Ground X) : Ground (Jet1 G) :=
  fun t x => jetRead (a t x) (d.feed t x)

def sender (a : Ground Param) : Ground G :=
  fun t x => d.recv t x (a t x)

def delay : Delay SymIx where
  span := s.setup.span
  count := s.setup.nx + (s.setup.nc + (s.setup.na + 1))
  sensor := s.setup.weave (fun i => valSensor (s.setup.recvX i))
    (fun i => d.jetSensor (s.setup.recvC i))
    (fun i => valSensor (s.setup.recvA i))
    (valSensor s.paint.recv)
  sender := s.setup.weave (fun i => d.sender (s.XWire i))
    (fun i => d.sender (s.CWire i))
    (fun i => d.sender (s.AWire i))
    (d.sender s.scaleWire)

end Duty

/-! ### Actual linearization -/

namespace Doctrine

variable (D : Doctrine) (s : Scene) (u : Ground G)

def feedLin (z : Param × Jet1 G) : Jet1 G →L[ℝ] X :=
  (fderiv ℝ D.C z).comp (ContinuousLinearMap.inr ℝ Param (Jet1 G))

def recvLin (z : Param × Jet2 G) : Param →L[ℝ] G :=
  (fderiv ℝ D.form.resid z).comp (ContinuousLinearMap.inl ℝ Param (Jet2 G))

def duty : Duty where
  feed t x := D.feedLin (s.envBase t x, u.j1 t x)
  recv t x := D.recvLin (D.state s u t x)

def delay : Delay SymIx := (D.duty s u).delay s

end Doctrine

abbrev Scene.delay (s : Scene) (u : Ground G) := orthodox.delay s u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

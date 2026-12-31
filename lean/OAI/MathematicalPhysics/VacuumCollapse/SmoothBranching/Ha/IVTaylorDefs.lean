module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Formal Hessian of the wave residual and of the gauge

Conventions match `Stab.Ha.Eq`. Only vary the field, not the channels,
actuators or allocator inputs. Use the mixed second derivative (*not*
one-half of it). This includes differentiating the feedback, notably
the C-sensors.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha

open WJ SmoothBranching.EAlg Stabilization.Branching.EAlg
open Stabilization.Branching.EAlg.Reduced (Param)
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

namespace Doctrine
open Stabilization.Branching.Ha.Doctrine

variable (D : Doctrine) (s : Scene) (u v w : Ground G)

def d2localC : Ground X := fun t x =>
  fderiv ℝ (fderiv ℝ D.C) (s.envBase t x, u.j1 t x)
    (0, v.j1 t x) (0, w.j1 t x)

def d2signals : Signals ℝ :=
  (0, s.setup.readC (D.d2localC s u v w), 0, 0)

def d2env : Ground Param :=
  s.act (D.d2signals s u v w)

def d2eval : Ground G := fun t x =>
  fderiv ℝ (fderiv ℝ D.form.resid) (D.state s u t x)
      (D.denv s u v t x, v.j2 t x) (D.denv s u w t x, w.j2 t x) +
    fderiv ℝ D.form.resid (D.state s u t x) (D.d2env s u v w t x, 0)

def d2Cfull : Ground X := fun t x =>
  fderiv ℝ (fderiv ℝ D.C) (D.env s u t x, u.j1 t x)
      (D.denv s u v t x, v.j1 t x) (D.denv s u w t x, w.j1 t x) +
    fderiv ℝ D.C (D.env s u t x, u.j1 t x) (D.d2env s u v w t x, 0)

end Doctrine

namespace Scene
open Stabilization.Branching.Ha.Scene

variable (s : Scene) (u v w : Ground G)

abbrev d2localC := orthodox.d2localC s u v w
abbrev d2signals := orthodox.d2signals s u v w
abbrev d2env := orthodox.d2env s u v w

abbrev d2F := orthodox.d2eval s u v w
abbrev d2C := orthodox.d2Cfull s u v w

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

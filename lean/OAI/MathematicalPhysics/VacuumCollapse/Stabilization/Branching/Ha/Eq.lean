module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Wave residual with delayed feedback (Ha)

Definitions (Ha2–4, Ca). See `Basic` for slot conventions and departures.
Given channels (`Scene`), we always use the *local* constraint (before
actuation) in computing C-sensors; this is because actuators are off at
read times. Act by:
* X: add to gauge target;
* C: subtract stress (covariant);
* allocator: add stress (contravariant density);
* scale: add to log scale gradient.

These operations inside the reduced equation give us the wave residual
`F`. The named derivative `dF` varies only the field; also `dFξ` when
varying the allocator slot input simultaneously. Coefficients `lc` are
the ones for the field variation if readings are held fixed.

We parameterize by a package `Doctrine` of reduced wave operator and
constraint. The default `orthodox` uses the actual reduced Einstein system,
with no regularization; the parameterization also lets us use globally
smooth versions.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching

open SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

/-! ### Environment: base and actuator profiles -/

namespace Scene

variable (s : Scene)

def envBase : Ground Param := fun t x =>
  (s.setup.localS.j1 t x, s.paint.dell.j1 t x, 0, s.paint.lam t x)

def XWire (i : ℕ) : Ground Param := fun t x =>
  let j := (s.setup.sendX i).j1 t x
  ((PDE.Ein.target j.1, fun k => PDE.Ein.target (j.2 k)), 0)

def CWire (i : ℕ) : Ground Param := fun t x => (0, 0, (0, -s.setup.sendC i t x), 0)

def AWire (i : ℕ) : Ground Param := fun t x => (0, 0, (s.setup.sendA i t x, 0), 0)

def scaleWire : Ground Param := fun t x => (0, s.paint.send.j1 t x, 0)

def act (m : Signals ℝ) : Ground Param :=
  push s.setup.span s.setup.nx s.XWire m.x +
    push s.setup.span s.setup.nc s.CWire m.c +
    push s.setup.span s.setup.na s.AWire m.a +
    fun t x => m.scale (slabNo s.setup.span t) • s.scaleWire t x

end Scene

structure Doctrine where
  form : Form Param SymIx
  C : (Param × Jet1 G) → X

def orthodox : Doctrine := ⟨Reduced.form, Reduced.C⟩

namespace Doctrine

variable (D : Doctrine) (s : Scene) (u v : Ground G) (dxi : Slots ℝ)

/-! ### Evaluation -/

/-- Constraint before actuation. -/
def localC : Ground X := fun t x => D.C (s.envBase t x, u.j1 t x)

def signals : Signals ℝ :=
  (s.setup.readX u, s.setup.readC (D.localC s u), s.output u, s.readScale u - s.paint.bias)

def env : Ground Param := s.envBase + s.act (D.signals s u)

def state : Ground (Param × Jet2 G) := fun t x => (D.env s u t x, u.j2 t x)

def eval : Ground G := fun t x => D.form.resid (D.state s u t x)

def lc : Ground (LC SymIx ℝ) := fun t x => D.form.lin (D.state s u t x)

def Cfull : Ground X := fun t x => D.C (D.env s u t x, u.j1 t x)

/-! ### Variations -/

def dlocalC : Ground X := fun t x =>
  fderiv ℝ D.C (s.envBase t x, u.j1 t x) (0, v.j1 t x)

def dsignalsξ : Signals ℝ :=
  (s.setup.readX v, s.setup.readC (D.dlocalC s u v), s.setup.readA v + dxi, s.readScale v)

def denvξ : Ground Param := s.act (D.dsignalsξ s u v dxi)

def devalξ : Ground G := fun t x =>
  fderiv ℝ D.form.resid (D.state s u t x) (D.denvξ s u v dxi t x, v.j2 t x)

def dCfullξ : Ground X := fun t x =>
  fderiv ℝ D.C (D.env s u t x, u.j1 t x) (D.denvξ s u v dxi t x, v.j1 t x)

abbrev dsignals := D.dsignalsξ s u v 0
abbrev denv := D.denvξ s u v 0

abbrev deval := D.devalξ s u v 0
abbrev dCfull := D.dCfullξ s u v 0

end Doctrine

/-! ### Reduced Einstein systems -/

namespace Scene

variable (s : Scene) (u v : Ground G) (dxi : Slots ℝ)

abbrev localC := orthodox.localC s u
abbrev signals := orthodox.signals s u
abbrev env := orthodox.env s u
abbrev state := orthodox.state s u
abbrev F := orthodox.eval s u
abbrev lc := orthodox.lc s u
abbrev C := orthodox.Cfull s u

abbrev dlocalC := orthodox.dlocalC s u v
abbrev dsignals := orthodox.dsignals s u v
abbrev denv := orthodox.denv s u v

abbrev dF := orthodox.deval s u v
abbrev dC := orthodox.dCfull s u v

abbrev dsignalsξ := orthodox.dsignalsξ s u v dxi
abbrev denvξ := orthodox.denvξ s u v dxi
abbrev dFξ := orthodox.devalξ s u v dxi
abbrev dCξ := orthodox.dCfullξ s u v dxi

end Scene

/-- The metric without the prescribed scale factor. -/
def met (u : Ground G) : V 4 → Mat 4 4 := fun z =>
  Reduced.decode (u.uncurry z)

def dmet (u : Ground G) : Ground G →ₗ[ℝ] (V 4 → Mat 4 4) where
  toFun v z := fderiv ℝ Reduced.decode (u.uncurry z) (v.uncurry z)
  map_add' v w := funext fun z =>
    map_add (fderiv ℝ Reduced.decode (u.uncurry z)) (v.uncurry z) (w.uncurry z)
  map_smul' r v := funext fun z =>
    map_smul (fderiv ℝ Reduced.decode (u.uncurry z)) r (v.uncurry z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

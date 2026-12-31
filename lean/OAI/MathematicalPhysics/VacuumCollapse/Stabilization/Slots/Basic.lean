module

public import OAI.MathematicalPhysics.VacuumCollapse.IVMixedTrial
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Mc slot formulas

In the expansion with a fixed `Scene` use real squarefree coefficients,
a.k.a. mixed derivatives. At a nonempty subset of slots `S` the coefficient
of the raw residual equals `deval` on the corresponding field coefficient
plus `src`; here we always keep the residual on the left, including this
nonlinear term.

For the Mc application the slot type is `Fin 4`. We supply a *table* `w`
of fields indexed by subsets; the formula for `src ... S` uses `w` only on
nonempty proper subsets of `S`. Empty-set coefficient (background) is the
separate argument `u`.

Splitting the computation into stages, as in `Ha.Eq`, ensures a convenient
form for the interactions. First comes the local constraint source `cSrc`;
it is sampled and sent via `actC`. This determines the full mixed state
coefficient `state`, which includes environment. Then another local
interaction `wSrc` is added to the bumped-constraint effect `actW`. In
particular the dependence of `src` on each source *at order S* is linear.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg
open Stabilization.Branching.EAlg.Reduced (Param)
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {α : Type} [Fintype α]

/-- Nonlinear part of a mixed coefficient: sum of Taylor coefficients on
all ordered partitions into two or more blocks. -/
def mixSrc {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (x : X) (v : Finset α → X) (S : Finset α) : Y :=
  ∑ n ∈ Finset.Icc 2 S.card, ∑ p ∈ Cc.parts S n, coefD f x n (fun i => v (p i))

local notation "T" => Ten ℝ
local notation "U" => Ground T
local notation "Z" => Ground (Vec ℝ)

variable (D : Doctrine) (s : Scene) (u : U) (w : Finset α → U) (S : Finset α)

/-- Send a constraint bump to the environment. -/
def actC (g : Z) : Ground Param :=
  s.act (0, s.setup.readC g, 0, 0)

/-- Send a constraint bump to the wave equation. -/
def actW (g : Z) : U := fun t x =>
  fderiv ℝ D.form.resid (D.state s u t x) (actC s g t x, 0)

def cSrc : Z := fun t x =>
  mixSrc D.C (s.envBase t x, u.j1 t x) (fun i => (0, (w i).j1 t x)) S

def env : Ground Param :=
  D.denv s u (w S) + actC s (cSrc D s u w S)

def state : Ground (Param × Jet2 T) := fun t x =>
  (env D s u w S t x, (w S).j2 t x)

def wSrc : U := fun t x =>
  mixSrc D.form.resid (D.state s u t x) (fun i => state D s u w i t x) S

def src : U :=
  wSrc D s u w S + actW D s u (cSrc D s u w S)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamModeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Probes under superposition

See Cd3, Xp. One high-frequency packet, potentially complex in
construction, results in a real **single**: a page input and a model
field. We may jointly put in two singles (each marked by a cube axis).
For this there is also a mixed model field.

We use an abstract predicate of quality of the model (`Joined`),
additive separately in each wave-and-mixed pair. In the variant with
a mode tag, the singles and the mixed model also have tangent fields
(the page tags are determined). `Linked` is for this additional
relation. The predicates are at a fixed background station and region
(cap of a Mold).

Conventions:
* A page input is in Atelier coordinates (insert long).
* Fields are raw and only used in the cap; no stencil extension
  required of a model.
* We use standard order S/2 for thermal comparisons, strictly below
  cusp regularity and still above all finite application levels.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Generic

open Set SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

abbrev Field := Ground (Ten ℝ)
abbrev Single := Page × Field

class Cut where
  Joined {θ : Turf} (s : Show θ) (M : Wedge.Mold) (a b : Hy Single) (f : Hy Field) : Prop
  Linked {θ : Turf} (s : Show θ) (M : Wedge.Mold) (a b : Hy Single) (f : Hy Field)
    (v : Voice) (da db df : Hy (Cx Field)) : Prop

export Cut (Joined Linked)

variable {θ : Turf}

abbrev two : Finset ℕ := {0,1}

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def mark (i : ℕ) : HC ℝ := if i ∈ bits then step else 0

/-- Cube with given base, left, right and mixed coefficients. -/
def blend [UIdx] (e l r f : E) : Cu E :=
  e + mark 0 • l + mark 1 • r + (mark 0 * mark 1) • f
end

/-- Input page cube (before long). -/
def pages [UIdx] (a b : Single) : Cu Page :=
  blend 0 a.1 b.1 0

/-- Model body: blend the fields and leave the slots unchanged. -/
def model [UIdx] (τ : Take θ) (a b : Single) (f : Field) : Cu (Body θ) :=
  Body.mk (blend τ.u a.2 b.2 f) τ.slots

def modeModel [Tracks] [UIdx] (τ : Take θ) (v : Voice) (w : ℂ)
    (da db df : Cx Field) : Cu (Body θ) :=
  let o := v.song τ w
  Body.mk (blend o.u (da w) (db w) (df w)) o.slots

def precision (θ : Turf) := θ.S / 2

variable {s : Show θ} {M : Wedge.Mold}

class CutAPI [Cut] : Prop where
  swap {θ : Turf} {s : Show θ} {M : Wedge.Mold} {a b : Hy Single} {f : Hy Field} :
    Joined s M a b f → Joined s M b a f
  add_left {θ : Turf} {s : Show θ} {M : Wedge.Mold} {a a' b : Hy Single} {f f' : Hy Field} :
    Joined s M a b f → Joined s M a' b f' → Joined s M (a+a') b (f+f')
  smul_left {θ : Turf} {s : Show θ} {M : Wedge.Mold} {a b : Hy Single} {f : Hy Field}
      {c : Hy ℝ} :
    Joined s M a b f → Modest c → Joined s M (c • a) b (c • f)

namespace Cut.Joined

export CutAPI (swap add_left smul_left)
end Cut.Joined

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

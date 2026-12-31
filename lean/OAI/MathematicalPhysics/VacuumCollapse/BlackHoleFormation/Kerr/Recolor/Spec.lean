module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs

/-!
# Gauge preparation slot

Takes a smooth slab close to a model, changes gauge over positive time,
hands off to the exterior solver near 0.005. The raw-field germ for the solver
is shifted back in time so 0.005 becomes zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open Filter Set
open scoped ContDiff Topology
open SmoothBranching.CEFE
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-- Early slab in the coordinates of the final output. -/
def early : Set (V 4) :=
  {z | z 0 ∈ Ioo (-0.01) 0.006 ∧ x z ∈ Ioo 0 0.505}

/-- Metric on `early`; raw-field germ at solver base. -/
structure Output where
  g : V 4 → Mat 4 4
  u : V 4 → Raw

def model (p : V 4) : Output := ⟨Model.g p, Model.raw p⟩

structure Good (p : V 4) (g : V 4 → Mat 4 4) (o : Output) : Prop where
  vac : VacuumOn ∞ early o.g
  eq : ∀ z ∈ early, z 0 < 0.001 → o.g z = g z
  germ : Outer.Germ p o.u
  seam : ∀ z ∈ Outer.base, ∀ᶠ y in 𝓝 z,
    (o.u y).metric = o.g (y + tx 0.005 0)

structure Close (k : ℕ) (o o' : Output) (b : ℝ) : Prop where
  metric : ∀ z ∈ early, bnorm2 k 0.5 (o.g - o'.g) z ≤ b
  germ : Outer.Small k (o.u - o'.u) b

def InputOK (n : ℕ) (δ : ℝ) (p : V 4) (g : V 4 → Mat 4 4) : Prop :=
  VacuumOn ∞ InSlab g ∧ InClose n g (Model.g p) δ

open SmoothBranching.Ultra in
/-- Preparation operator for smooth vacuum slabs with threshold δ
at input order n. Error control at order k; also pointwise secant property.
Reference parameter p fixed throughout, including for secants. -/
structure Prepares (k n : ℕ) (C δ : ℝ) (p : V 4) (f : (V 4 → Mat 4 4) → Output) : Prop where
  single {g ε} : 0 ≤ ε → ε ≤ δ → InputOK n ε p g →
    Good p g (f g) ∧ Close k (f g) (model p) (C * ε)
  pair {g g' d} : InputOK n δ p g → InputOK n δ p g' →
    0 ≤ d → InClose n g g' d → Close k (f g) (f g') (C * d)
  secant (θ : Quad) (g : Hy (Four → V 4 → Mat 4 4)) :
    Ev (∀ a, InputOK n δ p (g a)) →
    θ.Tame (InClose n) g → θ.Calm InSlab g →
    θ.Calm early (fun a => (f (g a)).g) ∧ θ.Calm Outer.base (fun a => (f (g a)).u)

class PreparationAPI : Prop where
  prepare (k : ℕ) :
    ∃ (n : ℕ) (C δ : ℝ), k ≤ n ∧ 0 < C ∧ 0 < δ ∧
    ∀ p : V 4, ‖p‖ ≤ δ → ∃ f, Prepares k n C δ p f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor

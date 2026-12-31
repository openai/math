module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Null ray flow in slice time

For a Lorentz metric `g` in coordinates with spacelike slices, this defines
the ray flow using slice time as parameter and keeping track of the spatial
momentum. Thus phase space has dimension six. `wav G p` is the corresponding
spacetime covector: for spatial momentum `p ≠ 0` it lifts `p` to a null
covector, with sign chosen so `wav G p` is nonnegative on future causal
vectors (positive time direction is future).

The flow is defined canonically where the metric is at least `C²` and the
momentum nonzero.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

/-- Hamiltonian: the lowest directional speed on normalized causal vectors.
The eikonal equation is ∂ₜu + H(∂ₓu) = 0. -/
def ham (G : Mat 4 4) (p : V 3) : ℝ :=
  minSpeed G (Pi.single 0 1) (tx 0 p)

/-- Lift spatial momentum to spacetime null covector. -/
def wav (G : Mat 4 4) (p : V 3) : V 4 :=
  tx (-ham G p) p

/-- Spatial velocity (= momentum derivative of the Hamiltonian). -/
def vel (G : Mat 4 4) (p : V 3) : V 3 :=
  sp (minVel G (Pi.single 0 1) (tx 0 p))

variable (g : V 4 → Mat 4 4)

/-- Force = minus the spatial derivative of the Hamiltonian. -/
def force (z : V 4) (p : V 3) : V 3 :=
  -sp (grad (fun y => ham (g y) p) z)

def field (q : ℝ × V 3 × V 3) : V 3 × V 3 :=
  let z := tx q.1 q.2.1
  (vel (g z) q.2.2, force g z q.2.2)

structure Regular (z : V 4) : Prop where
  cd : ContDiffAt ℝ 2 g z
  sliced_near : ∀ᶠ y in 𝓝 z, Sliced (g y)

def domain : Set (ℝ × V 3 × V 3) :=
  {q | Regular g (tx q.1 q.2.1) ∧ q.2.2 ≠ 0}

def rays : Evolution (V 3 × V 3) :=
  ode (domain g) (field g)

/-- The differential at a point is a future-increasing null covector. -/
def Optical (u : V 4 → ℝ) (z : V 4) : Prop :=
  bil (g z)⁻¹ (grad u z) (grad u z) = 0 ∧ ((g z)⁻¹ *ᵥ grad u z) 0 < 0

variable {g} {z : V 4}

lemma Regular.sliced (h : Regular g z) : Sliced (g z) :=
  h.sliced_near.self_of_nhds

lemma Regular.eventually (h : Regular g z) : ∀ᶠ y in 𝓝 z, Regular g y := by
  filter_upwards [h.cd.eventually (by simp), h.sliced_near.eventually_nhds]
    with y hy hy'
  exact ⟨hy, hy'⟩

lemma isOpen_domain (g : V 4 → Mat 4 4) : IsOpen (domain g) := by
  have ho : IsOpen {z | Regular g z} := isOpen_iff_mem_nhds.mpr fun _ h => h.eventually
  exact (ho.preimage ((txCLE 3).continuous.comp
    (continuous_fst.prodMk continuous_snd.fst))).inter
      (isOpen_ne_fun continuous_snd.snd continuous_const)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

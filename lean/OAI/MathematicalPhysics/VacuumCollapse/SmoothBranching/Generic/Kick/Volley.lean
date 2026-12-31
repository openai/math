module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth

/-!
# Kick menus

Cross-pairing two frequency lists gives matrix tests for non-finite rank
(Cd4–5). A single entry pairs probes on distinct rays, yielding an action
imprint with full jet control. Carrier amplitude and stationary phase only
need to be described at resonance; off resonance the imprint vanishes to
all orders.

A `Volley` here already factors in such a rank test: given a "dim"
predicate `small` valid off resonance and meeting an external rank criterion,
it supplies resonant entries (with common frequency among all requested
rays) *also* satisfying `small`. See also Cf4. The predicate will measure
smallness of a mixed reading of a family involving richer data than just
the output of that ray, so we use an abstract type for this family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Bichar Filter
open scoped Matrix Topology

/-- Observed propagation. Launch `z` at time `A`, observe at time `B`,
meeting the probes at time `t` in between. -/
structure Passage where
  g : Met
  A : ℝ
  B : ℝ
  z : Phase
  t : ℝ

/-- Spatial differential at meeting, paired with an event momentum. -/
def Passage.slope (p : Passage) (q : V 3) (v : Phase) : ℝ :=
  q ⬝ᵥ (phaseD (ray p.g) p.A p.z p.t v).1

abbrev Exit := HC (ℝ × Phase → Phase)

/-- Exit as function of scaled slow coordinate and launch. -/
def trueExit (p : Passage) (r : ℕ) (g m : HC Met) : Exit :=
  fun y => ray (g + (y.1 / K ^ r) • m) p.A y.2 p.B

/-- Through first slow derivative, as germs in space. -/
def Like (z : Phase) (F G : ℝ × Phase → Phase) : Prop :=
  ∀ᶠ z' in 𝓝 z, F (0, z') = G (0, z') ∧
    fderiv ℝ F (0, z') (1, 0) = fderiv ℝ G (0, z') (1, 0)

def imprint (y : Exit) : Hy (ℝ × Phase → ℝ) :=
  fun w => -taut (vertex ∅ y w) (coef {0, 1} y w)

/-- A strike reports a synthetic exit `y`. Only its first-order slow jet is
relevant. Asking for full regularity of `y` is convenient for substitution.
The true-exit clause is used where that exit too is known to be regular. -/
structure Strike (p : Passage) (r : ℕ) (g m : HC Met) (y : Exit)
    (u : Hy (ℝ × Phase → ℝ)) : Prop where
  root : Ev (vertex ∅ y =ᶠ[𝓝 (0, p.z)] vertex ∅ (trueExit p r g m))
  like' : Ev (OnCube {0, 1} (Like p.z y (trueExit p r g m)))
  regular : ∀ n, JRegular {0, 1} n y (0, p.z)
  left : ∀ n, JSmall n (coef {0} y) (0, p.z)
  right : ∀ n, JSmall n (coef {1} y) (0, p.z)
  error : ∀ n, JSmall n (imprint y - (Real.sqrt K)⁻¹ • u) (0, p.z)

structure Target (α : Type*) where
  g : α → HC Met
  m : α → HC Met
  ok : α → Prop
  small : α → Prop
  r : ℕ
  /-- Tag of an absolute spatial probe covector through the meeting event. -/
  tag : V 3 → M2

/-- Strike with prescribed frequency and amplitude for a family. -/
def Resonance {α : Type*} (p : Passage) (a : Target α) (q q' : V 3)
    (T T' : M2) : Prop :=
  ∃ l : Spark Phase,
    (∀ n, l.Glow n a.r p.z ((send T (a.tag q))ᵀ + (-1 : ℝ) ^ a.r • send T' (a.tag q'))) ∧
    (∀ v : Phase, fderiv ℝ l.phase (0, p.z) (0, v) = p.slope (q - q') v) ∧
    ∀ i j : Fin 2, ∃ (x : α) (y : Exit), a.ok x ∧
      Strike p a.r (a.g x) (a.m x) y (l.drive a.r i j) ∧ a.small x

/-- Over a cap of spatial probe momenta normalized to common rate. -/
def Volley {α : Type*} (p : Passage) (a : Target α) (U : Set (V 3)) : Prop :=
  (∀ (x : α) (y : Exit), a.ok x → Strike p a.r (a.g x) (a.m x) y 0 → a.small x) →
  ∀ Q : Finset (V 3), (Q : Set (V 3)) ⊆ U →
    ∃ (d : ℝ) (T : V 3 → M2), 0 < d ∧ (∀ q ∈ Q, Stretch (T q)) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → Resonance p a (d • q) (d • q') (T q) (T q')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

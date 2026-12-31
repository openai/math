module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Program
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Algebra

-- internal

/-!
# Deterministic features for statistical selection

Transferable facts used by the selection argument (`Close.Select`, [V] D9).
Need to treat simultaneous success, throughout the adaptive input domain,
at a cube point and noise. In particular `open_wave` and `open_cap` give
openness of moderate residual tests with strict bounds, on chart families:
we can use high norms to propagate a test to nearby parameters even though
we assume only pointwise continuity and bounded high norms.

Proof exported by `AccessAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

@[expose] public section
noncomputable section

attribute [local instance] Run.curr

open Set Stat
open Poly renaming Map → Deg

/-! ## Polynomiality under regularity constraints -/

section
variable [Trial] {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}
variable {E Z : Type} [AddCommGroup E] [Module ℝ E] [Gear E] [Gear.Lawful E]
  [AddCommGroup Z] [Module ℝ Z] {q : ℝ} {p : Y → E}

/-- Common domain of linearity under regularity constraints. -/
def vectors (q : ℝ) : Submodule ℝ E where
  carrier := {x | Gear.Has per q x}
  zero_mem' := Gear.has_zero
  add_mem' := Gear.Has.add
  smul_mem' c _ hx := Gear.Has.smul hx c

theorem deg_map (hp : Deg n p) (hr : ∀ x, Gear.Has per q (p x))
    (f : E → Z)
    (ha : ∀ a b, Gear.Has per q a → Gear.Has per q b → f (a+b) = f a + f b)
    (hs : ∀ a, Gear.Has per q a → ∀ c : ℝ, f (c • a) = c • f a) :
    Deg n (fun x => f (p x)) := /-impl-/
  hp.linearOn (vectors q) hr
    { toFun a := f a
      map_add' a b := ha a b a.2 b.2
      map_smul' c a := hs a a.2 c }

end

/-! ## Selection agenda -/

variable [Cut]

section
variable [Trial]

/-- Trial-wise features of the input domain, defect map and cap quadratic. -/
structure Access : Prop where
  compact : IsCompact Broad
  metrizable : TopologicalSpace.MetrizableSpace Broad
  feed_cont : ContinuousOn (fun v => feed v.1 v.2) Broad

  cell_reg {u z} : (u, z) ∈ Broad → Gear.Has per (m+20) (feed u z).cell
  deg_defect {Y : Type} [AddCommGroup Y] [Module ℝ Y]
      {u} {p : Y → Inlet} {a : Y → Met} {n : ℕ} :
    u ∈ cube → Deg n p → Deg n a → (∀ y, Gear.Has per 30 (p y).cell) →
    (∀ y, Gear.Has per 30 (a y)) →
    Deg (3 * n) (fun y => defect u (p y) (a y))
  deg_cap {Y : Type} [AddCommGroup Y] [Module ℝ Y]
      {u} {a : Y → Met} {n : ℕ} :
    u ∈ cube → Deg n a → (∀ y, Gear.Has per 30 (a y)) →
    Deg (2 * n) (fun y => capQuad u (a y))

  defect_chart {Y : Type} [TopologicalSpace Y]
      {A : Set Y} [FirstCountableTopology A] {v : Y → X 4 × State} {a : Y → Met} :
    MapsTo v A Broad → ContinuousOn v A →
    Chart (m+20) a A →
    Chart (m+2) (fun y => defect (v y).1 (feed (v y).1 (v y).2) (a y)) A
  cap_chart {Y : Type} [TopologicalSpace Y]
      {A : Set Y} [FirstCountableTopology A] {u : Y → X 4} {a : Y → Met} :
    MapsTo u A cube → ContinuousOn u A →
    Chart (m+20) a A →
    Chart (m+2) (fun y => capQuad (u y) (a y)) A

  open_wave {Y : Type} [TopologicalSpace Y]
      {A : Set Y} {u : Y → X 4} {a : Y → Met} :
    MapsTo u A cube → ContinuousOn u A →
    Chart (m+2) a A → ∀ b : ℝ,
    IsOpen {y : A | ∃ r < b, Clears (bg (u y)) (a y) r}
  open_cap {Y : Type} [TopologicalSpace Y]
      {A : Set Y} {a : Y → Vec} :
    Chart (m+2) a A → ∀ b : ℝ,
    IsOpen {y : A | ∃ r < b, FBall m (-1) (a y) r}

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

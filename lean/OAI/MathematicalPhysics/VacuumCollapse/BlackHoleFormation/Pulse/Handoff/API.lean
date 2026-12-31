module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Nook

/-!
# Going from compact slabs to the initial Kerr slab

The slot `k` can be taken to be the regularity index required for the
long-time stability input. The output estimate is Lipschitz for a fixed Kerr
comparison target. To use a common map on many related inputs, fix a small
`α` dominating their errors.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open Filter Kerr

def Admissible (n : ℕ) (A : ℝ) (a : V 3) (α : ℝ) (c : Chest) : Prop :=
  Chest.Approx n (7 * A) c ∧ Chest.Near n (7 * A) c (Chest.target a) α

open SmoothBranching.Ultra
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-- Guarantees for a single continuation map `f`:

* a spacetime matching the compact slab, with far estimates and a
  late slab eligible for the Kerr stability result;
* Lipschitz control of the late slab;
* expansion at spatial infinity determined by two sphere fields;
* preservation of secant convergence in the late slab. -/
structure Courier (k n : ℕ) (A C : ℝ) (a : V 3) (α : ℝ)
    (F : ADM.Expansion) (f : Chest → V 4 → Mat 4 4) : Prop where
  single (c) : Admissible n A a α c →
    Far k A 0.02 a (f c) ∧ Matches A 0.02 a (f c) c ∧
    Input k (tx 0 a) (f c) (C * α)
  lip (c d) : Admissible n A a α c → Admissible n A a α d →
    ∀ β, Chest.Near n (7 * A) c d β → InClose k (f c) (f d) (C * β)
  fits (c) : Admissible n A a α c →
    FitsBundle F (c.finalCharge A) (back a (f c))
  calm {θ : Quad} {c : Hy (Four → Chest)} :
    Ev (∀ i, Admissible n A a α (c i)) → Ready θ n A c → θ.Calm InSlab (fun i => f (c i))

class CourierAPI : Prop where
  build : ∃ F : ADM.Expansion, ∀ k : ℕ, ∀ᶠ A : ℝ in atTop,
    ∃ (n : ℕ) (C δ : ℝ), k ≤ n ∧ 0 < C ∧ 0 < δ ∧
      ∀ (a : V 3) (α : ℝ), 0 < α → α ≤ δ → ‖a‖ ^ 2 ≤ α →
        ∃ f, Courier k n A C a α F f

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

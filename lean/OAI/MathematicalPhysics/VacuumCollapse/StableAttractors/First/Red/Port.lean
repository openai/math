module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame

/-!
# Entry to the reduction

Common hypotheses and maps.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

/-- Fill in the cap stress and gas fields: the metric, gauge and launch are unchanged. -/
def fill (r : Ref) (c : Cell) : Frame :=
  ((c.g, c.β, c.a, cap r c), bright c)

def dfill (r : Ref) (c h : Cell) : Frame :=
  ((h.g, h.β, h.a, dcap r c h), dbright c h)

/-- Enough to run the cap reduction through H^n near a metric. -/
structure Site (n k : ℕ) (a : Anchor) (g : Met) : Prop where
  order : 20 ≤ n
  base : ∃ K, Base k (n+1) g K
  dock : ∃ K, Dock n k a K
  safe : ∃ K, Safe k a.ref g K

/-- Conditions on a cell for the reduction. -/
structure Entry (n k : ℕ) (vac : Bool) (a : Anchor) (c : Cell) : Prop
    extends Site n k a c.g where
  has : Gear.Has k n c
  allowed : c.Allowed vac a.e
  gentle : vac = false → Gentle c.g (rate n)

/-- Cell as variation at prescribed level. -/
structure Input (n k : ℕ) (vac : Bool) (e : ℝ) (c : Cell) : Prop where
  has : Gear.Has k n c
  higher : Gear.Has k (n+1) c.g
  allowed : c.Allowed vac e

/-- Uniform estimates context for cap reduction. -/
structure Port (n : ℕ) (k : ℋ ℕ) (a : ℋ Anchor) (g : ℋ Met) : Prop where
  order : 20 ≤ n
  base : Based k (n+1) g
  dock : Moored n k a
  safe : Secure k a.ref g

/-- Uniform estimates context for the full reduction. -/
structure Fleet (n : ℕ) (k : ℋ ℕ) (vac : Bool) (a : ℋ Anchor) (c : ℋ Cell) : Prop
    extends Port n k a c.g where
  has : Ev (Gear.Has k n c)
  allowed : Ev (c.Allowed vac a.e)
  room : vac = false → Roomy n k c.g
  launch : ∃ K : ℝ, Ev (Gear.Ub n c.β K)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

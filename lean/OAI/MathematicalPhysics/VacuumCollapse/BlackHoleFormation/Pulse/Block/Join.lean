module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Valid

/-!
# Joining exact blocks

Joined cells agree over both closed AP domains. Domain tops of adjacent
cells must match depth; the new top may be higher (retaining at least the
old domains), and can be smoothed in an arbitrarily thin temporal buffer.
The buffer can be kept off any region bounded away to the future of the seam on which we
want to preserve even the chosen off-domain extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Cell

/-- Preservation on a closed domain. -/
structure Covers (c c₁ : Cell P) (K : Set P) (d : Cue P) : Prop where
  le : ∀ v ∈ Icc 0 d.T, c₁.top v ≤ c.top v
  eq : ∀ᶠ p in 𝓝ˢ K, EqOn (c.u p) (c₁.u p) (c₁.box d).set

/-- Optional upper bound on depth. -/
def Small (c : Cell P) (d : Cue P) : Prop :=
  ∀ v ∈ Icc 0 d.T, c.top v < 2

/-- Requirements on the combined cell: preserve both cells and their bookend depths. -/
structure Joined (c a b : Cell P) (K : Set P) (d h : Cue P) : Prop where
  first : c.Covers a K d
  last : (c.later d.T).Covers b K h
  start : c.top 0 = a.top 0
  finish : c.top (d.concat h).T = b.top h.T
  tiny : a.Small d → b.Small h → c.Small (d.concat h)

/-- Exact preservation (even off-domain) starting at a given time. -/
structure Keeps (c b : Cell P) (δ : ℝ) : Prop where
  top : ∀ v ≥ δ, c.top v = b.top v
  u : ∀ p, ∀ z : Pt, δ ≤ z.v → c.u p z = b.u p z

end Cell

/-- Join cells just knowing data, tilt and depth match at the seam. -/
class JoinAPI : Prop where
  join {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {K : Set P} {a b : Cell P} {d h : Cue P} {x y z : P → Face}
    (hk : 2 ≤ k) (hK : IsCompact K)
    (ha : a.Valid k K d x y)
    (hb : b.Valid k K h y z)
    (hm : d.finish = h.start)
    (ht : a.top d.T = b.top 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ c : Cell P, c.Valid k K (d.concat h) x z ∧
      c.Joined a b K d h ∧ (c.later d.T).Keeps b δ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

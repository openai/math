module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt

/-!
# Boundary conditions useful for causality

As in `Geo.Causal.Def`, interpret these for regular spacetimes. Boundary
means the non-interior points of `S.pts` (in charts). `Base` is the spacelike
entry-boundary condition; not to be confused with `Based`, the one-sided
Cauchy property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

variable (S : ST)

/-- Locally compact (in the strong sense after using Hausdorffness). -/
def LCAt (p : S) : Prop :=
  ∃ K ∈ 𝓝[S.pts] p, K ⊆ S.pts ∧ IsCompact K

def LC : Prop := ∀ p ∈ S.pts, S.LCAt p

/-- Locally, no timelike arc can end at a boundary point. -/
structure InGate (p : S) : Prop where
  lc : S.LCAt p
  ends : ∀ᶠ q in 𝓝[S.pts] p, ∀ ⦃x⦄, S.Lt x q → S.Interior q

/-- Boundary locally one-way, inward or outward. This suffices for push-up. -/
def Gated : Prop :=
  ∀ p ∈ S.pts, S.InGate p ∨ S.rev.InGate p

/-- Spacelike slice: locally a temporal level set. -/
structure Slice (A : Set S) : Prop where
  sub : A ⊆ S.pts
  defines : ∀ p ∈ A, ∃ f, S.TempoAt f p ∧ ∀ᶠ q in 𝓝[S.pts] p, q ∈ A ↔ f q = 0

/-- Single boundary face at a point, defined by the zero level of a
regular function with nonzero derivative and domain on its nonnegative
side. The last two fields ensure fullness: in a chart, extending the defining
function defines the domain by the same inequality in a neighborhood. -/
structure InFace (A : Set S) (f : S → ℝ) (p : S) : Prop where
  pt : p ∈ S.pts
  mem : p ∈ A
  reg : S.FuncAt 1 f p
  nonzero : ∃ v, S.deriv f p v ≠ 0
  defines : ∀ᶠ q in 𝓝[S.pts] p, q ∈ A ↔ f q = 0
  side : ∀ᶠ q in 𝓝[S.pts] p, 0 ≤ f q
  lc : S.LCAt p
  interior : ∀ᶠ q in 𝓝[S.pts] p, q ∉ A → S.Interior q

def BaseAt (A : Set S) (p : S) : Prop :=
  ∃ f, S.InFace A f p ∧ S.TempoAt f p

/-- Spacelike past boundary. -/
structure Base (A : Set S) : Prop where
  sub : A ⊆ S.pts
  face : ∀ p ∈ A, S.BaseAt A p
  interior : ∀ p ∈ S.pts, p ∉ A → S.Interior p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

module

public import OAI.NumberTheory.Langlands.BLine.Box

/-! # The strict (trunk) part of a box and separation -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BLine.Box

variable {K : Type*} [NontriviallyNormedField K] (b : Box K)

/-- The part satisfying all strict inequalities. Usually smaller than the
interior. In the separated case this is a connected component of the interior
reaching every boundary vertex. -/
def trunk : Set (BLine K) :=
  {x | x b.outer.c < b.outer.r ∧ ∀ d ∈ b.holes, d.r < x d.c}

/-- Strictly separated holes, strictly contained. -/
structure Sep : Prop where
  inside : ∀ d ∈ b.holes, dist d.c b.outer.c < b.outer.r ∧ d.r < b.outer.r
  apart : ∀ d ∈ b.holes, ∀ e ∈ b.holes, d ≠ e → d.r < dist d.c e.c

end OAI.NumberTheory.Langlands.BLine.Box

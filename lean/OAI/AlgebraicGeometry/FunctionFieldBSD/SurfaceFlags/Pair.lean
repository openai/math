module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Map
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPair

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace BFlag

variable {X Y : Scheme.{0}}

/-- Pair (X,D). Definitional `Et.SchPair.ofClosed (F.ι 1)`. -/
abbrev pair (F : BFlag X) : Et.SchPair where
  X := X
  boundary := Set.range (F.ι 1)
  closed := (F.ι 1).isClosedEmbedding.isClosed_range

theorem boundary_iff (F : BFlag X) (p : X) : p ∈ F.pair.boundary ↔ ¬ IsUnit (F.x p) := by
  change p ∈ Set.range (F.ι 1) ↔ _
  rw [(F.reg_x.thick 1).mem_range_iff]
  rw [Pi.pow_apply, pow_one]

abbrev mapPair {F : BFlag X} {G : BFlag Y} {f : X ⟶ Y} (h : G.pull f = F) :
    F.pair.Hom G.pair :=
  ⟨f, by
    subst F
    intro p
    rw [boundary_iff, boundary_iff, pull_x, Scheme.Hom.rawMap_apply, isUnit_map_iff]
    exact id⟩

end BFlag
end OAI.AlgebraicGeometry.FunctionFieldBSD

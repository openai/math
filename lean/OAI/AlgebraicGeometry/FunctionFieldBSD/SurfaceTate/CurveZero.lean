module

public import OAI.NumberTheory.Transcendence.Deep.Et.SchPair
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-!
# Class vanishing on curve pullbacks
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Et

variable {k : Type} [Field k] {P : SchPair}

/-- The absolute class pulls back to zero along all curves. -/
def CurveZero (s : P.X ⟶ Sp k) {n : ℕ} (v : P.H (ZMod n) 2) : Prop :=
  ∀ (C : SchFT k) (f : C.X ⟶ P.X), f ≫ s = C.π →
    IsProjective C.π → Smooth C.π → IsIntegral C.X → Order.krullDim C.X = 1 →
    Et.pullH (ZMod n) f 2 (P.π (ZMod n) 2 v) = 0

/-- Pair of a closed immersion. Definitionally `SchPair.ofClosed`. -/
abbrev pair {X D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] : SchPair where
  X := X
  boundary := Set.range i
  closed := i.isClosedEmbedding.isClosed_range

end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

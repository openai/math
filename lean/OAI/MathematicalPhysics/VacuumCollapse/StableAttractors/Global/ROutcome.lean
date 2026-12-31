module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RSea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREchoes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GlobalW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGDef

/-!
# Assembly output

See `Assembly`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false
public section
noncomputable section

open Set
open EarlySlab (disc)

variable {M : Atlas 3}

/-- For each initial local identification. Emission and escape properties
deferred until after finding the curvature emitters (`Echoes`). -/
structure ClosedSlab (D : Dev M) (f : X 3 → M) (P : CollapsePatch D.toST)
    (Λ : ℝ) (J : ℕ) : Prop where
  embedded : P.Embedded D.base
  rooted : P.Rooted D.base
  window : P.bridge.Window D.base Λ J
  marks : EqOn (P.place ∘ X.cons 0) (D.mark ∘ f) disc
  footprint : ∀ x ∈ M.pts, D.mark x ∈ P.region → x ∈ f '' disc
  after : ∀ {es c κlo κstar}, 0 < c → P.Echoes D.base es c κlo κstar →
    P.bridge.Portal D.base Λ J ∧ P.bridge.Reaches es.Event ∧ P.FutureBoundary ∧ P.Escape

/-- For an AF collapse. Also the trichotomy consequences after `Echoes`. -/
structure AFSlab (D : Dev M) (C : Pieces) (P : CollapsePatch D.toST) (J : ℕ) : Prop where
  early : P.early = C.early
  embedded : P.Embedded D.base
  rooted : P.Rooted D.base
  after : ∀ {es c κlo κstar}, 0 < c → P.Echoes D.base es c κlo κstar →
    P.FutureBoundary ∧
    (∃ B : Bridge D.toST, ∃ water, B.Sea D.base P J es.Event C.far C.d water) ∧
    (∀ p ∈ D.pts, ∀ v, D.Timelike p v → BddAbove (D.times p v)) ∧
    ∀ a b x v, D.SingularRay a b x v → P.ToTip x (Ioo a b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

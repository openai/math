module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.SectionBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast

/-!
# Additional properties of short decks

Needed downstream by scanner and coupling arguments but not the generic
window solve. Certificates are included behind the opaque predicates
of registration. This way the macro and mild chart APIs do not need to expose
the full imports about profile variation and nominal rays. See
`Opt.Transfer` to open the seal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K shutter stationI)

variable [Epoch]

/-- Profile transfer for the interior deck. -/
def Transfers (d : ℋ Deck) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (size : ℋ ℝ) (h f : ℋ (X 4 → E)), Profile size h f →
    Pair K d (K.val ^ Region.interior.soft) size (h ∘ d.host.y) (f ∘ d.act.y) ∧
    ∀ (x p : ℋ (X 4)), Ev (x ∈ d.dom ∧ d.w < |x 0|) →
    K.Negl (p - d.host.y x) → Ev (f p = h p)

/-- Strong-force regions are tied to an ideal bend and its direction fan.
In particular in the last clause a tilted vector
`∂U + t • ∂time` maps nearly to a (scaled) nominal fan tangent. -/
def Pins (R : Region) (l : ℋ Ruling) (d : ℋ Deck) : Prop :=
  ∃ i : ℋ Kit.Lens, Ev (i.Ok ∧ l = i.ruling R) ∧
    ∀ x : ℋ (X 4), Ev (x ∈ d.strong) →
      R = .interior ∧
      K.g.Dom (d.host.y x - i.pt) (shutter ^ (0.05 : ℝ)) ∧
      K.g.Dom (d.host.gen x - Ray.event 1 (Ray.rhs stationI 0 i.t i.z))
        (shutter ^ (0.05 : ℝ)) ∧
      ∃ (t θ : ℋ ℝ), K.Mag 0 t ∧ Ev (0 < t ∧ θ ∈ Set.Icc 0 1) ∧
        K.g.Dom ((d.host.J x).mv (X.cons 1 (X.cons t 0)) -
            t • Ray.event 1 (Ray.rhs stationI 0 i.t (Kit.Cast.fan i θ).z))
          (shutter ^ (0.05 : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

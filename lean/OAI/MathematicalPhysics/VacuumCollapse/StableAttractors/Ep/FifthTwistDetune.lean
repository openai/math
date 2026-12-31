module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistBare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock

/-!
# Detector detuning lemma

Localization shortcut for detector LF variation supported away
from center. Assume each active ray admits an order-one (exponent
zero) transfer frequency when shifting along that ray (and inputs
pass the shift test). Then the variation is a sum, up to negligible,
of profiles with order-one shift frequency. Thus goes silent after
the subsequent filtering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth
variable [Epoch]

/-- Sum of oscillatory profiles. -/
inductive Muted : ℋ Profile → Prop
  | signal {f : ℋ Profile} {v : ℋ (X 3)} {ω : ℋ ℝ} {c : ℝ}
      (hf : K.Rapid (0.051 - a) c f)
      (hv : K.Fine 0 v) (hw : K.Mag 0 ω)
      (ht : K.Twists v (fun _ => ω) (fun _ => f)) : Muted f
  | add {f g : ℋ Profile} (hf : Muted f) (hg : Muted g) : Muted (f+g)
  | similar {f g : ℋ Profile} {c : ℝ} (hf : Muted f)
      (hg : K.Rapid (0.051 - a) c g) (he : K.Similar f g) : Muted g

/-- Inputs allowing the shifts; aperture cost here .89q in width labels. -/
structure Detuned (g : ℋ Gate) (k : ℋ Addr) (u : ℋ (Addr → Profile)) : Prop where
  ok : LeafOK g k (0.051 - a) u
  aperture {i : ℋ Addr} : Ev (i ∈ (g.recipe.row k).inputs) →
    ∀ y : ℋ (X 3), ¬ K.Bd (-0.89*q) y → K.Negl (u i y)
  ray {j : ℋ Addr} : Ev (j ∈ (g.recipe.row k).inputs ∨ j = (g.recipe.row k).out) →
    ∃ (d : ℋ (X 4)) (ω : ℋ (Addr → ℝ)),
      K.Fine (0.89*q) d ∧ Ev ((g.label j).proj.mv d = 0) ∧
      ShiftRow g k d (fun i _ => ω i) ∧
      K.Mag 0 (ω (g.recipe.row k).out) ∧
      ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        K.Twists ((g.label i).proj.mv d) (fun _ => ω i) (fun _ => u i)

/-- Muting of the linear LF response at zero, away from physical center. -/
class Detune : Prop where
  law {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hl : Ev ((g.recipe.row k).out ∈ g.links))
      {u : ℋ (Addr → Profile)} (hu : Detuned g k u) (j : ℋ ℤ)
      {f : ℋ LF} (hf : LFGood 0.051 1.001 f)
      (hz : ∀ x : ℋ (X 4), K.Bd (-0.882*q) (x - (sillAt g.addr j).x) → Ev (f x = 0)) :
    Muted (K.pcoeff .arc (fun t => g.gain k • g.bare (t • f) j k u) 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

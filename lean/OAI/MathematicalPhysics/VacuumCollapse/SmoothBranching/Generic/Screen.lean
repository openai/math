module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.GenericPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed

/-!
# Using the genericity criterion in an arena

Record the actual metric (decoded from the chamber field) in the ambient
Banach space of high-regularity metrics; this lets us apply IFT and the
non-finite-rank test in terms of ordinary smooth functions and cube jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Stab
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

namespace Arena

variable (u : Arena)

def panel : Panel where
  B := u.B
  j := u.s.cmd.job
  kit := u.s.cmd.kit
  knobs z := (u.a.recipe.blend z).2.2

def G (x : View u.B) : u.panel.Space :=
  u.panel.captureAux (u.a.play x).I (u.a.play x).z

end Arena

class ScreenAPI [Stadium] : Prop where
  metric {u : Arena} {x} : u.Good → x ∈ u.U →
    u.panel.metric (u.G x) = (u.a.play x).I
  knobs {u : Arena} {x} : u.Good → x ∈ u.U →
    u.panel.z (u.G x) = (u.a.play x).cmd.knobs
  screen {u : Arena} {p} : u.Good → u.Has p →
    u.panel.Screen u.G p keyhole (u.star p).site.program
  matchesKit {u : Arena} {p} : u.Good → u.Has p →
    let v := u.star p
    u.panel.kit.Matches u.panel.j v.site.i (u.panel.metric (u.G (p, 0))) v.cmd.knobs
      (u.panel.z (u.G (p, 0))) 0 0
  tame {u : Arena} {p} {q : HC (View u.B)} :
    u.Good → u.Has p → Path (p, 0) q →
    ∀ t ⊆ duo, Tame u.panel.j.P (u.panel.M + 1) (coef t (u.a.play q).I)

namespace Arena.Good

export ScreenAPI (metric knobs screen matchesKit tame)

variable [Stadium] [ScreenAPI] {u : Arena} {p : Page}

lemma starMetric (h : u.Good) (hp : u.Has p) :
    u.panel.metric (u.G (p, 0)) = (u.star p).I :=
  h.metric hp

lemma starKnobs (h : u.Good) (hp : u.Has p) :
    u.panel.z (u.G (p, 0)) = (u.star p).cmd.knobs :=
  h.knobs hp

end Arena.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

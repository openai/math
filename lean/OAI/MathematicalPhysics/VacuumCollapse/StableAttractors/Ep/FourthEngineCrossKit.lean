module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI

-- internal

/-!
# Hessian bounds and algebra after tuning

As for the first variation, a metric input enters via its spacetime
jet (two derivatives) or its readings on a patch. The losses here
are crude: at most two derivatives per input.

Symmetry and homogeneity are exact on *all* inputs. For additivity
we require band caps (in particular smoothness on the domain and
the read patch); we record this one modulo null.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open ER Fourth.I

@[expose] section
variable [Epoch]

structure CrossRules (d : SView) (ε : ℝ) : Prop where
  /-- Full Hessian at root reserve. -/
  band {x i j : ℝ} {s t : ℋ XState} :
    2*p ≤ x → d.Band root x i s → d.Band root x j t →
    d.Band root x (i+j + 4*x + ε) (crossState s t)

  /-- Feedback from the mixed constraint is slow and on the sensor patch. -/
  back {x i j : ℝ} {s t : ℋ XState} :
    d.Band root x i s → d.Band root x j t →
    (View.all K (X 4)).Band 0 Region.interior.soft (i+j + ε)
      (frozenStar.varF gStar (crossFreeze s t) 0)

  support (s t : ℋ XState) :
    Ev (tsupport (frozenStar.varF gStar (crossFreeze s t) 0) ⊆ readPatch)

  swap (s t : ℋ XState) : Ev (crossState s t = crossState t s)

  scale_left (c : ℋ ℝ) (s t : ℋ XState) :
    Ev (crossState (c • s) t = c • crossState s t)

  add_left {x : ℝ} {s s' t : ℋ XState} :
    d.Cap x s → d.Cap x s' → d.Cap x t →
    d.Null (crossState (s+s') t - (crossState s t + crossState s' t))

/-- Unweighted views used in the Hessian estimates. -/
structure CrossBounds (ε : ℝ) : Prop where
  work : CrossRules (stateV (workV 20)) ε
  wedge : CrossRules (wedS 20 0) ε
  wide : CrossRules (wedS 50 0) ε
end

namespace CrossRules
variable [Epoch] {d : SView} {ε x : ℝ} (h : CrossRules d ε)
include h

lemma scale_right (c : ℋ ℝ) (s t : ℋ XState) :
    Ev (crossState s (c • t) = c • crossState s t) := /-impl-/ by
  evt [h.swap s (c • t), h.scale_left c t s, h.swap t s] with a b e
  rw [a, b, e]

lemma add_right {s t t' : ℋ XState}
    (hs : d.Cap x s) (ht : d.Cap x t) (ht' : d.Cap x t') :
    d.Null (crossState s (t+t') - (crossState s t + crossState s t')) := /-impl-/ by
  apply (h.add_left ht ht' hs).congr
  evt [h.swap (t+t') s, h.swap t s, h.swap t' s] with a b e
  rw [a, b, e]

end CrossRules

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

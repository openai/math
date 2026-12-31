module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Cutoff algebra around the source

Classes for the flat cutoff argument in V J6.3. See `FlatAPI` for
the estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false

open scoped ContDiff
open Filter Topology

open Wedge Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Test function supported on the wedge and infinitely flat at the axis. -/
structure Flat (D : Drum) (f : X 4 → V) : Prop where
  smooth : COn ⊤ f univ
  zero (w : List (Fin 4)) (t : ℝ) : pds w f (D.axis t) = 0
  compact : HasCompactSupport f
  supp : tsupport f ⊆ D.wedge

/-- Flat functions depending on the scale, negligible with all derivatives,
with support in a fixed compact. -/
structure ZTiny (K : Scale) (D : Drum) (f : ℋ (X 4 → V)) : Prop where
  flat : Ev (Flat D f)
  compact : ∃ S, IsCompact S ∧ Ev (tsupport f ⊆ S)
  negl (w : List (Fin 4)) (x : ℋ (X 4)) : K.Negl (pds w f x)

/-- Aligned radius around axis. -/
def rad (D : Drum) (x : X 4) := len (D.rel x)

lemma rad_pos_iff (D : Drum) (x) : 0 < rad D x ↔ x ∈ D.punct :=
  len_pos.trans sub_ne_zero

/-- Rates for coefficients: bounded, derivatives polynomial cost in inverse radius.
Bounds on each bounded-time set separately, wedge-restricted; on
the axis we require only continuity. Typical example: the metric
and its low derivatives. -/
structure Rock (D : Drum) (g : X 4 → V) : Prop where
  continuous : ContinuousOn g D.wedge
  smooth : COn ⊤ g (D.wedge ∩ D.punct)
  sym : ∃ n : ℕ, ∀ x : ℋ (X 4), Ev (x ∈ D.wedge ∩ D.punct) →
    ordinary.Dom (x 0) 1 →
    ordinary.Sym ⊤ g x (fun _ => (rad D x)⁻¹ ^ n) 1

/-- Cut out radius 1/k. -/
def keep (D : Drum) (k : ℝ) (x : X 4) := Real.smoothTransition (k * rad D x - 1)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

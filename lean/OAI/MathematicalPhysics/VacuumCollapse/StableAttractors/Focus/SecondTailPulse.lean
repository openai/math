module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPulseBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core.SecondTailPulseCusp

-- internal

/-!
# Pulse-profile insertion for focused waves

API for the match between the leading tail of fast radiation and the
leading cusp (through first variation as needed). Definitions: `emit` via `Emitter`. Proofs in namespace `Pulse.Core`:

* `Samples` for properties of the profile itself (and incoming phase).
* Matching fast radiation to the bridge.
* Comparison to the cusp and the leading match.

Statements under uniform hypotheses as in the intended application;
see proofs for what is strictly needed (in particular no need for
`ho` here).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

public section
noncomputable section

section
namespace Pulse
open ER Veil Tail Wedge
open Source (Profile)

variable {c : Source.Config} {j : Job c} (v : j.Venue) (K : Scale)
local notation "k" => (K.val)

namespace Input

variable [c.Ready] {v K}
variable {pin : Bool} {u : ℋ (Harp j)} {s : ℋ (Scroll c)}
variable (h : Input v K pin u s) (hg : Ground j) (hv : v.Sound) (ho : 1 ≤ j.order)
include h hg hv ho

set_option linter.unusedSectionVars false -- retain uniform API hypotheses -- internal

theorem regular (n : ℕ) : Regular j v K (msg v k n u s) := /-impl-/
  Core.regular hv h n

theorem primitive (n : ℕ) :
    ∃ μ : ℋ Profile, Regular j v K μ ∧ Ev (pds (List.replicate n 0) μ = msg v k n u s) := /-impl-/
  Core.primitive hv h n

/-- Agreement up to negligible (base choice, no extra primitives requested). -/
theorem consistent {u' : ℋ (Harp j)} {s' : ℋ (Scroll c)}
    (h' : Input v K pin u' s')
    (hu : ∀ (i : j.Id) (h : ℤ) (x : ℋ Pt), Ev (Label x) → K.Negl (u i h x - u' i h x))
    (hf : ∀ x : ℋ Pt, Ev (x ∈ v.exterior) →
      K.Negl (s.phi (a k, 0) x - s'.phi (a k, 0) x))
    (x : ℋ (X 3)) :
    K.Negl (msg v k 0 u s x - msg v k 0 u' s' x) := /-impl-/
  Core.consistent hv h hu hf h' x

/-- Leading match. Relative to the cusp depth weight, we gain a depth power
(at a specified polynomial cost) plus negligible. -/
theorem flash_bound (n : ℕ) {d : ℋ (ℝ × ℝ → Chord c)} (hd : Path j K s d)
    (x : ℋ Pt) (hx : Ev (x ∈ j.D.strip ∩ j.D.punct)) (hc : Cv (j.ρ x) 0)
    (N : ℝ) :
    K.g.Sym ⊤ (flash v pin k n u s d) (0, x) (k • Sum.elim (1 : Unit → ℝ) (j.cost x))
      (j.ρ x ^ j.m * (k ^ (4*c.W) * j.ρ x ^ (c.α / 10) + k ^ N))
      (Mask.limit 1).left := /-impl-/
  Core.flash_est hg hv h hd n hx hc N

end Input
end Pulse
end

namespace Scroll.Packed

theorem phi_incoming {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale} {s : ℋ (Scroll c)}
    (hs : Packed v K s) :
    v.IncPhase K.g Set.univ (s.phi (a K.val, 0)) := /-impl-/
  Pulse.Core.incoming hs (Ev.all Pulse.Core.a_pair)

end Scroll.Packed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

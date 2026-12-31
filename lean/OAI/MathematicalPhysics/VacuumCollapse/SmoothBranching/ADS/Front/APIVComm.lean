module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Potential estimates on the cylinder

For the long estimates in ADS Y, the positive and resolvent arguments
include commutations through the scalar phase. It's convenient to
sandwich this potential by cone cutoffs to get a good operator on all
frequencies. We record here gains in commuting with operators having
smooth principal symbols, and with first order momentum generators.
We also use propagation of bandwidth by this operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

open Action

/-- Cone compression used on the phase. -/
def compress [Period] (A : COp WaveIx WaveIx) : COp WaveIx WaveIx :=
  coneBump 0.45 0.6 ⊚ A ⊚ coneBump 0.45 0.6

variable [Request] [Design] [Scene] [Press] [Kit]

/-- Contract for compression, commutators and full bandwidth.
The commutator gains are in path spaces; this accounts for concentration
in time of the worse pieces of the phase. -/
class PressComm : Prop where
  compress_eq :
    Ev (∀ (v : Veil) {x : Wave}, InCone 0.4 x → compress v.op x = v.op x)

  /-- Commutator with a smooth zero-order operator, sign-preserving in
  principal symbol. -/
  comm_G {v : Hy Veil} (hv : Veil.Basic v)
    {G : Hy (COp WaveIx WaveIx)} {a : Hy (FSym WaveIx WaveIx)}
    (hg : Principal faint 1 0 G a)
    (hs : Ev (∀ x ζ, 1 < ‖ζ‖ → ∀ j i, a x ζ j i ≠ 0 → j.1 = i.1))
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    ‖pair y ((compress v.op ⊚ G - G ⊚ compress v.op) x)‖ ≲[faint]
      N ^ (-0.69 : ℝ) * X opPath x * X opPath y

  /-- Commutator with a momentum whose vector field is small, especially
  near each concentration event. -/
  comm_mom [Pace] [Span] {v : Hy Veil} (hv : Veil.Basic v) (hp : Veil.Placed v)
    {z : Hy (ESU → V 4)} (hz : Coeff faint (N ^ (-0.3 : ℝ)) z)
    (hz' : ∀ (u : Hy PartVeil), Ev (u ∈ v) → ∀ p : Hy ESU,
      Ev (arc p.1 u.tc ≤ 3 * u.R) →
      |Real.sin p.1| + ‖imQ p.2.val‖ ≲[faint] u.R →
      ‖z p‖ ≲[faint] N ^ (-0.3 : ℝ) * u.R)
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    ‖pair y ((compress v.op ⊚ momOp z - momOp z ⊚ compress v.op) x)‖ ≲[faint]
      N ^ (-0.1 : ℝ) * X opPath x * X opPath y

  fullBw [Pace] [Span] {v : Hy Veil} (hv : Veil.Basic v) (hp : Veil.Placed v)
    {l p : Hy ℝ} (hl : N ≲[faint] l) {x : Hy Wave} (hx : Leak.FullBw l p x) :
    Leak.FullBw l p (compress v.op x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

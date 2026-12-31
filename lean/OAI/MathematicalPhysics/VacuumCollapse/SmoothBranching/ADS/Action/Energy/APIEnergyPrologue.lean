module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISpine

/-!
# A priori bounds for physical histories

The estimates needed to continue smooth physical solutions, including variation
of the controls. The construction of the actual partial family `Vessel` and the
proof of its continuation properties can then be done separately.

* Keep uniform solder margin, here encoded by a small connection perturbation
  (`Low`). We allow twice the threshold in the classical bootstrap.
* `OK`: actual gauged history extending the strip seed, up to any time
  between the seed top and the requested top, with that margin.
* `Prologue` contract:
  - uniqueness;
  - persistence (control at order D suffices for all higher orders);
  - tiny deviations in short experiments (apply at first exit).

Compare ADS `xlocal` persistence and short continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Years Set
open scoped FastInstances FastInstances.Normed

variable [Request] [Design]

section
variable [Moment]

/-- Window bound. -/
def Dose (k : ℕ) (B t : ℝ) (v : ESU → State) : Prop :=
  ∀ q ∈ Escape.centers (-L) t, dNorm k (iSlabVol (Escape.box q)) v ≤ B

def Low [StagePt] (t : ℝ) (f : ESU → Phase) : Prop :=
  ∀ p ∈ iSlab (Icc (-L) t), ‖(paper f p).vals.a‖ ≤ 2 * N ^ (-kap)

structure OK [Primitive] [Dial] [Fleet] [Strip.Seed] [Tempo] [StagePt] [Voyage] [UIdx]
    (w : Control) (t : ℝ) (f : ESU → Phase) : Prop where
  control : w ∈ controlSet
  time : t ∈ Icc (Strip.time 6) (duration w + 2*L)
  spine : BoundSpine t f (Strip.seed w)
  low : Low t f

end

class Prologue [Scene] [Pace] [Dial] [Fleet] [Stage] [Primitive] [Strip.Seed] : Prop where
  uniq [Voyage] :
    Ev (∀ w t f g, OK w t f → OK w t g → EqOn f g (iSlab (Iic t)))
  high [Voyage] :
    Ev (∀ (B : ℝ) (k : ℕ), ∃ C : ℝ, ∀ w t f, OK w t f →
      dNorm D (iSlabVol (Icc (-L) t)) (paper f) ≤ B →
      dNorm k (iSlabVol (Icc (-L) t)) (paper f) ≤ C)
  start [Voyage] (k : ℕ) (hk : D ≤ k) :
    ∃ c : ℝ, Ev (∀ w t f, OK w t f → w.1 = 0 →
      let n := m * M ^ c
      t = Strip.time 6 ∨ Dose k n t (paper f) → Dose k (n/2) t (paper f))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy

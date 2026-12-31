module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsAxes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysTransport

/-!
# Resolvent filters at time-dependent thresholds

For the leakage argument of ADS (ysetup) in particular, we want a *transported*
filter. Here are specifications for building such a filter from a row metric
(which will be chosen from transport). The complementary low-pass is constructed
from the resolvent by iterating a polynomial flat at both endpoints.
The number of iterations is any sufficiently slowly infinite number. This
flexibility is intended to let users prove further estimates — such as a
positive commutator estimate — uniformly for standard iteration counts,
then overspill.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Years RM Micro

namespace Res

variable {ι I : Type}

/-- Quadratic expression in generators. -/
def quad [Fintype ι] (J : ι → COp I I) (G : ι → ι → COp I I) : COp I I :=
  ∑ i, ∑ j, J i ⊚ G i j ⊚ J j

/-- Low-pass iteration polynomial. -/
def step (X : COp I I) : COp I I :=
  let Y := 1 - X ⊚ X ⊚ X
  1 - Y ⊚ Y ⊚ Y

def high (n : ℕ) (X : COp I I) : COp I I := 1 - step^[n] X

/-- Wave generators at sliding thresholds. -/
def J [Request] [Design] [Moment] [Tempo] [Horizon]
    (s : SeasonSlot) (a : Slide) (i : RayRow) : COp WaveIx WaveIx :=
  momOp (RayRow.v (axle s a) (wheel s a) i)

variable [Request] [Design] [Scene] [Fintype ι]

/-- Good metric: smooth and local enough, Hermitian and coercive. -/
structure Good (G : Hy (ι → ι → COp I I)) : Prop where
  smooth (i j : ι) : Smooth faint 1 0 (G i j)
  deep (i j : ι) : Deep (G i j)
  adj (i j : ι) : Ev ((G i j)† = G j i)
  positive : ∃ r : Hy ℝ, r ≐[faint] 1 ∧ Ev (0 < r) ∧
    Ev (∀ x : ι → CField I, (∀ i, Fits 1 (x i)) →
      r * ∑ i, wnorm 1 (x i) ^ 2 ≤ ∑ i, ∑ j, (pair (x i) (G i j (x j))).re)

/-- Resolvent bounds. -/
structure Spec (J : Hy (ι → COp I I)) (G : Hy (ι → ι → COp I I))
    (cost : Hy ℝ) (R : Hy (COp I I)) : Prop where
  adj : Ev (R† = R)
  inverse : Ev ((1 + quad J G) ⊚ R = 1)
  ob (k : ℕ) : OMB faint (full k) (full k) R 1
  obJR (i : ι) (k : ℕ) : OMB faint (full k) (full k) (J i ⊚ R) 1
  obJRJ (i j : ι) : OMB faint 1 1 (J i ⊚ R ⊚ J j) 1
  comm (i : ι) : OMB faint 1 1 (J i ⊚ R - R ⊚ J i) cost

variable [Pace] [Span]

/-- Filtering properties in the wave case (time-dependent thresholds). -/
structure Filtered (s : SeasonSlot) (a : Slide) (Q : Hy (COp WaveIx WaveIx)) : Prop where
  adj : Ev (Q† = Q)
  qpos {x : Hy Wave} (hx : Ev (Fits 1 x)) :
    Ev (wnorm 1 (Q x) ^ 2 ≤ (pair x (Q x)).re)
  ob (k : ℕ) : OMB faint (full k) (full k) Q 1
  deep : Deep Q
  comm_S : Ev (senseOp ⊚ Q = Q ⊚ senseOp)
  smooths {i : HPane} {x : Hy Wave}
    (hx : Full x) (hb : OBall coarse 1 x 1) (ha : Around x i) :
    Fine s a i (x - Q x)
  kills {i : HPane} {x : Hy Wave} {a' : Slide}
    (h : a' < a) (hx : Fine s a' i x) (ha : Around x i) :
    Moot (Q x)

end Res

open Res Filter

class ResolverAPI [Request] [Design] [Scene] [Pace] : Prop where
  run [Span] [GoodSpan] (s : SeasonSlot) (a : Slide)
    {G : Hy (RayRow → RayRow → COp WaveIx WaveIx)}
    (good : Good G)
    (comm_S : ∀ i j : RayRow, Ev (senseOp ⊚ G i j = G i j ⊚ senseOp)) :
    ∃ R : Hy (COp WaveIx WaveIx), Spec (J s a) G toll R ∧
      ∃ b : Hy ℕ, Near atTop b ∧ ∀ n : Hy ℕ, Near atTop n → Ev (n ≤ b) →
        Filtered s a (high n R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

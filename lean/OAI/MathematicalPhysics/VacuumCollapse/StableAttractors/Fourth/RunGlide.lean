module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RunChart

-- internal

/-!
# Short legs as coarse glides

The metric of the coarse ray scene is not literally the host metric; here
we transfer the description of endpoints to the coarse scene. The tolerance
`fuzz` is much larger than both the host discrepancy and the seam grid scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

public section
noncomputable section

open Scan Run
open Ep (K)

variable [Epoch] {R : Region} {k : Shape}

/-- Phase pose at x in the seam wave. -/
@[expose] def Run.Atom.pose [Cur] (a : Atom R k) (x : X 4) : Node :=
  Node.mk x (a.M • X.tail (WKB.cov a.φ x))

namespace Clock.Good

variable {c : Clock} (h : c.Good R) {ε : ℋ ℝ}
include h

/-- If q is nearly the result of flowing p by the host for a short time,
its movement from p is allowed as a glide. -/
theorem glide {p q : ℋ Node} (hs : Ev (R.safeAt (0.4*c.δ) p.pt))
    (hp : Ev p.ok) (hq : Ev q.ok)
    (ht : Ev (|q.t - p.t| ≤ 100*c.d))
    (hg : K.Bd (-(0.02 * Ep.a * Ep.dr))
      ((flow (ER.tensor R.host) q.t p).gap q))
    (he : Ev (fuzz ≤ ε)) (hf : Ev (-ε ≤ q.t - p.t)) :
    Ev (Glide R.scene ε p q) := /-impl-/
  Run.glide h hs hp hq ht (by rw [Run.Aligned, Run.slope, ← mul_assoc]; exact hg) he hf

variable {a : ℋ (Atom R k)} (ha : Ev (R.safeAt (0.5*c.δ) a.pt)) (hp : Ev (0 < a.M))
    {x : ℋ (X 4)} (hx : Ev (x ∈ (a.lot c.d).tube))
include ha hp hx

theorem tube_glide (he : Ev (fuzz ≤ ε)) (hf : Ev (-ε ≤ x 0 - a.s)) :
    Ev (Glide R.scene ε a.node (a.pose x)) := /-impl-/
  (Run.both h ha hp hx he).1 hf

theorem tube_glide_back (he : Ev (fuzz ≤ ε)) (hf : Ev (-ε ≤ a.s - x 0)) :
    Ev (Glide R.scene ε (a.pose x) a.node) := /-impl-/
  (Run.both h ha hp hx he).2 hf

end Clock.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

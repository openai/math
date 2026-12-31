module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq

/-!
# Long march certificate

The ring test in Hm3 (cf. [V] M6) moves through many periods of
the actual linearized equation. We need its solution to be of
polynomial cost even after logarithmically many steps. To bootstrap,
we use a low energy estimate.

Here we request a model for this long slab, matching on the necessary
part of a cap. This is the application of the nonfocus phase parametrix
with isolated packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set WJ EAlg Ultra

/-- Outflow domain with a dip moving through the scales. -/
def Theater.band {e : Cal.Env} (N : Theater e) (p : Hy ℝ) : Hy (Set (V 4)) :=
  N.rim.moving N.view (-1) 0 (N.rim.lo - 2) .ring p

class LongAPI [Booking] : Prop where
  march {e} {N : Theater e} (h : booked N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b p : Hy ℝ,
      Ev (a < b) → b - a ≲ Real.log N.ω.K →
      Ev (0 < p) → Ev (p * Real.exp (N.R.r.κ * b) ≤ δ) →
      ∃ M : Hy (Phase.Coeff SymIx), Phase.Low N.ω M a b ∧
        Ev (∀ x : V 4, x 0 ∈ Icc a b → x ∈ N.cap → x ∉ N.band p →
          M x = (N.τ.scene.lc N.τ.u).uncurry x) ∧
        Ev (∀ x : V 4, x 0 ∈ Icc a b → x ∈ closure N.cap →
          PDE.PastStep (fun y => (M y).a⁻¹) (closure N.cap) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual

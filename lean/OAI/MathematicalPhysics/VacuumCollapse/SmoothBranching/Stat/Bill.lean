module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketDefs

/-!
# Bundle and bill

We often track a dyadic family of spacetime packets, possibly including a
bottom piece (low frequencies, not separated from zero by a power). A
`Bundle` packages the effective bandwidth, and a `Bill` additionally keeps
track of an absolute slice cost. These groupings serve the calculus in the
statistical wave construction on a torus or a cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Micro

variable [Freq] {n : ℕ}

/-- For `Scale p`. With `tight`, effective spectrum at
`1 + ‖ξ‖ ≐ₛ p`, possibly the bottom scale. Without `tight`,
just an upper bound. -/
structure Bundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tight : Prop) (p : Hy ℝ) (f : Hy (V n → E)) : Prop where
  low : Low p f
  packet : tight → High p → Packet p f

/-- A packet family and its absolute slice cost. We include scale
and moderate cost-envelope hypotheses so as not to repeat them in
many estimates and uses of estimates. -/
structure Tariff.Bill {I : Hy Type} {ι : Type} [Fintype ι]
    (t : Tariff subpow I) (tight : Prop) (p : Hy ℝ)
    (f : Family (I → V (n + 1) → ι → ℂ)) (A : Hy ℝ) : Prop where
  scale : Scale p
  tame : Tame A
  bundle (i : Family I) : Bundle tight p (f i)
  cost : t.SliceCost f A

/-! ### Plain deterministic slice sizes -/

/-- Slice `L²` size for regular fields, tested by projection. -/
def Slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (f : Hy (V (n + 1) → E)) (A : Hy ℝ) : Prop :=
  ∀ (L : E →L[ℝ] ℂ) (s : Hy ℝ), OBall b 1 (analyze (fun x => L (f (tx s x)))) A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

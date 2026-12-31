module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationSetup

/-!
# Pulse station response

The short-scale parametrix at the center with the stationary
inner problem matched on. The operator being inverted to leading
order is the *bare* one (without control terms). The response gets
the required error on a short region and has matching data for
joining to the rest of the parametrix on its outskirts, where the
solution is given to leading order by incoming and outgoing TT
radiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wave ZoomCalc Wave.Lab

variable [Request] [Design] [Block] [Loom] [Tidy] [Solo]

structure Spinup (R : Radio) (T T' : BandSpec) (v : ℝ) (D : K)
    (b : Kin.Burden) (J B : Tail) (h : Kin.Burden) : Prop where
  boxed : Boxed R.stage T' h
  fits : R.Fits h
  weak : Weak (v - 5 * life) h
  error : SizeOn T (v + s 442) (R.bare h - b) {x | x ∈ shell gate 1 ∧ T.sx x ≤ 2 * D}
  matching (θ t) (ht : |t - R.stage.G.vertex| ≤ 2) (r) (hr : r ∈ Set.Icc D (2 * D)) (n : KS2) :
    let τ := T.N * (t - R.stage.G.vertex)
    Price (v + s 442)
      ((r / T.N) • h.1 θ (ktx t ((r / T.N / 2) • n.1)) -
        (4 : K) • shore (B (τ + r) n + (J - B) (τ - r) n))

/-- Station solver for qpre. `b` is one high packet from the center;
`J` determined by the source; `B` is a free incoming tail. -/
class Turbo : Prop where
  spin {R : Radio} {T T' : BandSpec} {v d : ℝ} {b : Kin.Burden} {f : Slip (KMat 4 4)} :
    R.OK → T.OK → T.lower = true →
    Boxed R.stage T b → Size T v b → R.Compat T (v + s 444) b →
    Close R.stage T .center f →
    (∀ θ, Set.EqOn (b.1 θ) (pit R.stage T .center f θ) (sea R.stage.w T.r)) →
    T'.OK → T' = T.widen T'.j T'.β → T.j < T'.j → T.β < d → d < T'.β →
    ∃ J, Ringing R.P.p T (v - s 438) J ∧
      ∀ B, Ringing R.P.p T (v - s 441) B → ∃ h, Spinup R T T' v (mon (-d)) b J B h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

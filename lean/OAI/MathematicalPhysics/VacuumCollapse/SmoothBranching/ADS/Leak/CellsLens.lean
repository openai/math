module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsMeter

/-!
# Resolvent filter: fixed scale

Used to define the score and to recover the through-frequency estimates
on the elliptic components. `lens` is a **high** pass. Its range
need not be a subspace on which it acts as the identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years Ultra RM Micro

/-- Highpass for a pair of bandwidths.
Acts on the conormal lane. No dependence on duration. -/
class Lens [Request] [Design] [Scene] where
  lens [UIdx] {I : Type} [Fintype I] (l p : ℝ) : COp I I

export Lens (lens)

variable [Request] [Design] [Scene] [Lens]

/-- Both axes large (polynomial and not subpower). -/
structure LargeAxes (l p : Hy ℝ) : Prop extends Axes l p where
  l_big : 1 ≺[faint] l
  p_big : 1 ≺[faint] p

omit [Lens] in
theorem LargeAxes.congr {l p l' p' : Hy ℝ} (h : LargeAxes l p)
    (hl : l ≐[faint] l') (hp : p ≐[faint] p') : LargeAxes l' p' :=
  ⟨h.toAxes.congr hl hp, fun c => h.l_big (hl.1.trans c), fun c => h.p_big (hp.1.trans c)⟩

/-- Fixed-scale filtering contract. -/
class LensAPI : Prop where
  mbd {I : Type} [Fintype I] :
    Ev (∀ l p : ℝ, MBd 1 1 (lens (I := I) l p) 1)

  adj {I : Type} [Fintype I] :
    Ev (∀ l p : ℝ, (lens (I := I) l p)† = lens l p)

  deep {I : Type} [Fintype I] {l p : Hy ℝ} (ha : LargeAxes l p) :
    Deep (lens (I := I) l p)

  smooths {I : Type} [Fintype I] {l p : Hy ℝ} (ha : LargeAxes l p)
      {x : Hy (CField I)} (hx : OBall coarse 1 x 1) :
    Bw l p (x - lens l p x)

  kills {I : Type} [Fintype I] {l p : Hy ℝ} (ha : LargeAxes l p)
      {x : Hy (CField I)} {l₀ p₀ : Hy ℝ} (hx : Bw l₀ p₀ x)
      (hl : l₀ ≺[faint] l) (hp : p₀ ≺[faint] p) :
    Moot (lens l p x)

variable [Pace] [Meter]

/-- To improve the score, it suffices to get weak filtered estimates
at the boot widths up to bounded factors. -/
class TopMeter : Prop where
  top [Span] [GoodSpan] (x : Hy RunField) :
    ∃ (i : HPane) (l p : Hy ℝ), l ≐ bootL (mark i) ∧ p ≐ bootP (mark i) ∧
      Ev (0 ≤ score x ∧ score x ≤ W (mark i) * weakSize (lens l p (Wide i x)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

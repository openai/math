module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs

/-!
# Jacobi readings

On a null affine geodesic with finite forward parameter end `L`, `g.j M p L s` is the
log slope for the scaled screen Jacobi transfer at remaining parameter `s`, with data
set at `p`. See `Lor.jacNorm`. For (0<s<1), larger `j` means smaller final size.

Proposition "The maximal Jacobi exponent" is expressed with
`Obs.Jacobi`; it also covers the Jacobi-reading part of the two observations prescription
and randomness theorems below that proposition. We specify the reading estimate on **any**
geodesic sharing the future tail of the distinguished null geodesic (thus in particular on
it itself with any fixed starting point). The upper bound on limits on the other geodesics
holds with a strict gap and even applies if the finite end is not maximal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology

variable {N : Mfd 4}

namespace Lor

variable (g : Lor N) (M : Set N)

/-- Nonzero future null geodesic defined from phase point `p` for times `[0,L)`.
To test only future-incomplete geodesics, add `¬ g.Lives M p L`. -/
structure FinalNull (p : Tangent N) (L : ℝ) : Prop where
  causal : g.IsCausal p
  null : g.normSq p = 0
  ne : p.vec ≠ 0
  pos : 0 < L
  lives (t) : t ∈ Ico 0 L → g.Lives M p t

/-- Eventually the same geodesic, up to orientation-preserving affine
reparametrization; the target geodesic `γ` uses parameter end zero. -/
def SameTail (p : Tangent N) (L : ℝ) (γ : ℝ → Tangent N) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
    g.flow M p (L - s) = c • γ (-(c * s))

/-- The finite Jacobi reading. Use at `0 < s < 1` and within the geodesic domain. -/
def j (p : Tangent N) (L s : ℝ) : ℝ :=
  Real.log (g.jacNorm (g.flow M p) 0 (L - s) s) / Real.log s

end Lor

namespace Obs

/-- Jacobi conclusion on spacetime region `M`, with maximizing null geodesic `γ`
(affine parameter ending at zero). -/
structure Jacobi (f : Firmware) (scr : Script) (g : Lor N) (M : Set N)
    (a : ℝ) (γ : ℝ → Tangent N) : Prop where
  neg : a < 0
  max_pos : 0 < f.J scr
  ray (t) (ht : t ∈ Ioo a 0) :
    g.FinalNull M (γ t) (-t) ∧ ¬g.Lives M (γ t) (-t) ∧ g.SameTail M (γ t) (-t) γ
  red (p L) : g.FinalNull M p L → g.SameTail M p L γ → JReading f scr (g.j M p L)
  others : ∃ b < f.J scr, ∀ p L, g.FinalNull M p L → ¬g.SameTail M p L γ →
    ∃ j ≤ b, Tendsto (g.j M p L) (𝓝[>] 0) (𝓝 j)

end Obs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

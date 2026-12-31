module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Parameters in microlocal pairing with rays

Interface for the direct kernels (Hi, cf. V.I4).
To express suitable boundedness in a parameter family of distributions,
`Param`, we ask for uniformly bounded jets of test pairings.
Wavefront criteria apply to the individual parameter sections (possibly
varying parameters); we do **not** need criteria on the product with parameter
space.

Also `Operations`, additional tools for beats (Hj, cf. V.J3–4).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

open Ultra

section

variable {E F G Y X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace E]

/-- Locally bounded distribution family with parameters, tested on halos. -/
def Param (u : Hy (Y → Sq (E → F))) (y : Y) (e : E) : Prop :=
  ∀ᶠ p in 𝓝 (y,e), ∀ z : Hy Y, Near (𝓝 p.1) z →
    HWeak (u z) p.2 ∧ ∀ a : Hy (E → F →L[ℝ] ℝ), HaloTest a p.2 →
      AllJetAt .base 1 (fun y => pair (u y) a) z

/-- All parameter sections clean locally, on an open set of covectors. -/
def ParamClean (u : Hy (Y → Sq (E → F))) (y : Y) (e : E) (ξ : E →L[ℝ] ℝ) : Prop :=
  ∀ᶠ p in 𝓝 (y,e,ξ), ∀ z : Hy Y, Near (𝓝 p.1) z → PClean (u z) p.2.1 p.2.2

/-- Result of integration along a ray. -/
def line (s : Set ℝ) (u : Sq (E → F)) (r : ℝ → E) (w : ℝ → F →L[ℝ] G) : G :=
  sqlim (∫ t in s, w t (u (r t)))

/-- A ray on which `line` will make sense. -/
structure Shoots (s : Set ℝ) (u : Sq (E → F)) (r : ℝ → E) : Prop where
  compact : IsCompact s
  sm : ∀ t ∈ s, Sm r t
  weak : ∀ t ∈ s, Weak u (r t)
  rf : ∀ t ∈ s, ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 →
    (ξ (deriv r t) = 0 ∨ t ∈ frontier s) → RF u (r t) ξ

/-- Ray family suitable for joint estimates on line integrals by `u y`.
The ray depends on an independent variable x. When a parameter should vary
both, one can introduce independent variation first, then restrict to the diagonal.
-/
structure Beam (s : Set ℝ) (u : Hy (Y → Sq (E → F))) (r : X → ℝ → E)
    (y : Y) (x : X) : Prop where
  sm : ∀ t ∈ s, Sm (Function.uncurry r) (x,t)
  loc : ∃ U ∈ 𝓝 (y,x), Ev (∀ p ∈ U, Shoots s (u p.1) (r p.2))
  param : ∀ t ∈ s, Param u y (r x t)
  clean : ∀ t ∈ s, ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 →
    (ξ (deriv (r x) t) = 0 ∨ t ∈ frontier s) → ParamClean u y (r x t) ξ

variable {u : Hy (Y → Sq (E → F))} {y : Y} {e : E} {ξ : E →L[ℝ] ℝ}

theorem Param.hweak (h : Param u y e) {z : Hy Y} (g : Near (𝓝 y) z) :
    HWeak (u z) e := (h.self_of_nhds z g).1

theorem Param.jet (h : Param u y e) {z : Hy Y} (g : Near (𝓝 y) z)
    {a : Hy (E → F →L[ℝ] ℝ)} (ha : HaloTest a e) :
    AllJetAt .base 1 (fun y => pair (u y) a) z := (h.self_of_nhds z g).2 a ha

theorem Param.eventually (h : Param u y e) : ∀ᶠ p in 𝓝 (y,e), Param u p.1 p.2 :=
  h.eventually_nhds

omit [NormedSpace ℝ Y] in
theorem ParamClean.pclean (h : ParamClean u y e ξ) {z : Hy Y} (g : Near (𝓝 y) z) :
    PClean (u z) e ξ :=
  h.self_of_nhds z g

omit [NormedSpace ℝ Y] in
theorem ParamClean.eventually (h : ParamClean u y e ξ) :
    ∀ᶠ p in 𝓝 (y,e,ξ), ParamClean u p.1 p.2.1 p.2.2 :=
  h.eventually_nhds

end

class Parameters : Prop where
  line_conv : ∀ₘ E, ∀ₙ F, ∀ₙ G,
    ∀ {s} {u : Sq (E → F)} {r} {w : ℝ → F →L[ℝ] G},
    Shoots s u r → (∀ t ∈ s, Sm w t) →
    Conv (∫ t in s, w t (u (r t))) (line s u r w)

  line_same : ∀ₘ E, ∀ₙ F, ∀ₙ G,
    ∀ {s} {u v : Sq (E → F)} {r} {w : ℝ → F →L[ℝ] G},
    Shoots s u r → Shoots s v r → (∀ t ∈ s, Sm w t) →
    (∀ t ∈ s, u =ᵈ[r t] v) →
    line s u r w = line s v r w

  line_tends : ∀ₙ X, ∀ₘ E, ∀ₙ F, ∀ₙ G,
    ∀ {s} {u : Sq (E → F)} {r : X → ℝ → E} {x} {w : X → ℝ → F →L[ℝ] G},
    Shoots s u (r x) →
    (∀ t ∈ s, Sm (Function.uncurry r) (x,t)) →
    (∀ t ∈ s, Sm (Function.uncurry w) (x,t)) →
    TendsCAt ∞ tail (fun i p => ∫ t in s, w p t (@u i (r p t)))
      (fun p => line s u (r p) (w p)) x

  line_jet : ∀ₙ Y, ∀ₙ X, ∀ₘ E, ∀ₙ F, ∀ₙ G,
    ∀ {s} {u : Hy (Y → Sq (E → F))} {r : X → ℝ → E} {y x}
      {w : X → ℝ → F →L[ℝ] G},
    Beam s u r y x → (∀ t ∈ s, Sm (Function.uncurry w) (x,t)) →
    ∀ q : Hy (Y × X), Near (𝓝 (y,x)) q →
      AllJetAt .base 1 (fun p : Y × X => line s (u p.1) (r p.2) (w p.2)) q

  line_sm : ∀ₙ Y, ∀ₙ X, ∀ₘ E, ∀ₙ F, ∀ₙ G,
    ∀ {s} {u : Y → Sq (E → F)} {r : X → ℝ → E} {y x}
      {w : X → ℝ → F →L[ℝ] G},
    Beam s u r y x → (∀ t ∈ s, Sm (Function.uncurry w) (x,t)) →
    Sm (fun p : Y × X => line s (u p.1) (r p.2) (w p.2)) (y,x)

namespace Shoots
export Parameters (line_conv line_same line_tends)
end Shoots

namespace Beam
export Parameters (line_jet line_sm)
end Beam

/-! ## For beat interactions -/

open Stab.Laser

class Operations : Prop where
  /-- Differentiate a pairing in the slice variable. -/
  hasDerivAt_pair_slice : ∀ₘ E, ∀ₙ F, ∀ₙ G,
    ∀ {u : Sq (E × ℝ → F)} {a : E → F →L[ℝ] G} {t s},
    Test a s → (∀ x ∈ s, Transverse u (fun y => (y,t)) x) →
    HasDerivAt (fun t => pair (fun y => u (y,t)) a)
      (pair (fun y => fderiv ℝ u (y,t) (0,1)) a) t

  /-- Fourier δ: vanishing against the level measure implies vanishing restriction. -/
  fourier_delta : ∀ₘ E, ∀ₘ D,
    ∀ {u : Sq (E → ℂ)} {ψ : E → ℝ} {f : D → E} {x s},
    Sm f x → Sm ψ (f x) → (∀ᶠ y in 𝓝 x, ψ (f y) = 0) →
    (∀ v, fderiv ℝ ψ (f x) v = 0 → ∃ w, fderiv ℝ f x w = v) →
    RF u (f x) (fderiv ℝ ψ (f x)) →
    s ∈ 𝓝 (f x) →
    (∀ a : E → ℂ, Test a s →
      ∫ t, pair u (fun y => ContinuousLinearMap.mul ℝ ℂ (wave t (ψ y) * a y)) = 0) →
    u ∘ f =ᵈ[x] 0

  /-- Nonlinear oscillatory testing. -/
  pair_wave_rapid : ∀ₘ E, ∀ₙ F,
    ∀ {u : Hy (Sq (E → F))} {ψ : Hy (E → ℝ)} {ψ₀ : E → ℝ}
      {a : Hy (E → F →L[ℝ] ℂ)} {s},
    BTest a s →
    (∀ x ∈ s, CNear ψ ψ₀ x) →
    (∀ x ∈ s, PClean u x (fderiv ℝ ψ₀ x)) →
    ∀ σ : Scale, ‖pair u (fun y => wave σ.K (ψ y) • a y)‖ ≺[σ.poly] 1

  /-- Propagate distributional bounds along transport. -/
  db_transport : ∀ₘ E, ∀ₙ F,
    ∀ {u : Hy (Sq (E → F))} {V : Hy (E → E)} {C : Hy (E → F →L[ℝ] F)} {x : ℝ → E}
      {V₀ C₀ b} {r : Hy ℝ} {s : Set ℝ} {t t'},
    DCountable b → IsPreconnected s → t ∈ s → t' ∈ s →
    (∀ q ∈ s, CNear V V₀ (x q)) →
    (∀ q ∈ s, CNear C C₀ (x q)) →
    (∀ q ∈ s, HasDerivAt x (V₀ (x q)) q) →
    (∀ q ∈ s, HWeak u (x q)) →
    (∀ q ∈ s, DB b (fun y => fderiv ℝ u y (V y) + C y (u y)) (x q) r) →
    DB b u (x t) r →
    DB b u (x t') r

export Operations (hasDerivAt_pair_slice fourier_delta pair_wave_rapid db_transport)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

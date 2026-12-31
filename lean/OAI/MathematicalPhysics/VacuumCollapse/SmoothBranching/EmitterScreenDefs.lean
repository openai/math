module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# Jacobi transfer norm

This is the screen measurement in the maximal Jacobi exponent proposition (see Ih2–3).
Instead of choosing parallel orthonormal frames, we measure the norm of the Cauchy
data `(J,DJ)` directly using the spacetime metric. We solve the spacetime Jacobi
equation with **normal** data (both vectors orthogonal to the null velocity).
Forgetting multiples of the velocity gives screen Jacobi propagation: the curvature
operator `J ↦ R(v,J)v` acts on the orthogonal space and kills the velocity; the velocity
is parallel. Thus projecting the equation gives the screen equation. Every screen
initial datum has normal representatives, differences of representatives give
longitudinal solutions `((a+t b)v,b v)`, and longitudinal terms do not affect
measurement. Our `Lor.jacNorm` uses all representatives in its operator-norm definition.
It measures exactly the Euclidean operator norm: see also the formula in `Screen.API`
using a ball of coefficients in an initial orthonormal frame.

We take derivatives w.r.t. increasing affine parameter. If remaining affine time
is used instead, flipping the signs in derivative slots doesn't affect the norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Screen

/-- Normal Jacobi data for velocity `v`. -/
def Normal (g : Mat 4 4) (v : V 4) (w : V 4 × V 4) : Prop :=
  bil g v w.1 = 0 ∧ bil g v w.2 = 0

/-- Euclidean size of normal data `(J,K)` with `K` scaled by `s`. -/
def size (g : Mat 4 4) (s : ℝ) (w : V 4 × V 4) : ℝ :=
  Real.sqrt (bil g w.1 w.1 + s ^ 2 * bil g w.2 w.2)

end Screen

namespace Lor
open Screen

variable {M : Mfd 4}

/-- Setting of the Jacobi transfer norm: a null geodesic in a regular region.
Orientation doesn't matter here. -/
structure ScreenPath (g : Lor M) (γ : ℝ → Tangent M) (I : Set ℝ) : Prop where
  ord : I.OrdConnected
  geo : g.GeoOn γ I
  regular : ∃ U, g.Regular 2 U ∧ ∀ t ∈ I, (γ t).base ∈ U
  null : ∀ t ∈ I, g.normSq (γ t) = 0
  ne : ∀ t ∈ I, (γ t).vec ≠ 0

/-- Jacobi field together with its covariant derivative along a geodesic.
All components in preferred frames. -/
def IsJacPair (g : Lor M) (γ : ℝ → Tangent M) (I : Set ℝ)
    (w : ℝ → V 4 × V 4) : Prop :=
  ∀ t ∈ I,
    M.HasCovWithinAt g.mat (fun r => (γ r).base) (fun r => (w r).1)
      (γ t).vec (w t).2 I t ∧
    M.HasCovWithinAt g.mat (fun r => (γ r).base) (fun r => (w r).2)
      (γ t).vec (M.riemannOp g.mat (γ t).base (γ t).vec (γ t).vec (w t).1) I t

/-- Norm of scaled screen Jacobi transfer: from parameter `a` to parameter `b`,
with final derivative slot scaled by `s`. -/
def jacNorm (g : Lor M) (γ : ℝ → Tangent M) (a b s : ℝ) : ℝ :=
  sSup {z | ∃ w,
    g.IsJacPair γ (uIcc a b) w ∧
    Screen.Normal (g.mat (γ a).base) (γ a).vec (w a) ∧
    size (g.mat (γ a).base) 1 (w a) ≤ 1 ∧
    size (g.mat (γ b).base) s (w b) = z}

variable {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ} {a b : ℝ}

lemma ScreenPath.mono (h : g.ScreenPath γ I) {J : Set ℝ}
    (hJ : J.OrdConnected) (hji : J ⊆ I) : g.ScreenPath γ J := by
  obtain ⟨U, hU, hm⟩ := h.regular
  exact ⟨hJ, h.geo.mono hji, ⟨U, hU, fun t ht => hm t (hji ht)⟩,
    fun t ht => h.null t (hji ht), fun t ht => h.ne t (hji ht)⟩

lemma ScreenPath.uIcc (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I) :
    g.ScreenPath γ (uIcc a b) :=
  h.mono ordConnected_uIcc (h.ord.uIcc_subset ha hb)

lemma IsJacPair.mono {w : ℝ → V 4 × V 4} (h : g.IsJacPair γ I w)
    {J : Set ℝ} (hji : J ⊆ I) : g.IsJacPair γ J w :=
  fun t ht => ⟨(h t (hji ht)).1.mono hji, (h t (hji ht)).2.mono hji⟩

end Lor

namespace Coord

/-- Vanishing screen tidal curvature (quadratic form). -/
def FlatTide (g : V 4 → Mat 4 4) (x v : V 4) : Prop :=
  ∀ w, bil (g x) v w = 0 → riemannApply g x v w v w = 0

end Coord

namespace Screen

/-- Orthonormal screen basis (representatives). -/
def ONB (g : Mat 4 4) (v : V 4) (e : Fin 2 → V 4) : Prop :=
  (∀ i, bil g v (e i) = 0) ∧ (∀ i j, bil g (e i) (e j) = if i = j then 1 else 0)

/-- Unit ball of initial data in orthonormal screen coordinates. -/
def coeffBall : Set (Bool → V 2) :=
  {x | ∑ b, x b ⬝ᵥ x b ≤ 1}

/-- Combine columns (false: initial position, true: initial derivative). -/
def combine (w : Bool → Fin 2 → V 4 × V 4) (x : Bool → V 2) : V 4 × V 4 :=
  ∑ b, ∑ i, x b i • w b i

/-- Jacobi transfer API. -/
class API : Prop where
  jacNorm_congr {M : Mfd 4} (g : Lor M) {γ γ' : ℝ → Tangent M} {a b s : ℝ}
      (he : EqOn γ γ' (uIcc a b)) :
      g.jacNorm γ a b s = g.jacNorm γ' a b s

  jacNorm_shift {M : Mfd 4} (g : Lor M) (γ : ℝ → Tangent M) (a b s c : ℝ) :
      g.jacNorm (fun t => γ (c + t)) a b s = g.jacNorm γ (c + a) (c + b) s

  jacNorm_pos {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ} {a b : ℝ}
      (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
      0 < g.jacNorm γ a b s

  jacNorm_mul {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ} {a b c : ℝ}
      (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (s : ℝ) :
      g.jacNorm γ a c s ≤ g.jacNorm γ a b 1 * g.jacNorm γ b c s

  continuousOn_jacNorm {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ} {a : ℝ}
      (h : g.ScreenPath γ I) (ha : a ∈ I) :
      ContinuousOn (fun p => g.jacNorm γ a p.1 p.2) (I ×ˢ univ)

  jacNorm_homothety {M : Mfd 4} {g g' : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ}
      {a b s c : ℝ} (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I) (hc : 0 < c)
      (he : ∀ t ∈ I, g'.mat =ᶠ[𝓝 (γ t).base] fun x => c • g.mat x) :
      g'.jacNorm γ a b s = g.jacNorm γ a b s

  jacNorm_map {M N : Mfd 4} {g : Lor M} {g' : Lor N} {U : Set M} {U' : Set N}
      {f : M → N} (hf : g.LocalIso g' 2 U U' f)
      (hg : g.Regular 2 U) (hg' : g'.Regular 2 U')
      {γ : ℝ → Tangent M} {I : Set ℝ} {a b : ℝ}
      (h : g.ScreenPath γ I) (hm : ∀ t ∈ I, (γ t).base ∈ U)
      (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
      g'.jacNorm (fun t => tangentMap M N f (γ t)) a b s = g.jacNorm γ a b s

  smul {g : V 4 → Mat 4 4} {x v : V 4} (h : Coord.FlatTide g x v) (r : ℝ) :
      Coord.FlatTide g x (r • v)

  jacNorm_flatTide {g : Lor (flat 4)} {γ : ℝ → Tangent (flat 4)} {I : Set ℝ}
      {a b : ℝ} (h : g.ScreenPath γ I)
      (ht : ∀ t ∈ I, Coord.FlatTide g.mat (γ t).base (γ t).vec)
      (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
      1 ≤ g.jacNorm γ a b s ∧ g.jacNorm γ a b s ≤ 2 * (1 + |b - a| + |s|)

  exists_jacPair {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ} {a : ℝ}
      (h : g.ScreenPath γ I) (ha : a ∈ I) (w₀ : V 4 × V 4) :
      ∃ w, g.IsJacPair γ I w ∧ w a = w₀

  exists_ONB {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ} {a : ℝ}
      (h : g.ScreenPath γ I) (ha : a ∈ I) :
      ∃ e, ONB (g.mat (γ a).base) (γ a).vec e

  isCompact_coeffBall : IsCompact coeffBall

  jacNorm_isGreatest {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ}
      {a b : ℝ} {e : Fin 2 → V 4} {w : ℝ → Bool → Fin 2 → V 4 × V 4}
      (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I)
      (he : ONB (g.mat (γ a).base) (γ a).vec e)
      (hw : ∀ d i, g.IsJacPair γ I (fun t => w t d i))
      (hi : ∀ d i, w a d i = if d = false then (e i, 0) else (0, e i))
      (s : ℝ) :
      IsGreatest
        ((fun x => size (g.mat (γ b).base) s (combine (w b) x)) '' coeffBall)
        (g.jacNorm γ a b s)

  isJacPair_flat_iff {g : Lor (flat 4)} {γ : ℝ → Tangent (flat 4)} {I : Set ℝ}
      {w : ℝ → V 4 × V 4} (h : g.GeoOn γ I) :
      g.IsJacPair γ I w ↔ ∀ t ∈ I, HasDerivWithinAt w
        ((w t).2 - Coord.christApply g.mat (γ t).base (γ t).vec (w t).1,
          Coord.riemannOp g.mat (γ t).base (γ t).vec (γ t).vec (w t).1 -
            Coord.christApply g.mat (γ t).base (γ t).vec (w t).2) I t

export API (isCompact_coeffBall)
end Screen

namespace Coord.FlatTide
export Screen.API (smul)
end Coord.FlatTide

namespace Lor
export Screen.API (jacNorm_congr jacNorm_shift)
namespace ScreenPath
export Screen.API (jacNorm_pos jacNorm_mul continuousOn_jacNorm jacNorm_homothety
  jacNorm_flatTide exists_jacPair exists_ONB jacNorm_isGreatest)
end ScreenPath

namespace LocalIso
export Screen.API (jacNorm_map)
end LocalIso

namespace GeoOn
export Screen.API (isJacPair_flat_iff)
end GeoOn

end Lor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

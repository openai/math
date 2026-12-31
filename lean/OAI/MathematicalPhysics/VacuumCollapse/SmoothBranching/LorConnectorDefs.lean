module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Covariant differentiation along curves

We work with (not necessarily positive definite) metrics on a finite-dimensional
manifold `M`. See `Man.Base`, `Man.Tangent` for conventions. Tangent vectors
are represented in preferred charts. A vector field `v` along a curve `c` (both
defined on ℝ but possibly intended for use only on an interval) is thus just a
function to vectors. Even intrinsically smooth fields can be discontinuous as such
functions; use `t ↦ ⟨c t, v t⟩` with the topology of `Tangent M`.

* `M.HasCovWithinAt g c v u w s t`: at `t` within `s`, base velocity `c' = u`
  and covariant derivative `Dv = w`.
* `M.connect g` and `M.liftConn g`: split velocity in the tangent bundle into
  base velocity + covariant derivative, and reassemble.
* `M.ParallelOn g c v s`: parallel field.
* `M.covAlong g c v`, `M.accel g c`: covariant derivative, acceleration
  (for open domains).

Definitions operate even on low-regularity manifolds and don't assume metric
nondegeneracy or smoothness. We prove geometric properties where the metric has
the appropriate regularity. `ConnectAPI` covers basic derivatives, `ParallelAPI`
global transport along curves, `VariationAPI` two-variable calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace Mfd

variable {n : ℕ} (M : Mfd n) (g : M → Mat n n)

/-- Christoffel term in the preferred chart. Not tensorial. -/
def pchrist (x : M) (u v : V n) : V n :=
  Coord.christApply (M.inChart g (M.chart x)) (M.chart x x) u v

/-- At tangent vector `p`, the vertical part of tangent-bundle velocity `a`.
(The horizontal part is `((vprod n n).symm a).1`.) -/
def connect (p : Tangent M) (a : V (n + n)) : V n :=
  ((vprod n n).symm a).2 + M.pchrist g p.base ((vprod n n).symm a).1 p.vec

/-- Lift the pair (horizontal, vertical) to a tangent-bundle velocity. -/
def liftConn (p : Tangent M) (u w : V n) : V (n + n) :=
  vprod n n (u, w - M.pchrist g p.base u p.vec)

/-- Horizontal lift. -/
def horizontal (p : Tangent M) (u : V n) : V (n + n) :=
  M.liftConn g p u 0

/-- Within a set, joint specification of path velocity and covariant derivative. -/
structure HasCovWithinAt (c : ℝ → M) (v : ℝ → V n) (u w : V n)
    (s : Set ℝ) (t : ℝ) : Prop where
  hasVel : HasVelWithinAt M c u s t
  hasDeriv : HasDerivWithinAt
    (fun r => jac M (flat n) (M.chart (c t)) (c r) *ᵥ v r)
    (w - M.pchrist g (c t) u (v t)) s t

abbrev HasCovAt (c : ℝ → M) (v : ℝ → V n) (u w : V n) (t : ℝ) : Prop :=
  M.HasCovWithinAt g c v u w univ t

/-- Parallel along `c` on a set (includes that the base path has velocity). -/
def ParallelOn (c : ℝ → M) (v : ℝ → V n) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ u, M.HasCovWithinAt g c v u 0 s t

/-- Covariant derivative along a path. Use when differentiable. -/
def covAlong (c : ℝ → M) (v : ℝ → V n) (t : ℝ) : V n :=
  deriv (fun r => jac M (flat n) (M.chart (c t)) (c r) *ᵥ v r) t +
    M.pchrist g (c t) (vel M c t) (v t)

/-- Acceleration of a path. -/
def accel (c : ℝ → M) (t : ℝ) : V n :=
  M.covAlong g c (vel M c) t

lemma connect_liftConn (p : Tangent M) (u w : V n) :
    M.connect g p (M.liftConn g p u w) = w := by
  rw [connect, liftConn, ContinuousLinearEquiv.symm_apply_apply]
  exact sub_add_cancel _ _

lemma fst_liftConn (p : Tangent M) (u w : V n) :
    ((vprod n n).symm (M.liftConn g p u w)).1 = u := by
  rw [liftConn, ContinuousLinearEquiv.symm_apply_apply]

lemma liftConn_connect (p : Tangent M) (a : V (n + n)) :
    M.liftConn g p ((vprod n n).symm a).1 (M.connect g p a) = a := by
  rw [liftConn, connect, add_sub_cancel_right]
  exact (vprod n n).apply_symm_apply _

end Mfd

/-- Single-point covariant differentiation. -/
class ConnectAPI : Prop where
  mono_of_mem_nhdsWithin {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s s' : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t) (hs : s ∈ 𝓝[s'] t) :
      M.HasCovWithinAt g c v u w s' t

  congr_of_eventuallyEq {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c d : ℝ → M} {v z : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t)
      (hc : d =ᶠ[𝓝[s] t] c) (hv : z =ᶠ[𝓝[s] t] v)
      (hc' : d t = c t) (hv' : z t = v t) :
      M.HasCovWithinAt g d z u w s t

  congr_metric {n : ℕ} {M : Mfd n} {g g' : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t) (hg : g =ᶠ[𝓝 (c t)] g') :
      M.HasCovWithinAt g' c v u w s t

  hasCov_zero {n : ℕ} {M : Mfd n} (g : M → Mat n n)
      {c : ℝ → M} {u : V n} {s : Set ℝ} {t : ℝ}
      (h : HasVelWithinAt M c u s t) :
      M.HasCovWithinAt g c (fun _ => 0) u 0 s t

  unique {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u u' w w' : V n} {s : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t) (h' : M.HasCovWithinAt g c v u' w' s t)
      (hs : UniqueDiffWithinAt ℝ s t) :
      u = u' ∧ w = w'

  comp {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s s' : Set ℝ}
      {f : ℝ → ℝ} {a t : ℝ}
      (h : M.HasCovWithinAt g c v u w s' (f t))
      (hf : HasDerivWithinAt f a s t) (hm : MapsTo f s s') :
      M.HasCovWithinAt g (c ∘ f) (v ∘ f) (a • u) (a • w) s t

  add {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v z : ℝ → V n} {u w w' : V n} {s : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t)
      (h' : M.HasCovWithinAt g c z u w' s t) :
      M.HasCovWithinAt g c (fun r => v r + z r) u (w + w') s t

  smul {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t) {f : ℝ → ℝ} {a : ℝ}
      (hf : HasDerivWithinAt f a s t) :
      M.HasCovWithinAt g c (fun r => f r • v r) u (a • v t + f t • w) s t

  hasDeriv_bil {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v z : ℝ → V n} {u w w' : V n} {s : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t)
      (h' : M.HasCovWithinAt g c z u w' s t)
      (hg : M.IsMetricAt 1 g (c t)) :
      HasDerivWithinAt (fun r => bil (g (c r)) (v r) (z r))
        (bil (g (c t)) w (z t) + bil (g (c t)) (v t) w') s t

  -- Naturality
  map {n : ℕ} {M N : Mfd n} {g : M → Mat n n} {k : N → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ}
      (h : M.HasCovWithinAt g c v u w s t) {f : M → N}
      (hf : CdAt M N 2 f (c t)) (hd : (jac M N f (c t)).det ≠ 0)
      (hk : N.IsMetricAt 1 k (f (c t)))
      (he : g =ᶠ[𝓝 (c t)] M.pullback N f k) :
      N.HasCovWithinAt k (f ∘ c) (fun r => jac M N f (c r) *ᵥ v r)
        (jac M N f (c t) *ᵥ u) (jac M N f (c t) *ᵥ w) s t

  hasCov_flat_iff {n : ℕ} {g : V n → Mat n n}
      {c v : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ} :
      (flat n).HasCovWithinAt g c v u w s t ↔
      HasDerivWithinAt c u s t ∧
      HasDerivWithinAt v (w - Coord.christApply g (c t) u (v t)) s t

  hasCov_chart_iff {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ}
      {e : OpenPartialHomeomorph M (V n)}
      (hg : M.IsMetricAt 1 g (c t)) (he : IsChart M 2 e)
      (ht : c t ∈ e.source) :
      M.HasCovWithinAt g c v u w s t ↔
      ContinuousWithinAt c s t ∧
      (flat n).HasCovWithinAt (M.inChart g e) (e ∘ c)
        (fun r => jac M (flat n) e (c r) *ᵥ v r)
        (jac M (flat n) e (c t) *ᵥ u) (jac M (flat n) e (c t) *ᵥ w) s t

  -- Tangent bundle bridge
  hasCov_iff_hasVel {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ}
      (hr : Reg M 2) :
      M.HasCovWithinAt g c v u w s t ↔
      HasVelWithinAt (M.TM hr) (fun r => ⟨c r, v r⟩)
        (M.liftConn g ⟨c t, v t⟩ u w) s t

  jac_chart_horizontal {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {hr : Reg M 2} {p q : Tangent M}
      (hg : M.IsMetricAt 1 g p.base) (hp : p ∈ ((M.TM hr).chart q).source) :
      let z := (vprod n n).symm ((M.TM hr).chart q p)
      jac (M.TM hr) (flat (n + n)) ((M.TM hr).chart q) p *ᵥ M.horizontal g p p.vec =
        vprod n n (z.2,
          -Coord.christApply (M.inChart g (M.chart q.base)) z.1 z.2 z.2)

  -- Open domains
  eq_covAlong {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {v : ℝ → V n} {u w : V n} {t : ℝ}
      (h : M.HasCovAt g c v u w t) :
      M.covAlong g c v t = w

  hasCovAt {n : ℕ} {M : Mfd n} {hr : Reg M 2}
      {c : ℝ → M} {v : ℝ → V n} {t : ℝ}
      (h : CdAt line (M.TM hr) 1 (fun r => ⟨c r, v r⟩) t)
      (g : M → Mat n n) :
      M.HasCovAt g c v (vel M c t) (M.covAlong g c v t) t

  hasCovAt_accel {n : ℕ} {M : Mfd n} {c : ℝ → M} {t : ℝ}
      (h : CdAt line M 2 c t) (g : M → Mat n n) :
      M.HasCovAt g c (vel M c) (vel M c t) (M.accel g c t) t

  accel_chart {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {t : ℝ} {e : OpenPartialHomeomorph M (V n)}
      (h : CdAt line M 2 c t) (hg : M.IsMetricAt 1 g (c t))
      (he : IsChart M 2 e) (ht : c t ∈ e.source) :
      jac M (flat n) e (c t) *ᵥ M.accel g c t =
        deriv (deriv (e ∘ c)) t +
        Coord.christApply (M.inChart g e) (e (c t))
          (deriv (e ∘ c) t) (deriv (e ∘ c) t)

  cdAt_bil {m n : ℕ} {M : Mfd n} {g : M → Mat n n} {hr : Reg M 2}
      {N : Mfd m} {f : N → M} {v w : N → V n} {x : N} {k : ℕ∞ω}
      (hg : M.IsMetricAt k g (f x))
      (hv : CdAt N (M.TM hr) k (fun y => ⟨f y, v y⟩) x)
      (hw : CdAt N (M.TM hr) k (fun y => ⟨f y, w y⟩) x) :
      CdAt N line k (fun y => bil (g (f y)) (v y) (w y)) x

  cdAt_half_normSq {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {p : Tangent M} {k : ℕ∞ω}
      (hg : M.IsMetricAt k g p.base) (hr : Reg M 2) :
      CdAt (M.TM hr) line k (fun q => bil (g q.base) q.vec q.vec / 2) p

  jac_half_normSq {n : ℕ} {M : Mfd n} {g : M → Mat n n} {p : Tangent M}
      (hg : M.IsMetricAt 1 g p.base) (hr : Reg M 2) (a : V (n + n)) :
      (jac (M.TM hr) line (fun q => bil (g q.base) q.vec q.vec / 2) p *ᵥ a) 0 =
        bil (g p.base) p.vec (M.connect g p a)

namespace CdAt
export ConnectAPI (hasCovAt hasCovAt_accel accel_chart)
end CdAt

namespace Mfd

export ConnectAPI (hasCov_zero hasCov_flat_iff hasCov_chart_iff hasCov_iff_hasVel)

namespace IsMetricAt
export ConnectAPI (jac_chart_horizontal cdAt_bil cdAt_half_normSq jac_half_normSq)
end IsMetricAt

namespace HasCovAt
export ConnectAPI (eq_covAlong)
end HasCovAt

namespace HasCovWithinAt

export ConnectAPI (mono_of_mem_nhdsWithin congr_of_eventuallyEq congr_metric
  unique comp add smul hasDeriv_bil map)

variable [ConnectAPI] {n : ℕ} {M : Mfd n} {g : M → Mat n n}
  {c d : ℝ → M} {v z : ℝ → V n} {u w : V n} {s s' : Set ℝ} {t : ℝ}

omit [ConnectAPI] in
lemma mono (h : M.HasCovWithinAt g c v u w s t) (hs : s' ⊆ s) :
    M.HasCovWithinAt g c v u w s' t :=
  ⟨⟨h.hasVel.1.mono hs, h.hasVel.2.mono (preimage_mono hs)⟩, h.hasDeriv.mono hs⟩

lemma hasCovAt (h : M.HasCovWithinAt g c v u w s t) (hs : s ∈ 𝓝 t) :
    M.HasCovAt g c v u w t :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

lemma congr (h : M.HasCovWithinAt g c v u w s t)
    (hc : EqOn d c s) (hv : EqOn z v s) (ht : t ∈ s) :
    M.HasCovWithinAt g d z u w s t :=
  h.congr_of_eventuallyEq
    (mem_of_superset self_mem_nhdsWithin hc)
    (mem_of_superset self_mem_nhdsWithin hv)
    (hc ht) (hv ht)

lemma const_smul (h : M.HasCovWithinAt g c v u w s t) (a : ℝ) :
    M.HasCovWithinAt g c (fun r => a • v r) u (a • w) s t := by
  simpa only [zero_smul, zero_add] using h.smul (hasDerivWithinAt_const _ _ a)

end HasCovWithinAt

lemma HasCovAt.within {n : ℕ} {M : Mfd n} {g : M → Mat n n}
    {c : ℝ → M} {v : ℝ → V n} {u w : V n} {s : Set ℝ} {t : ℝ}
    (h : M.HasCovAt g c v u w t) : M.HasCovWithinAt g c v u w s t :=
  h.mono (subset_univ _)

end Mfd

/-- Parallel transport along curves. -/
class ParallelAPI : Prop where
  exists_parallel {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {s : Set ℝ} {a : ℝ}
      (hr : Reg M 2) (hg : ∀ t ∈ s, M.IsMetricAt 1 g (c t))
      (hc : CdOn line M 1 c s) (hs : IsPreconnected s) (ha : a ∈ s) (v₀ : V n) :
      ∃ v, M.ParallelOn g c v s ∧ v a = v₀

  unique {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {s : Set ℝ} {v w : ℝ → V n} {a : ℝ}
      (hv : M.ParallelOn g c v s) (hw : M.ParallelOn g c w s)
      (hr : Reg M 2) (hg : ∀ t ∈ s, M.IsMetricAt 1 g (c t))
      (hc : CdOn line M 1 c s) (hs : IsPreconnected s) (ha : a ∈ s) (he : v a = w a) :
      EqOn v w s

  bil_eq {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {s : Set ℝ} {v w : ℝ → V n} {a b : ℝ}
      (hv : M.ParallelOn g c v s) (hw : M.ParallelOn g c w s)
      (hg : ∀ t ∈ s, M.IsMetricAt 1 g (c t))
      (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) :
      bil (g (c a)) (v a) (w a) = bil (g (c b)) (v b) (w b)

  hasCovAt {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {s : Set ℝ} {v : ℝ → V n} {t : ℝ}
      (hv : M.ParallelOn g c v s) (hs : s ∈ 𝓝 t) :
      M.HasCovAt g c v (vel M c t) 0 t

  cdAt {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {c : ℝ → M} {s : Set ℝ} {v : ℝ → V n} {t : ℝ} {k : ℕ∞ω}
      (hv : M.ParallelOn g c v s)
      (hr : Reg M 2) (hg : ∀ t ∈ s, M.IsMetricAt k g (c t))
      (hc : CdAt line M k c t) (hs : s ∈ 𝓝 t)
      (hk : 1 ≤ k) (hk' : k ≤ ∞) :
      CdAt line (M.TM hr) k (fun r => ⟨c r, v r⟩) t

namespace Mfd
export ParallelAPI (exists_parallel)
namespace ParallelOn
export ParallelAPI (unique bil_eq hasCovAt cdAt)

lemma mono {n : ℕ} {M : Mfd n} {g : M → Mat n n}
    {c : ℝ → M} {v : ℝ → V n} {s s' : Set ℝ}
    (h : M.ParallelOn g c v s) (hs : s' ⊆ s) :
    M.ParallelOn g c v s' := by
  intro t ht
  obtain ⟨u, hu⟩ := h t (hs ht)
  exact ⟨u, hu.mono hs⟩

end ParallelOn
end Mfd

namespace Mfd
variable {n : ℕ} (M : Mfd n)

/-- Partial velocities of a two-parameter map. -/
def vel₁ (F : ℝ × ℝ → M) (p : ℝ × ℝ) : V n :=
  vel M (fun s => F (s, p.2)) p.1

def vel₂ (F : ℝ × ℝ → M) (p : ℝ × ℝ) : V n :=
  vel M (fun t => F (p.1, t)) p.2

/-- Covariant partials of a field along a two-parameter map. -/
def cov₁ (g : M → Mat n n) (F : ℝ × ℝ → M) (X : ℝ × ℝ → V n)
    (p : ℝ × ℝ) : V n :=
  M.covAlong g (fun s => F (s, p.2)) (fun s => X (s, p.2)) p.1

def cov₂ (g : M → Mat n n) (F : ℝ × ℝ → M) (X : ℝ × ℝ → V n)
    (p : ℝ × ℝ) : V n :=
  M.covAlong g (fun t => F (p.1, t)) (fun t => X (p.1, t)) p.2
end Mfd

/-- Covariant differentiation along two-parameter maps. -/
class VariationAPI : Prop where
  cd_vel₁ {n : ℕ} {M : Mfd n} {F : ℝ × ℝ → M} {p : ℝ × ℝ} {k : ℕ∞ω}
      (h : CdAt (line ×ᵐ line) M (k + 1) F p) (hr : Reg M 2) :
      CdAt (line ×ᵐ line) (M.TM hr) k (fun q => ⟨F q, M.vel₁ F q⟩) p

  cd_vel₂ {n : ℕ} {M : Mfd n} {F : ℝ × ℝ → M} {p : ℝ × ℝ} {k : ℕ∞ω}
      (h : CdAt (line ×ᵐ line) M (k + 1) F p) (hr : Reg M 2) :
      CdAt (line ×ᵐ line) (M.TM hr) k (fun q => ⟨F q, M.vel₂ F q⟩) p

  cd_cov₁ {n : ℕ} {M : Mfd n} {g : M → Mat n n} {hr : Reg M 2}
      {F : ℝ × ℝ → M} {X : ℝ × ℝ → V n} {p : ℝ × ℝ} {k : ℕ∞ω}
      (h : CdAt (line ×ᵐ line) (M.TM hr) (k + 1) (fun q => ⟨F q, X q⟩) p)
      (hg : ∀ᶠ q in 𝓝 p, M.IsMetricAt (k + 1) g (F q)) :
      CdAt (line ×ᵐ line) (M.TM hr) k (fun q => ⟨F q, M.cov₁ g F X q⟩) p

  cd_cov₂ {n : ℕ} {M : Mfd n} {g : M → Mat n n} {hr : Reg M 2}
      {F : ℝ × ℝ → M} {X : ℝ × ℝ → V n} {p : ℝ × ℝ} {k : ℕ∞ω}
      (h : CdAt (line ×ᵐ line) (M.TM hr) (k + 1) (fun q => ⟨F q, X q⟩) p)
      (hg : ∀ᶠ q in 𝓝 p, M.IsMetricAt (k + 1) g (F q)) :
      CdAt (line ×ᵐ line) (M.TM hr) k (fun q => ⟨F q, M.cov₂ g F X q⟩) p

  torsion {n : ℕ} {M : Mfd n} {g : M → Mat n n}
      {F : ℝ × ℝ → M} {p : ℝ × ℝ}
      (h : CdAt (line ×ᵐ line) M 2 F p) (hr : Reg M 2)
      (hg : M.IsMetricAt 1 g (F p)) :
      M.cov₁ g F (M.vel₂ F) p = M.cov₂ g F (M.vel₁ F) p

  /-- Low-regularity version for Gauss: velocity in one direction is C¹. -/
  torsion_c1 {n : ℕ} {M : Mfd n} {g : M → Mat n n} {hr : Reg M 2}
      {F : ℝ × ℝ → M} {p : ℝ × ℝ}
      (h : CdAt (line ×ᵐ line) (M.TM hr) 1 (fun q => ⟨F q, M.vel₂ F q⟩) p)
      (hg : M.IsMetricAt 1 g (F p)) :
      M.HasCovAt g (fun t => F (p.1, t)) (fun t => M.vel₁ F (p.1, t))
        (M.vel₂ F p) (M.cov₁ g F (M.vel₂ F) p) p.2

  cov_comm {n : ℕ} {M : Mfd n} {g : M → Mat n n} {hr : Reg M 2}
      {F : ℝ × ℝ → M} {X : ℝ × ℝ → V n} {p : ℝ × ℝ}
      (h : CdAt (line ×ᵐ line) (M.TM hr) 2 (fun q => ⟨F q, X q⟩) p)
      (hg : ∀ᶠ q in 𝓝 p, M.IsMetricAt 2 g (F q)) :
      M.cov₁ g F (M.cov₂ g F X) p - M.cov₂ g F (M.cov₁ g F X) p =
        M.riemannOp g (F p) (X p) (M.vel₁ F p) (M.vel₂ F p)

namespace CdAt
export VariationAPI (cd_vel₁ cd_vel₂ cd_cov₁ cd_cov₂ torsion torsion_c1 cov_comm)
end CdAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

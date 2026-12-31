module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# Metric and curvature

* On $V_n=\mathbb R^n$, see namespace `Coord`.
* On manifolds, see `Mfd`.

An arbitrary (0,2)-tensor field, e.g. a metric, on `M : Mfd n` has type
`M → Mat n n`; see the conventions in `Base`. Whitney-type regularity
on thin sets, when needed, can be handled via thickening. The definitions
here (like curvature) are meant for open sets where the metric has the
appropriate regularity in the preferred charts (`M.IsMetricAt`), with
atlas one order smoother.

We use the `-+++` signature for Lorentzian metrics and sign of curvature
such that the round sphere has positive scalar curvature (cf. Za2.1).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

section
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

variable {m n : ℕ}

/-- Type of a rank-three array with `n` indices per slot. -/
abbrev T3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ

/-- Type of a rank-four array with `n` indices per slot. -/
abbrev T4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- Evaluate a covariant 3-tensor. -/
def eval3 (t : T3 n) (a b c : V n) : ℝ :=
  ∑ i, ∑ j, ∑ k, t i j k * a i * b j * c k

/-- Pullback of a covariant 3-tensor along a matrix. -/
def pull3 (t : T3 n) (A : Mat n m) : T3 m :=
  fun i j k => eval3 t (A.col i) (A.col j) (A.col k)

/-- Evaluate a covariant 4-tensor. -/
def eval4 (r : T4 n) (a b c d : V n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, r i j k l * a i * b j * c k * d l

/-- Pullback of a covariant 4-tensor along a matrix. -/
def pull4 (r : T4 n) (A : Mat n m) : T4 m :=
  fun i j k l => eval4 r (A.col i) (A.col j) (A.col k) (A.col l)

namespace Coord

/-- A $C^r$ pseudo-Riemannian metric (unspecified signature) at a point. -/
structure IsMetricAt (r : ℕ∞ω) (g : V n → Mat n n) (x : V n) : Prop where
  contDiffAt : ContDiffAt ℝ r g x
  eventually_isSymm : ∀ᶠ y in 𝓝 x, (g y).IsSymm
  det_ne : (g x).det ≠ 0

namespace IsMetricAt

variable {r s : ℕ∞ω} {g : V n → Mat n n} {x : V n}

lemma of_le (hg : IsMetricAt r g x) (h : s ≤ r) : IsMetricAt s g x :=
  ⟨hg.contDiffAt.of_le h, hg.eventually_isSymm, hg.det_ne⟩

lemma isSymm (hg : IsMetricAt r g x) : (g x).IsSymm :=
  hg.eventually_isSymm.self_of_nhds

lemma isUnit_det (hg : IsMetricAt r g x) : IsUnit (g x).det :=
  isUnit_iff_ne_zero.mpr hg.det_ne

end IsMetricAt

/-- Pullback of a (0,2)-tensor field. -/
def pullback (f : V m → V n) (g : V n → Mat n n) (x : V m) : Mat m m :=
  pull (g (f x)) (jacmat f x)

/-- Christoffel symbols of $g$. First index up, second index differentiating. -/
def christ (g : V n → Mat n n) (x : V n) : T3 n :=
  fun i j k => 2⁻¹ * ∑ l, (g x)⁻¹ i l * (pd j g x k l + pd k g x j l - pd l g x j k)

/-- Christoffel symbols applied to two vectors. -/
def christApply (g : V n → Mat n n) (x v w : V n) : V n :=
  fun i => ∑ j, ∑ k, christ g x i j k * v j * w k

/-- Covariant derivative of a covariant 2-tensor. First index differentiating. -/
def nabla (g h : V n → Mat n n) (x : V n) : T3 n :=
  fun i j k => pd i h x j k -
    ∑ l, (christ g x l i j * h x l k + christ g x l i k * h x j l)

/-- Divergence in the first index. -/
def div (g h : V n → Mat n n) (x : V n) : V n :=
  fun j => ∑ a, ∑ b, (g x)⁻¹ a b * nabla g h x a b j

/-- Riemann curvature $R^i{}_{jkl}$, as $([\nabla_k,\nabla_l]\partial_j)^i$. -/
def riemannUp (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => pd k (christ g) x i l j - pd l (christ g) x i k j +
    ∑ a, (christ g x i k a * christ g x a l j - christ g x i l a * christ g x a k j)

/-- Curvature with indices down. -/
def riemann (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => ∑ a, g x i a * riemannUp g x a j k l

/-- Evaluate on four vectors at $x$, as $g(a,R(c,d)b)$. -/
def riemannApply (g : V n → Mat n n) (x a b c d : V n) : ℝ :=
  eval4 (riemann g x) a b c d

/-- Evaluate $R(c,d)b$. -/
def riemannOp (g : V n → Mat n n) (x b c d : V n) : V n :=
  fun i => ∑ j, ∑ k, ∑ l, riemannUp g x i j k l * b j * c k * d l

/-- Ricci tensor $R_{jl}$. -/
def ricci (g : V n → Mat n n) (x : V n) : Mat n n :=
  Matrix.of fun j l => ∑ i, riemannUp g x i j i l

/-- Scalar curvature. -/
def scalar (g : V n → Mat n n) (x : V n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j

/-- Einstein tensor. -/
def einstein (g : V n → Mat n n) (x : V n) : Mat n n :=
  ricci g x - (2⁻¹ * scalar g x) • g x

end Coord

namespace Mfd

/-- Pullback of a covariant 2-tensor. -/
def pullback (M : Mfd m) (N : Mfd n) (f : M → N) (g : N → Mat n n) (x : M) : Mat m m :=
  pull (g (f x)) (jac M N f x)

variable (M : Mfd n)

/-- Write a covariant 2-tensor in a fixed chart. -/
def inChart (g : M → Mat n n) (φ : OpenPartialHomeomorph M (V n)) : V n → Mat n n :=
  (flat n).pullback M φ.symm g

/-- A covariant 2-tensor is $C^r$ at $x$ in all preferred charts around $x$. -/
def TensorAt (r : ℕ∞ω) (g : M → Mat n n) (x : M) : Prop :=
  ∀ p, x ∈ (M.chart p).source →
    ContDiffAt ℝ r (M.inChart g (M.chart p)) (M.chart p x)

/-- A $C^r$ pseudo-Riemannian metric at $x$. -/
structure IsMetricAt (r : ℕ∞ω) (g : M → Mat n n) (x : M) : Prop where
  tensorAt : M.TensorAt r g x
  eventually_isSymm : ∀ᶠ y in 𝓝 x, (g y).IsSymm
  det_ne : (g x).det ≠ 0

section
variable {M} {r s : ℕ∞ω} {g : M → Mat n n} {x : M}

lemma TensorAt.of_le (hg : M.TensorAt r g x) (h : s ≤ r) : M.TensorAt s g x :=
  fun p hp => (hg p hp).of_le h

lemma IsMetricAt.of_le (hg : M.IsMetricAt r g x) (h : s ≤ r) : M.IsMetricAt s g x :=
  ⟨hg.tensorAt.of_le h, hg.eventually_isSymm, hg.det_ne⟩

lemma IsMetricAt.isSymm (hg : M.IsMetricAt r g x) : (g x).IsSymm :=
  hg.eventually_isSymm.self_of_nhds

lemma IsMetricAt.isUnit_det (hg : M.IsMetricAt r g x) : IsUnit (g x).det :=
  isUnit_iff_ne_zero.mpr hg.det_ne

end

/-- Covariant derivative, in the preferred frame at $x$. -/
def nabla (g h : M → Mat n n) (x : M) : T3 n :=
  Coord.nabla (M.inChart g (M.chart x)) (M.inChart h (M.chart x)) (M.chart x x)

/-- Divergence in the first index, in the preferred frame at $x$. -/
def div (g h : M → Mat n n) (x : M) : V n :=
  Coord.div (M.inChart g (M.chart x)) (M.inChart h (M.chart x)) (M.chart x x)

/-- Riemann curvature, indices down, in the preferred frame at $x$. -/
def riemann (g : M → Mat n n) (x : M) : T4 n :=
  Coord.riemann (M.inChart g (M.chart x)) (M.chart x x)

/-- Evaluate on four vectors at $x$, as $g(a,R(c,d)b)$. -/
def riemannApply (g : M → Mat n n) (x : M) (a b c d : V n) : ℝ :=
  eval4 (M.riemann g x) a b c d

/-- Evaluate $R(c,d)b$. -/
def riemannOp (g : M → Mat n n) (x : M) (b c d : V n) : V n :=
  Coord.riemannOp (M.inChart g (M.chart x)) (M.chart x x) b c d

/-- Ricci tensor. -/
def ricci (g : M → Mat n n) (x : M) : Mat n n :=
  Coord.ricci (M.inChart g (M.chart x)) (M.chart x x)

/-- Scalar curvature. -/
def scalar (g : M → Mat n n) (x : M) : ℝ :=
  Coord.scalar (M.inChart g (M.chart x)) (M.chart x x)

/-- Einstein tensor. -/
def einstein (g : M → Mat n n) (x : M) : Mat n n :=
  Coord.einstein (M.inChart g (M.chart x)) (M.chart x x)

end Mfd

end

/-!
## Coordinate curvature identities (interface)

To limit build dependencies this file only exposes statements of certain standard identities.
Exported into
`Coord.IsMetricAt`, so use as e.g. `hg.christ_symm`.
-/

open Coord
open scoped Matrix Matrix.Norms.Elementwise

class CurvatureAPI : Prop where
  -- Levi-Civita connection
  christ_symm {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 1 g x) (i j k : Fin n) :
    christ g x i j k = christ g x i k j
  christApply_symm {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 1 g x) (v w : V n) :
    christApply g x v w = christApply g x w v
  nabla_metric {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 1 g x) :
    nabla g g x = 0
  bil_fderiv {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 1 g x) (u v w : V n) :
    bil (fderiv ℝ g x u) v w =
      bil (g x) (christApply g x u v) w + bil (g x) v (christApply g x u w)
  bil_christApply {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 1 g x) (u v w : V n) :
    bil (g x) u (christApply g x v w) = 2⁻¹ *
      (bil (fderiv ℝ g x v) u w + bil (fderiv ℝ g x w) u v - bil (fderiv ℝ g x u) v w)
  -- Curvature symmetries
  riemann_skew_left {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 2 g x) (i j k l : Fin n) :
    riemann g x i j k l = -riemann g x j i k l
  riemann_skew_right {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 2 g x) (i j k l : Fin n) :
    riemann g x i j k l = -riemann g x i j l k
  riemann_swap {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 2 g x) (i j k l : Fin n) :
    riemann g x i j k l = riemann g x k l i j
  bianchi {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 2 g x) (i j k l : Fin n) :
    riemann g x i j k l + riemann g x i k l j + riemann g x i l j k = 0
  isSymm_ricci {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 2 g x) :
    (ricci g x).IsSymm
  -- Contracted differential Bianchi identities
  div_einstein {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 3 g x) :
    Coord.div g (einstein g) x = 0
  bianchi_ricci {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 3 g x) (j : Fin n) :
    ∑ i, ∑ a, (g x)⁻¹ i a * (pd i (ricci g) x a j - 2⁻¹ * pd j (ricci g) x i a) =
      ∑ i, ∑ a, ∑ b, (g x)⁻¹ i a * christ g x b i a * ricci g x b j
  -- Coordinate changes
  christApply_pullback {n : ℕ} {g : V n → Mat n n} {f : V n → V n} {x : V n}
    (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x) (hn : (jacmat f x).det ≠ 0) (v w : V n) :
    jacmat f x *ᵥ christApply (pullback f g) x v w =
      christApply g (f x) (jacmat f x *ᵥ v) (jacmat f x *ᵥ w) +
        (fderiv ℝ (jacmat f) x v) *ᵥ w
  nabla_pullback {n : ℕ} {g h : V n → Mat n n} {f : V n → V n} {x : V n}
    (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x) (hn : (jacmat f x).det ≠ 0)
    (hh : ContDiffAt ℝ 1 h (f x)) :
    nabla (pullback f g) (pullback f h) x = pull3 (nabla g h (f x)) (jacmat f x)
  div_pullback {n : ℕ} {g h : V n → Mat n n} {f : V n → V n} {x : V n}
    (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x) (hn : (jacmat f x).det ≠ 0)
    (hh : ContDiffAt ℝ 1 h (f x)) :
    Coord.div (pullback f g) (pullback f h) x = (jacmat f x)ᵀ *ᵥ Coord.div g h (f x)
  riemann_pullback {n : ℕ} {g : V n → Mat n n} {f : V n → V n} {x : V n}
    (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x) (hn : (jacmat f x).det ≠ 0) :
    riemann (pullback f g) x = pull4 (riemann g (f x)) (jacmat f x)
  ricci_pullback {n : ℕ} {g : V n → Mat n n} {f : V n → V n} {x : V n}
    (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x) (hn : (jacmat f x).det ≠ 0) :
    ricci (pullback f g) x = pullback f (ricci g) x
  scalar_pullback {n : ℕ} {g : V n → Mat n n} {f : V n → V n} {x : V n}
    (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x) (hn : (jacmat f x).det ≠ 0) :
    scalar (pullback f g) x = scalar g (f x)

namespace Coord.IsMetricAt

export CurvatureAPI
  (christ_symm christApply_symm nabla_metric bil_fderiv bil_christApply
   riemann_skew_left riemann_skew_right riemann_swap bianchi isSymm_ricci
   div_einstein bianchi_ricci christApply_pullback nabla_pullback div_pullback
   riemann_pullback ricci_pullback scalar_pullback)

end Coord.IsMetricAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

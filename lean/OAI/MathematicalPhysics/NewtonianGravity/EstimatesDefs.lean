module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Estimates: definitions

Some common vocabulary for uniform estimates on functions and their derivatives.
All spaces are normed real vector spaces. Complex functions can also be estimated using
this vocabulary (we use real derivatives in the estimates).
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Exact $C^k$ bounds -/

/-- $C^k$ bound at a point, including $C^k$ regularity on a neighborhood.
Includes the order-zero (value) bound. -/
structure CBound (k : ℕ) (f : E → F) (x : E) (M : ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ k f x
  bound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ M

/-- $C^k$ bound at a point, in units of length $r$ in the domain (intended $r>0$). -/
structure CScaled (k : ℕ) (r : ℝ) (f : E → F) (x : E) (M : ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ k f x
  bound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ * |r| ^ j ≤ M

/-- $C^k$ seminorm at a point (only meaningful under a regularity assumption). -/
def jNorm (k : ℕ) (f : E → F) (x : E) : ℝ :=
  (Finset.range (k + 1)).sup' (by simp) fun j => ‖iteratedFDeriv ℝ j f x‖

/-! ### Convergence on neighborhoods -/

/-- Uniform $C^k$ convergence to $g$ on some neighborhood of $x$.
At $k=ω$: both limit and (eventual) family analytic; convergence with derivatives,
but **not** necessarily with uniform radii of analyticity. -/
def CConv (k : ℕ∞ω) (l : Filter ι) (x : E) (f : ι → E → F) (g : E → F) : Prop :=
  ∃ s ∈ 𝓝 x, (∀ y ∈ s, ContDiffAt ℝ k g y) ∧
    (∀ᶠ i in l, ∀ y ∈ s, ContDiffAt ℝ k (f i) y) ∧
    ∀ j : ℕ, j ≤ k → ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ s, CBound j (f i - g) y ε

/-- Local $C^k$ convergence to $g$ on some neighborhood of $s$.
If $s$ compact, uniform convergence on some such neighborhood. -/
def CConvOn (k : ℕ∞ω) (l : Filter ι) (s : Set E) (f : ι → E → F) (g : E → F) : Prop :=
  ∀ x ∈ s, CConv k l x f g

/-! ### Big-$O$ bounds -/

/-- Tube filter for asymptotic estimates with implicit buffers.
Eventually iff eventually, on balls of some fixed fraction of the indicated radii. -/
def near {X : Type*} [PseudoMetricSpace X] (l : Filter ι) (x : ι → X) (r : ι → ℝ) :
    Filter (ι × X) where
  sets := {s | ∃ d > 0, ∀ᶠ i in l, ∀ y ∈ ball (x i) (d * r i), (i, y) ∈ s}
  univ_sets := ⟨1, one_pos, Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨d, h, hd⟩ hs =>
    ⟨d, h, hd.mono fun _ h' _ hy => hs (h' _ hy)⟩
  inter_sets := by
    rintro _ _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    have h := lt_min ha hb
    refine ⟨min a b, h, (ha'.and hb').mono ?_⟩
    rintro i ⟨ha'', hb''⟩ y hy
    have hr := (mul_pos_iff_of_pos_left h).mp (dist_nonneg.trans_lt (mem_ball.mp hy))
    exact ⟨ha'' y (ball_subset_ball
        (mul_le_mul_of_nonneg_right (min_le_left ..) hr.le) hy),
      hb'' y (ball_subset_ball
        (mul_le_mul_of_nonneg_right (min_le_right ..) hr.le) hy)⟩

theorem eventually_near {X : Type*} [PseudoMetricSpace X]
    {l : Filter ι} {x : ι → X} {r : ι → ℝ} {P : ι × X → Prop} :
    (∀ᶠ z in near l x r, P z) ↔
    ∃ d > 0, ∀ᶠ i in l, ∀ y ∈ ball (x i) (d * r i), P (i, y) :=
  Iff.rfl

/-- Big-$O$ $C^k$ estimate at moving points (not necessarily on a tube). -/
structure CJet (k : ℕ) (l : Filter ι) (x : ι → E) (r : ι → ℝ)
    (f : ι → E → F) (w : ι → ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < r i
  bound : ∃ C > 0, ∀ᶠ i in l, CScaled k (r i) (f i) (x i) (C * |w i|)

/-- Main asymptotic $C^k$ estimate.
On a tube about $x$ of radius comparable with $r$, derivatives through order $k$
(in units $r$) are $O(w)$. -/
structure CEst (k : ℕ) (l : Filter ι) (x : ι → E) (r : ι → ℝ)
    (f : ι → E → F) (w : ι → ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < r i
  bound : ∃ C > 0, ∀ᶠ z in near l x r, CScaled k (r z.1) (f z.1) z.2 (C * |w z.1|)

/-- As `CEst`, after subtracting the value at the center. -/
def CMov (k : ℕ) (l : Filter ι) (x : ι → E) (r : ι → ℝ)
    (f : ι → E → F) (w : ι → ℝ) : Prop :=
  CEst k l x r (fun i y => f i y - f i (x i)) w

/-! ### Polynomial maps and jets -/

/-- Homogeneous Taylor term of degree $k$ (function of the increment). -/
def hom (k : ℕ) (f : E → F) (x : E) (v : E) : F :=
  (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => v)

/-- Unbundled Taylor polynomial through degree $k$ (function of the increment). -/
def taylor (k : ℕ) (f : E → F) (x : E) (v : E) : F :=
  ∑ j ∈ Finset.range (k + 1), hom j f x v

/-- Polynomial map of degree at most $k$, in a coordinate-free formulation. -/
structure IsPoly (k : ℕ) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  vanishes : ∀ x, iteratedFDeriv ℝ (k + 1) f x = 0

/-- Homogeneous polynomial map of degree $k$. -/
structure IsHom (k : ℕ) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  map_smul : ∀ (t : ℝ) x, f (t • x) = t ^ k • f x

/-- A $k$-jet is represented as a polynomial of degree at most $k$. -/
structure Jet (k : ℕ) (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  toFun : E → F
  poly' : IsPoly k toFun

instance {k : ℕ} : FunLike (Jet k E F) E F where
  coe := Jet.toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

theorem Jet.poly {k : ℕ} (p : Jet k E F) : IsPoly k p := p.poly'

/-! ### Implicit functions -/

open Classical in
/-- A root near $x$, if one exists within twice the smallest possible distance; else $x$.
This convention is convenient for uniform implicit-function arguments. -/
def rootNear {X Y : Type*} [PseudoMetricSpace X] [Zero Y] (f : X → Y) (x : X) : X :=
  if h : ∃ y, f y = 0 ∧ ∀ z, f z = 0 → dist y x ≤ 2 * dist z x then h.choose else x

end OAI.MathematicalPhysics.NewtonianGravity

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Jet bounds: common calculus definitions

Use `JetBoundAt k σ r f x A` for C^k control at length scale r and Gevrey order σ.
For the usual C^k estimates set σ = r = 1.

We require smoothness (C^k) up to and through boundaries; see `JetBoundOn`.
 -/

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace JetBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weight on the i-th derivative. We clamp the parameters (σ ≥ 1, r ≥ 0). -/
def jetWeight (σ r : ℝ) (i : ℕ) : ℝ := (max 0 r)^i / (i.factorial : ℝ)^max 1 σ

/-- Pointwise finite-order C^k (or analytic / Gevrey) jet seminorm. -/
def jetNorm (k : ℕ) (σ r : ℝ) (f : E → F) (x : E) : ℝ :=
  ∑ i ∈ Finset.range (k+1), jetWeight σ r i * ‖iteratedFDeriv ℝ i f x‖

/-- Positive-order terms in `jet`. -/
def jetSeminorm (k : ℕ) (σ r : ℝ) (f : E → F) (x : E) : ℝ :=
  jetNorm k σ r f x - ‖f x‖

/-- C^k on a neighborhood of x with jet bound A at x. -/
structure JetBoundAt (k : ℕ) (σ r : ℝ) (f : E → F) (x : E) (A : ℝ) : Prop where
  smooth : ContDiffAt ℝ k f x
  le : jetNorm k σ r f x ≤ A

/-- C^k on a neighborhood of S with jet bound A on S. -/
def JetBoundOn (k : ℕ) (σ r : ℝ) (f : E → F) (S : Set E) (A : ℝ) : Prop :=
  ∀ x ∈ S, JetBoundAt k σ r f x A

/-- Supremum on S (zero if empty or unbounded). -/
def jetSupNorm (k : ℕ) (σ r : ℝ) (f : E → F) (S : Set E) : ℝ :=
  sSup (jetNorm k σ r f '' S)

/-- Usual C^k norm (only meaningful for `BoundedContDiffOn` functions). -/
abbrev bcNorm (k : ℕ) (f : E → F) (S : Set E := univ) := jetSupNorm k 1 1 f S

/-- C^k with bounded derivatives through order k on S. We require k derivatives even
across the boundary; bounds only on S. -/
def BoundedContDiffOn (k : ℕ) (f : E → F) (S : Set E) : Prop :=
  ∃ A, JetBoundOn k 1 1 f S A

abbrev BoundedContDiff (k : ℕ) (f : E → F) := BoundedContDiffOn k f univ

lemma nat_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

end JetBounds

end

end OAI.Analysis.Calculus

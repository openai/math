module

public import OAI.NumberTheory.Langlands.Tiling

/-!
# Splicing single-frame nets

We will prove a mixed-frame variant of `OK.nets`: possibly a different chart at
each resolution (uniformly per sequence). The old proof using a common
lattice needn't apply directly. Instead:

* for each resolution, prepare an individual net with branches and a little
  margin (borrow a vanishing fraction of every slower side);
* match nearly all of these net points to a common pool of centers, at
  distance comparable to the *fastest* side! This uses a Hall argument and
  asymptotically exact cost at the fastest scale;
* take also all leftovers and balance branches.

Here are specifications.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open Set MeasureTheory Topology Filter
open scoped Finset Classical Pointwise

/-- One resolution's cloud. `branch` assigns its points to the branches
at that resolution. -/
structure Patch (H : Type) (d : ℕ) (a b : ℝ) extends Cloud H where
  branch : Fin n → Fin (branches d a b)

variable {H : Type} {d : ℕ} {a b : ℝ}

def Patch.count (p : Patch H d a b) (v : Fin (branches d a b)) : ℕ :=
  #{k | p.branch k = v}

variable [Group H]

/-- Point `y` may replace point `x`. -/
def Blurs (fixed : Prop) (D C : CubeChart H d) (a : ℝ) (x y : H) :=
  x = y ∨ (¬fixed ∧ ∃ w, y⁻¹ * w ∈ D.cube a ∧ x⁻¹ * w ∈ C.cube a)

/-- Cover and robustness properties. -/
structure Ready (s K : Set H) (fixed : Prop) (D C : CubeChart H d)
    (p : Patch H d a b) : Prop where
  mem (k) : p.center k ∈ s * K
  forMatch : ∀ z ∈ s, ∃ k, (p.center k)⁻¹ * z ∈ C.cube a
  cover (v) (z) (hz : z ∈ s * C.cube b) :
    ∃ k, p.branch k = v ∧ ∀ y, Blurs fixed D C a (p.center k) y →
      y⁻¹ * z ∈ C.cube b

variable {T : Type} {f : T} {u : T → ℝ}

/-- Geometric conditions on the result of merging. -/
structure Wrapped (s K : Set H) (C : T → CubeChart H d)
    (N : Net H d a u) : Prop where
  mem (k) : N.center k ∈ s * K
  cover (t : T) (v) (z) (hz : z ∈ s * (C t).cube (u t)) :
    ∃ k, N.branch t k = v ∧ (N.center k)⁻¹ * z ∈ (C t).cube (u t)

variable [TopologicalSpace H] [MeasurableSpace H] {ν : Measure H}
  {I : Type*}

/-- One-resolution nets along a sequence. -/
structure SetUp (Ω : Jordan ν) (K : Set H) (fixed : Prop) (D C : CubeChart H d)
    (l : Filter I) {a b : I → ℝ} (p : ∀ i, Patch H d (a i) (b i)) : Prop where
  ready : ∀ᶠ i in l, Ready Ω K fixed D C (p i)
  cost : Tendsto (fun i => (p i).n * C.mass (a i)) l (𝓝 (ν.real Ω))
  costs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ v, |(p i).count v * C.mass (b i) - ν.real Ω| ≤ ε

/-- Conditions on the scales and frames. -/
structure Plan (ν : Measure H) (C : T → CubeChart H d)
    (f : T) (l : Filter I) (s : I → T → ℝ) : Prop where
  ok (t) : (C t).OK ν
  c (t) : (C t).c = (C f).c
  fits (t) : ∃ B > 0, ∀ᶠ a in 𝓝[>] 0, (C f).cube a ⊆ (C t).cube (B * a)
  small (t) : Tendsto (fun i => s i t) l (𝓝[>] 0)
  ratio (t) (ht : t ≠ f) : Tendsto (fun i => s i f / s i t) l (𝓝 0)
  price (t) : Tendsto (fun i =>
    (branches d (s i f) (s i t) : ℝ) * (C t).mass (s i f) / (C t).mass (s i t)) l (𝓝 1)

end OAI.NumberTheory.Langlands.CubeChart.Splice

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.OK

/-! # Perturbative Cauchy problem for quasilinear wave equations -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open scoped ContDiff Topology
open Set Filter

/-- Perturbative quasilinear wave PDE on periodic slabs with fixed open time interval.
No gauge substitutions, constraint propagation or finite speed here. -/
class WaveAPI : Prop where
  /-- Given a sufficiently regular approximate solution and fixed time slice,
  solve with prescribed residual and Cauchy data `O(δ)` from those of the candidate;
  control the error by `O(δ)` on the whole slab in the corresponding Sobolev order.
  The approximate solution itself is not assumed close to zero or small.

  Spatial derivatives and the unknown are controlled in the same norms as velocity
  and one derivative higher, respectively. In particular, the order m is that of
  the **second** Cauchy datum. -/
  solve {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E)
    {m : ℕ} (hm : 10 ≤ m)
    {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {ι : Type} {l : Filter ι} {p : ι → V 4 → P} {v r : ι → V 4 → E}
    {d e : ι → V 3 → E} {δ : ι → ℝ}
    {K : Set (P × E)} (hK : IsCompact K) (hK' : K ⊆ W.dom)
    (hp : Good (HFull (m+1) (Ioo a b)) l p)
    (hv : Good (HFull (m+2) (Ioo a b)) l v)
    (hpv : ∀ᶠ i in l, ∀ x ∈ slab (Ioo a b), (p i x, v i x) ∈ K)
    (hδ : Tendsto δ l (𝓝 0))
    (hd : OK (HBall (m+1)) l (fun i => d i - slice (v i) τ) δ)
    (he : OK (HBall m) l (fun i => e i - slice (pd 0 (v i)) τ) δ)
    (hr : OK (HFull m (Ioo a b)) l (fun i => r i - W.resid (p i) (v i)) δ) :
    ∃ u : ι → V 4 → E, OK (HFull (m+1) (Ioo a b)) l (fun i => u i - v i) δ ∧
      ∀ᶠ i in l, (∀ x ∈ slab (Ioo a b), (p i x, u i x) ∈ W.dom) ∧
        slice (u i) τ = d i ∧ slice (pd 0 (u i)) τ = e i ∧
        EqOn (W.resid (p i) (u i)) (r i) (slab (Ioo a b))
  /-- Smoothness for smooth data and residual. -/
  smooth {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E)
    {m : ℕ} (hm : 10 ≤ m)
    {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {p : V 4 → P} {u : V 4 → E} {bp bu : ℝ}
    (hp : HFull (m+1) (Ioo a b) p bp)
    (hu : HFull (m+1) (Ioo a b) u bu)
    (hpu : ∀ x ∈ slab (Ioo a b), (p x, u x) ∈ W.dom)
    (hps : ContDiffOn ℝ ∞ p (slab (Ioo a b)))
    (hd : ContDiff ℝ ∞ (slice u τ))
    (he : ContDiff ℝ ∞ (slice (pd 0 u) τ))
    (hr : ContDiffOn ℝ ∞ (W.resid p u) (slab (Ioo a b))) :
    ContDiffOn ℝ ∞ u (slab (Ioo a b))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

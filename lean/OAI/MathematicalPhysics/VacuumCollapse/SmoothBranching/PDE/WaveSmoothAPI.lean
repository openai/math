module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-! # Smooth convergence API for quasilinear wave equations -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open scoped ContDiff
open Set Filter

/-- Smooth convergence variant of `WaveAPI.solve`. We state the estimate for
*scaled differences* between candidate and actual solution (useful for tracking
linear perturbations). -/
class WaveSmoothAPI : Prop where
  /-- A family of converging candidate solutions whose residuals and Cauchy data
  approximate prescribed ones can be corrected, on an interior slab and eventually
  in the parameter, to a family of solutions with controlled change.
  Convergence may be of finite or infinite order. -/
  solve {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E)
    {n m : ℕ∞ω} (hn : 10 ≤ n) (hn' : n ≤ ∞) (hm : m = ∞ ∨ m = n)
    {I : Set ℝ} (hI : IsOpen I)
    {a b τ : ℝ} (hsub : Icc a b ⊆ I) (hτ : τ ∈ Ioo a b)
    {ι : Type} {l : Filter ι}
    {p : ι → V 4 → P} {p₀ : V 4 → P} {v r : ι → V 4 → E} {v₀ : V 4 → E}
    {d e : ι → V 3 → E} {t : ι → ℝ}
    (hp : TendsCOn (n+10) l p p₀ (slab I))
    (hv : TendsCOn (n+10) l v v₀ (slab I))
    (hpv : ∀ x ∈ slab I, (p₀ x, v₀ x) ∈ W.dom)
    {C : ℝ} (ht : ∀ᶠ i in l, t i ≠ 0 ∧ |t i| ≤ C)
    (hd : TendsCOn (n+10) l (fun i => (t i)⁻¹ • (d i - slice (v i) τ)) 0 univ)
    (he : TendsCOn (n+10) l (fun i => (t i)⁻¹ • (e i - slice (pd 0 (v i)) τ)) 0 univ)
    (hr : TendsCOn (n+10) l (fun i => (t i)⁻¹ • (r i - W.resid (p i) (v i))) 0 (slab I))
    (hreg : ∀ᶠ i in l, PerOn I (p i) ∧ PerOn I (v i) ∧ PerOn I (r i) ∧
      IsPeriodic (d i) ∧ IsPeriodic (e i) ∧
      ContDiffOn ℝ m (p i) (slab I) ∧ ContDiffOn ℝ m (r i) (slab I) ∧
      ContDiff ℝ m (d i) ∧ ContDiff ℝ m (e i)) :
    ∃ u : ι → V 4 → E, TendsCOn n l (fun i => (t i)⁻¹ • (u i - v i)) 0 (slab (Ioo a b)) ∧
      ∀ᶠ i in l, PerOn (Ioo a b) (u i) ∧ ContDiffOn ℝ m (u i) (slab (Ioo a b)) ∧
        (∀ x ∈ slab (Ioo a b), (p i x, u i x) ∈ W.dom) ∧
        slice (u i) τ = d i ∧ slice (pd 0 (u i)) τ = e i ∧
        EqOn (W.resid (p i) (u i)) (r i) (slab (Ioo a b))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
